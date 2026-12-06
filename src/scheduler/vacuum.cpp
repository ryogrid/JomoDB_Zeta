// Vacuum (design-mvcc/05 sections 4-6): version collection,
// leaf rewriting, chain freeing, and empty-leaf unlinking,
// driven in bounded rounds by the scheduler. See vacuum.hpp
// for the shape of a round; the pieces below follow the
// section order of 05: the collection walk (section 4, with
// 01 section 7's horizon rules), the rewrite and the unlink
// (section 5), and the triggers (section 6).

#include "scheduler/vacuum.hpp"

#include <algorithm>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "core/db_inner.hpp"
#include "storage/buffer_pool.hpp"
#include "storage/free_space_map.hpp"
#include "storage/page.hpp"
#include "tree/page_change_sink.hpp"
#include "tree/page_diff.hpp"
#include "tree/tree.hpp"
#include "wal/log_record.hpp"

namespace jomodb {
namespace {

// ------------------------------------------------------------------
// Shared helpers
// ------------------------------------------------------------------

// The status resolution vacuum judges versions by: DbInner's
// status table, with an unknown ID read as committed at
// sequence 0 (01 section 4.3). This is the same mapping
// DbInner::note_tree_page hands to compute_tree_page_entry
// (db_inner.cpp's fsm_resolver_for), so the collection walk
// below and the FSM's garbage accounting — which selected the
// round's candidates — cannot disagree about a version.
FsmTxResolution resolve_status(DbInner& inner, TxId tx) {
    const TxStatus status = inner.status_of(tx);
    FsmTxResolution resolution;
    switch (status.kind) {
        case TxStatus::Kind::kActive:
            resolution.outcome = FsmTxResolution::Outcome::kActive;
            break;
        case TxStatus::Kind::kCommitted:
            resolution.outcome = FsmTxResolution::Outcome::kCommitted;
            resolution.commit_sequence = status.commit_sequence;
            break;
        case TxStatus::Kind::kAborted:
            resolution.outcome = FsmTxResolution::Outcome::kAborted;
            break;
        case TxStatus::Kind::kUnknown:
            resolution.outcome = FsmTxResolution::Outcome::kUnknown;
            break;
    }
    return resolution;
}

// The commit sequence a resolution contributes (0 for unknown,
// as in free_space_map.cpp).
std::uint64_t resolution_csn(const FsmTxResolution& resolution) {
    return resolution.outcome == FsmTxResolution::Outcome::kCommitted
               ? resolution.commit_sequence
               : 0;
}

bool resolution_committed(const FsmTxResolution& resolution) {
    return resolution.outcome == FsmTxResolution::Outcome::kCommitted ||
           resolution.outcome == FsmTxResolution::Outcome::kUnknown;
}

// Two leaf cells carry the same key when their key descriptors
// agree in full — the grouping rule of compute_tree_page_entry
// (total length, chain head, stored bytes), transcribed so the
// walk below groups exactly as the FSM accounted.
bool same_key(const TreePage::LeafCell& a, const TreePage::LeafCell& b) {
    return a.key_length == b.key_length &&
           a.key_chain_head == b.key_chain_head &&
           a.key.size() == b.key.size() &&
           std::equal(a.key.begin(), a.key.end(), b.key.begin());
}

PageImage image_of(const PageGuard& guard) {
    PageImage image;
    const auto bytes = guard.bytes();
    std::copy(bytes.begin(), bytes.end(), image.begin());
    return image;
}

// The sink vacuum's structural operations report through: the
// tx-0 system context of 03 section 2.6, in the exact form the
// recovery undo sink uses — an FPI PageImage first when the
// page's stamp predates the last completed checkpoint (03
// section 3.1), then a tx-0 Update carrying the byte diff, the
// page stamped with the Update's LSN, and the FSM entry
// recomputed from the published image. Vacuum creates no
// pages; page_created is implemented anyway (a tx-0 PageImage
// publish) so the sink is complete for any structural caller.
class VacuumSink final : public PageChangeSink {
  public:
    explicit VacuumSink(DbInner& inner) : inner_(inner) {}

    std::expected<void, ErrorState> data_page_changed(
        PageGuard& guard, const PageImage& before) override {
        return publish_changed(guard, before);
    }
    std::expected<void, ErrorState> structural_page_changed(
        PageGuard& guard, const PageImage& before) override {
        return publish_changed(guard, before);
    }
    std::expected<void, ErrorState> page_created(
        PageGuard& guard) override {
        LogRecord record;
        record.type = LogRecordType::kPageImage;
        record.page_id = guard.page_id();
        record.page_image = image_of(guard);
        auto published = inner_.append_log_record(record);  // tx 0
        if (!published) return std::unexpected(published.error());
        inner_.pool.note_page_record(guard.page_id(), published.value());
        inner_.pool.note_page_fpi(guard.page_id(), published.value());
        guard.mark_dirty();
        // FSM registration, as in the recovery sink: a tree
        // page's entry is recomputed from the published image;
        // an overflow page registers kind/state only.
        const auto bytes = guard.bytes();
        if (!bytes.empty() &&
            (bytes[0] == static_cast<std::byte>(PageType::kLeaf) ||
             bytes[0] == static_cast<std::byte>(PageType::kInternal))) {
            inner_.note_tree_page(guard.page_id(), record.page_image);
        } else {
            inner_.note_page_kind(guard.page_id(),
                                  DbInner::PageKind::kOverflow,
                                  DbInner::PageState::kInUse);
        }
        return {};
    }

  private:
    std::expected<void, ErrorState> publish_changed(
        PageGuard& guard, const PageImage& before) {
        if (TreePage::page_lsn_of(before) <
            inner_.last_checkpoint_end_lsn()) {
            LogRecord image;
            image.type = LogRecordType::kPageImage;
            image.page_id = guard.page_id();
            image.page_image = before;
            auto published = inner_.append_log_record(image);
            if (!published) return std::unexpected(published.error());
            inner_.pool.note_page_record(guard.page_id(),
                                         published.value());
            inner_.pool.note_page_fpi(guard.page_id(),
                                      published.value());
        }
        LogRecord record;
        record.type = LogRecordType::kUpdate;  // tx 0, unchained
        record.page_id = guard.page_id();
        record.spans = diff_page_spans(before, image_of(guard));
        if (!record.spans.empty()) {
            auto published = inner_.append_log_record(record);
            if (!published) return std::unexpected(published.error());
            TreePage(guard.bytes()).set_page_lsn(published.value());
            inner_.pool.note_page_record(guard.page_id(),
                                         published.value());
        }
        guard.mark_dirty();
        // The pages this sink serves are tree pages (the
        // unlink's parent and predecessor); the overflow guard
        // is the recovery sink's defensive form, kept so the
        // sink stays correct for any structural caller.
        const PageImage after = image_of(guard);
        if (!OverflowPage::is_overflow_image(after)) {
            inner_.note_tree_page(guard.page_id(), after);
        }
        return {};
    }

    DbInner& inner_;
};

// One round's mutable state: the quantum budget and the
// tallies the result reports. The budget is spent in PAGES —
// one per leaf rewrite, one per unlink, and one per chain
// page marked Free (05 section 5.3 as amended: chain marking
// is part of the round's work, not a free tail) — and bounded
// in TIME by the configured millisecond quantum; the
// scheduler's stop flag ends the round between steps.
struct Round {
    DbInner& inner;
    const std::uint64_t horizon;
    const std::chrono::steady_clock::time_point deadline;
    std::uint64_t pages_left;
    VacuumRoundResult result;
    // Set the moment any collection phase ends early — the
    // page quantum spent, the deadline reached, or the stop
    // flag seen. The round's outcome drop reads it: only a
    // round that was NOT cut short ran the complete pass the
    // aborted arm of the drop requires (see
    // DbInner::drop_status_outcomes_below).
    bool cut_short = false;
    // Set when the batch analysis finds a round-start aborted
    // transaction still named by a batch that stays linked
    // (05 section 4.1's whole-batch rule forbids collecting
    // part of it, so the trace survives the pass): the drop
    // reads it alongside cut_short — the pass was complete,
    // but it did not retire that outcome's every trace.
    // Batches RELEASED by the round are the mirror case and
    // do not set this flag: their aborted traces are deferred
    // to the batches' release points instead (the analysis
    // collects them into the plans' released_aborted_ids and
    // collect_leaf registers them with the DbInner), and the
    // drop re-checks that deferral on every round.
    bool batch_aborted_leftovers = false;
    // The round-start eligibility set for the outcome drop
    // (snapshotted in run_vacuum_round before any phase runs).
    const std::unordered_set<TxId>& aborted_at_start;

    bool budget_left() const {
        return pages_left > 0 &&
               std::chrono::steady_clock::now() < deadline &&
               !inner.scheduler().stop_requested();
    }
    // Spends one page of the quantum; false when the round
    // must stop before doing the work the page represents.
    bool spend_page() {
        if (!budget_left()) return false;
        --pages_left;
        return true;
    }
};

// Enumerates one overflow chain's pages, head first, WITHOUT
// marking anything: the walk of OverflowChains::free_chain
// (bounded by the head's declared total length — or, for a
// streamed chain whose head declares only its cumulative
// length, by the file's page count; stopping at the first
// non-overflow page), split from the marking so the round can
// spend quantum page by page as it marks. The enumeration
// reads the pages, so it must complete before any page is
// freed — a freed page could be reused and rewritten under
// the walk (06 section 5.3).
std::expected<std::vector<PageId>, ErrorState> enumerate_chain(
    DbInner& inner, PageId head) {
    std::vector<PageId> pages;
    PageId current = head;
    std::uint64_t bound = 0;  // page-count bound from the head page
    while (current != kNoPage) {
        auto guard = inner.pool.fetch(current, LatchMode::kRead);
        if (!guard) return std::unexpected(guard.error());
        if (!OverflowPage::is_overflow_image(guard.value().bytes())) {
            break;  // the unpublished tail of a partial chain
        }
        const OverflowPage page(guard.value().bytes());
        if (pages.empty()) {
            // The head-derived bound of 06 section 5.3, as in
            // free_chain: a streamed chain's head (flags bit 1)
            // declares only its own cumulative length, so the
            // bound is the file's page count for it.
            bound = page.streamed()
                        ? inner.page_count()
                        : (page.total_length() + kOverflowPayloadSize - 1) /
                              kOverflowPayloadSize;
            if (bound == 0) break;
        }
        if (pages.size() >= bound) break;
        pages.push_back(current);
        current = page.next_page();
    }
    return pages;
}

// Frees one chain whose referencing cell is already gone (the
// logged rewrite or unlink that dropped the head is durable
// in the WAL — 06 section 5.4's order), marking its pages Free
// directly through the FSM: chain freeing is never logged.
// Each marked page spends quantum; when the budget runs out
// the rest of the chain is simply left allocated — a leak the
// open-time FSM rebuild recovers, never a corruption.
std::expected<void, ErrorState> free_chain_pages(Round& round,
                                                 PageId head) {
    if (head == kNoPage) return {};
    auto pages = enumerate_chain(round.inner, head);
    if (!pages) return std::unexpected(pages.error());
    // The overflow refresh of 05 section 3, applied to a chain
    // on its way out: the chain is collectable, so every page
    // carries the full-page garbage figure from this moment —
    // a page the marking below does not reach (the quantum can
    // stop the free mid-chain, 05 section 5.3) already reads
    // as the garbage it is in the totals the trigger and the
    // ranking consume. A page that IS marked goes Free with
    // zeroed figures (mark_free), so no page is ever counted
    // both as garbage and as free.
    for (const PageId id : pages.value()) {
        round.inner.fsm().set_garbage_bytes(
            id, static_cast<std::uint16_t>(kPageSize));
    }
    for (const PageId id : pages.value()) {
        if (!round.spend_page()) return {};
        round.inner.mark_page_free(id);
        ++round.result.chain_pages_freed;
    }
    return {};
}

// ------------------------------------------------------------------
// Version evaluation and collection in one leaf (05 section 4)
// ------------------------------------------------------------------

// The successor state a group's judgement carries from one
// version to the next older one (and, at the segment boundary,
// from the in-leaf segment into the spill batches behind it —
// the collectable set of a logical chain is judged on the
// chain as a whole, 05 section 4): whether a surviving-or-
// judged successor exists yet, and the commit sequence it
// contributes (unbounded while its creator is still active).
struct SuccessorState {
    bool have = false;
    std::uint64_t csn = 0;
};

// One version group of the walked leaf: everything the batch
// analysis (05 section 4, class 5) needs to continue the
// group's judgement into its spill batches and to act on the
// result — the group's survivor range in LeafWalk::survivors,
// its key descriptor (for building a promotion cell), its
// batch link, and the successor state the in-leaf judgement
// ended with.
struct GroupWalk {
    std::size_t survivor_begin = 0;
    std::size_t survivor_end = 0;
    bool in_leaf_survivor = false;
    std::span<const std::byte> key_stored;
    std::uint64_t key_length = 0;
    PageId key_chain_head = 0;
    // The group's spill-batch link (01 section 3.4), read from
    // its oldest in-leaf cell; 0 when the group never spilled.
    PageId version_chain_head = 0;
    SuccessorState end_successor;
};

// The outcome of walking one leaf's version groups against a
// horizon: the survivors (write-form cells whose spans point
// into the walked image, which the caller keeps alive), the
// chain heads of the collected versions (and of fully
// collected groups), the chain heads the walk retained, the
// collected count, and the leaf's in-leaf garbage figure of
// 05 section 2 — holes plus the byte cost of every collected
// cell, the figure compute_tree_page_entry reports for the
// same image and horizon, by construction: this walk and
// that computation are one transcription of the rules, kept
// in step deliberately.
struct LeafWalk {
    std::vector<TreePage::LeafCellData> survivors;
    std::vector<PageId> value_chains;    // collected versions'
    std::vector<PageId> key_chains;      // fully collected groups'
    std::vector<PageId> retained_chains; // kept versions' value
                                         // chains + surviving
                                         // groups' key chains
    std::uint64_t collected = 0;
    // Survivor cells whose deleter mark the walk cleared
    // because the deleter resolved aborted: the delete never
    // happened, so the mark is void for every snapshot, and
    // the rewrite drops it. A leaf whose only garbage is such
    // marks still needs its rewrite — this count is what
    // makes collect_leaf decide that (and, with the collected
    // versions, it is how a complete pass physically retires
    // every trace of an aborted transaction; see the round's
    // outcome drop).
    std::uint64_t marks_cleared = 0;
    std::uint64_t garbage_bytes = 0;
    // The leaf's groups, in slot order (see GroupWalk): the
    // batch analysis and the collection act on them.
    std::vector<GroupWalk> groups;
};

// The per-version decisions of 05 section 4, transcribed once
// for both of vacuum's consumers — collect_leaf below (which
// acts on them) and the round's evaluation pass (which
// refreshes chain figures and ranks candidates by them), so
// the two can never disagree about a version:
//
//   - a version whose creator aborted is collected (rule 3);
//   - a version whose creator is still active is kept, and
//     shields every older version of its key behind an
//     unbounded successor sequence (the group is untouchable
//     until the creator resolves);
//   - the newest surviving version is collected only as a
//     tombstone: its deleter resolved committed at or below
//     the horizon (rule 2 — the delete is visible to every
//     live snapshot, so the key is gone for everyone);
//   - any older version is collected exactly when its newest
//     surviving successor committed at or below the horizon
//     (rule 1 — every live snapshot resolves the key to that
//     successor or newer);
//   - a surviving version whose deleter resolved aborted
//     keeps its cell but loses the mark: the delete never
//     happened, so the mark is void for every snapshot, and
//     clearing it is what lets a complete pass retire the
//     last physical trace of an aborted transaction (the
//     outcome drop at round end relies on it).
//
// A group collected in full takes its key chain with it: all
// of a key's cells share one key descriptor (06 section 3.1),
// so the chain is referenced by the group's cells alone and
// is freed with the last of them.

// Judges one version (05 section 4's rules 1–3, transcribed
// from the in-leaf walk): returns true when the version
// survives, and advances `successor` exactly as the walk's
// per-cell code does — an aborted creator is collected and is
// not a successor; an active creator survives and shields
// everything older behind an unbounded successor; a committed
// (or unknown) creator is judged by the tombstone test when
// it is the newest judged so far and by its successor's
// sequence otherwise, and becomes the successor either way.
// Shared by the in-leaf walk and the batch analysis so a
// version's fate never depends on which side of the spill
// boundary it sits.
bool judge_version(DbInner& inner, TxId creator, TxId deleter,
                   SuccessorState& successor, std::uint64_t horizon) {
    constexpr std::uint64_t kUnbounded = ~std::uint64_t{0};
    const FsmTxResolution creator_res = resolve_status(inner, creator);
    if (creator_res.outcome == FsmTxResolution::Outcome::kAborted) {
        return false;  // rule 3; not a successor either
    }
    if (creator_res.outcome == FsmTxResolution::Outcome::kActive) {
        successor.have = true;
        successor.csn = kUnbounded;
        return true;
    }
    const std::uint64_t csn = resolution_csn(creator_res);
    bool keep = true;
    if (!successor.have) {
        bool tombstone = false;
        if (deleter != 0) {
            const FsmTxResolution deleter_res =
                resolve_status(inner, deleter);
            if (resolution_committed(deleter_res) &&
                resolution_csn(deleter_res) <= horizon) {
                tombstone = true;
            }
        }
        keep = !tombstone;
    } else {
        keep = successor.csn > horizon;
    }
    successor.have = true;
    successor.csn = csn;
    return keep;
}

LeafWalk walk_leaf(DbInner& inner, const TreePage& page,
                   std::uint64_t horizon) {
    LeafWalk walk;
    const std::size_t content_span = kPageSize - page.content_start();
    walk.garbage_bytes = content_span - page.live_content_bytes();
    const std::size_t cells = page.cell_count();
    std::size_t slot = 0;
    while (slot < cells) {
        std::size_t group_end = slot + 1;
        while (group_end < cells &&
               same_key(page.leaf_cell(group_end),
                        page.leaf_cell(slot))) {
            ++group_end;
        }
        SuccessorState successor;
        bool group_any_survivor = false;
        const PageId group_key_chain =
            page.leaf_cell(slot).key_chain_head;
        GroupWalk group;
        group.survivor_begin = walk.survivors.size();
        group.key_stored = page.leaf_cell(slot).key;
        group.key_length = page.leaf_cell(slot).key_length;
        group.key_chain_head = group_key_chain;
        group.version_chain_head =
            page.leaf_cell(group_end - 1).version_chain_head;
        for (std::size_t i = slot; i < group_end; ++i) {
            const TreePage::LeafCell cell = page.leaf_cell(i);
            const bool keep = judge_version(inner, cell.creator,
                                            cell.deleter, successor,
                                            horizon);
            if (keep) {
                TreePage::LeafCellData data;
                data.key = cell.key;
                data.value = cell.value;
                data.key_length = cell.key_length;
                data.value_length = cell.value_length;
                data.key_chain_head = cell.key_chain_head;
                data.value_chain_head = cell.value_chain_head;
                data.creator = cell.creator;
                data.deleter = cell.deleter;
                data.version_chain_head = cell.version_chain_head;
                if (data.deleter != 0 &&
                    resolve_status(inner, data.deleter).outcome ==
                        FsmTxResolution::Outcome::kAborted) {
                    // The deleter aborted: its delete never
                    // happened, so the mark is void for every
                    // snapshot (the visibility walk reads an
                    // aborted deleter exactly as no mark). The
                    // rewrite drops it — a complete pass thereby
                    // retires an aborted transaction's marks
                    // along with its versions, which is the
                    // precondition for dropping its status
                    // outcome at round end.
                    data.deleter = 0;
                    ++walk.marks_cleared;
                }
                walk.survivors.push_back(data);
                group_any_survivor = true;
                if (cell.value_chain_head != kNoPage) {
                    walk.retained_chains.push_back(
                        cell.value_chain_head);
                }
            } else {
                ++walk.collected;
                walk.garbage_bytes +=
                    page.cell_content(i).size() + kSlotSize;
                if (cell.value_chain_head != kNoPage) {
                    walk.value_chains.push_back(cell.value_chain_head);
                }
            }
        }
        group.survivor_end = walk.survivors.size();
        group.in_leaf_survivor = group_any_survivor;
        group.end_successor = successor;
        walk.groups.push_back(group);
        if (group.version_chain_head == 0) {
            // No spill tail: the group's fate is decided by
            // its in-leaf cells alone, here. A group WITH a
            // tail defers its key chain's disposition to the
            // batch analysis, which knows whether the logical
            // chain survives anywhere.
            if (!group_any_survivor && group_key_chain != kNoPage) {
                walk.key_chains.push_back(group_key_chain);
            }
            if (group_any_survivor && group_key_chain != kNoPage) {
                walk.retained_chains.push_back(group_key_chain);
            }
        }
        slot = group_end;
    }
    return walk;
}

// ------------------------------------------------------------------
// Spill batch analysis (05 section 4, class 5)
// ------------------------------------------------------------------

// One spill batch of a group, as the analysis read it, with
// the per-record judgement the shared rules produced.
struct BatchInfo {
    PageId head = 0;
    PageId previous_batch_head = 0;
    std::vector<PageId> pages;
    std::vector<VersionRecord> records;
    std::vector<char> record_kept;  // parallel to records
    bool fully_collectable = false; // every record collectable
    bool has_survivor = false;      // some record survives
};

// What the analysis decides for one group with a spill tail:
// the figures the evaluation pass publishes, and the
// collection plan collect_leaf executes — whole batches
// released from the old end, the severing target, and, when
// the group's in-leaf segment collected in full while a batch
// record survives, the promotion that keeps the chain's head
// in the leaf (01 section 3.1).
struct BatchPlan {
    bool has_batches = false;
    std::vector<BatchInfo> batches;  // newest first
    // The logical chain has a surviving version somewhere
    // (drives the group's key chain disposition).
    bool any_survivor = false;
    // Pages of the released batches, in enumeration order
    // (read while the batches were still linked, 05 section
    // 5.3), marked Quarantined after the severing; the value
    // chains of the records they held, freed after the leaf
    // rewrite; and the count of records removed.
    std::vector<PageId> release_pages;
    std::vector<PageId> release_value_chains;
    std::uint64_t records_removed = 0;
    // Round-start aborted transactions named by the records
    // the release removes — as a removed record's creator, or
    // as a deleter mark on one. Their outcomes must not drop
    // at round end even though the pass retired every LINKED
    // trace: a reader that copied a released batch's head
    // before the severing may still be streaming it under its
    // operation ticket, resolving these IDs with no latch
    // held. collect_leaf registers them with
    // DbInner::defer_aborted_outcome_drop at the batch's
    // release point, and the drop re-checks the epoch on
    // later rounds.
    std::vector<TxId> released_aborted_ids;
    // The oldest retained batch whose previous-batch field
    // the severing PageRewrite zeroes (0 = no severing).
    PageId sever_target = 0;
    // Promotion (see above): the record that becomes the
    // group's in-leaf cell, and the copy of its source batch —
    // the records strictly older than it, written as a fresh
    // batch with previous-batch link `copy_prev` — when any
    // such records exist.
    bool promote = false;
    VersionRecord promoted;
    bool copy_needed = false;
    std::vector<VersionRecord> copy_records;
    PageId copy_prev = 0;
    // The batch link the group's leaf tail must carry after
    // the round. When copy_needed is set the caller replaces
    // this with the written copy's head.
    PageId final_tail_link = 0;
    // Pages in fully collectable batches (the FSM figure and
    // ranking input of 05 sections 2 and 6).
    std::uint64_t fully_collectable_pages = 0;
    bool has_work = false;  // any release, severing, or promotion
};

// Analyses one group's spill batches: reads them newest
// first, continues the group's judgement from the in-leaf
// walk's end successor state with the identical rules, sets
// the batches' FSM garbage figures (05 section 3's refresh
// row for a group with spill batches), decides the group's
// key chain disposition into `walk`, and returns the
// collection plan. Collectable versions always form a suffix
// of the logical chain, so the release set is a run of whole
// batches from the old end (05 section 4.1's hard rule: never
// a proper part of a batch — a batch containing any surviving
// record is retained entire, its collectable records deferred
// garbage bounded by one batch per key).
//
// `aborted_at_start` is the round's outcome-drop eligibility
// set, or null on the evaluation pass. When a batch that
// stays linked after the plan still names one of those
// transactions — as a record's creator, or as a deleter mark
// vacuum cannot clear without a copy — `aborted_leftover` is
// set: the round's pass has not physically retired that
// outcome's every trace, so the outcome must not be dropped
// at round end (see run_vacuum_round). The mirror case — an
// aborted transaction named by records of a batch the plan
// RELEASES — is collected into the plan's
// released_aborted_ids (by status resolution, so it also
// catches transactions that aborted after the round began):
// the batch leaves the chain, but its outcome's drop is
// deferred to the batch's release point, not cleared.
std::expected<BatchPlan, ErrorState> analyse_group_batches(
    DbInner& inner, LeafWalk& walk, const GroupWalk& group,
    std::uint64_t horizon,
    const std::unordered_set<TxId>* aborted_at_start,
    bool& aborted_leftover) {
    BatchPlan plan;
    plan.has_batches = true;
    plan.any_survivor = group.in_leaf_survivor;
    OverflowChains chains(inner);
    // Read the batches, newest first, following the
    // previous-batch links — the enumeration of 05 section
    // 5.3, done while everything is still linked.
    PageId head = group.version_chain_head;
    while (head != 0) {
        auto batch = chains.read_batch(head);
        if (!batch) return std::unexpected(batch.error());
        BatchInfo info;
        info.head = head;
        info.previous_batch_head = batch.value().previous_batch_head;
        info.pages = batch.value().pages;
        info.records = std::move(batch.value().records);
        head = info.previous_batch_head;
        plan.batches.push_back(std::move(info));
    }
    // Judge the records, continuing the in-leaf walk's
    // successor state across the boundary.
    SuccessorState successor = group.end_successor;
    for (BatchInfo& batch : plan.batches) {
        batch.record_kept.assign(batch.records.size(), 0);
        batch.fully_collectable = true;
        for (std::size_t i = 0; i < batch.records.size(); ++i) {
            const VersionRecord& record = batch.records[i];
            const bool keep = judge_version(inner, record.creator,
                                            record.deleter, successor,
                                            horizon);
            batch.record_kept[i] = keep ? 1 : 0;
            if (keep) {
                batch.has_survivor = true;
                batch.fully_collectable = false;
                plan.any_survivor = true;
            }
        }
        if (batch.fully_collectable) {
            plan.fully_collectable_pages += batch.pages.size();
        }
        // The batch garbage figure (05 section 2): the full
        // page size per page once every record in the batch is
        // collectable, else 0. The retained direction takes
        // the same head-check shortcut as
        // refresh_chain_garbage (collectability is monotone).
        const std::uint16_t garbage =
            batch.fully_collectable
                ? static_cast<std::uint16_t>(kPageSize)
                : std::uint16_t{0};
        bool skip = false;
        if (!batch.fully_collectable) {
            const auto entry = inner.fsm().entry(batch.head);
            if (entry && entry->garbage_bytes == 0) skip = true;
        }
        if (!skip) {
            for (const PageId id : batch.pages) {
                inner.fsm().set_garbage_bytes(id, garbage);
            }
        }
    }
    // The key chain's disposition, deferred by walk_leaf for
    // groups with a tail: freed only when the logical chain
    // survives nowhere.
    if (group.key_chain_head != kNoPage) {
        if (plan.any_survivor) {
            walk.retained_chains.push_back(group.key_chain_head);
        } else {
            walk.key_chains.push_back(group.key_chain_head);
        }
    }
    // The release run: whole batches from the old end,
    // stopping at the first (from that end) batch containing
    // a surviving record — the boundary batch, retained
    // entire. Batches newer than the boundary that are fully
    // collectable are retained this round (their garbage is
    // deferred, not lost: the boundary moves as snapshots
    // age, and a later round releases them).
    const std::size_t count = plan.batches.size();
    std::size_t boundary = count;  // index of the boundary batch
    std::vector<char> released(count, 0);
    for (std::size_t i = count; i-- > 0;) {
        if (!plan.batches[i].fully_collectable) {
            boundary = i;
            break;
        }
        released[i] = 1;
    }
    const bool run_released = boundary + 1 < count || boundary == count;
    // Promotion: the in-leaf segment collected in full but a
    // batch record survives. The newest surviving record —
    // the first kept record scanning newest first — becomes
    // the group's in-leaf cell; its source batch is replaced
    // by a copy holding the records strictly older than it
    // (records newer than it in that batch are all
    // collectable and are collected by the same act), and
    // every batch newer than the source leaves the chain with
    // it (the relink bypasses them, and they are wholly
    // collectable by construction).
    std::size_t source = count;  // index of the promotion source
    if (!group.in_leaf_survivor && plan.any_survivor) {
        for (std::size_t i = 0; i < count && source == count; ++i) {
            for (std::size_t j = 0; j < plan.batches[i].records.size();
                 ++j) {
                if (plan.batches[i].record_kept[j]) {
                    source = i;
                    plan.promote = true;
                    plan.promoted = plan.batches[i].records[j];
                    // The promoted record's own mark, when its
                    // deleter aborted, is void — cleared here
                    // as walk_leaf clears survivors' marks.
                    if (plan.promoted.deleter != 0 &&
                        resolve_status(inner, plan.promoted.deleter)
                                .outcome ==
                            FsmTxResolution::Outcome::kAborted) {
                        plan.promoted.deleter = 0;
                    }
                    BatchInfo& from = plan.batches[i];
                    for (std::size_t k = j + 1; k < from.records.size();
                         ++k) {
                        VersionRecord kept = from.records[k];
                        if (kept.deleter != 0 &&
                            resolve_status(inner, kept.deleter)
                                    .outcome ==
                                FsmTxResolution::Outcome::kAborted) {
                            kept.deleter = 0;  // void mark, as above
                        }
                        plan.copy_records.push_back(std::move(kept));
                    }
                    plan.copy_needed = !plan.copy_records.empty();
                    // The copy links where the source batch
                    // linked — unless the source IS the
                    // boundary batch, whose older neighbours
                    // are all in the release run: then the copy
                    // is the oldest batch and links to 0.
                    plan.copy_prev = (boundary == i)
                                         ? PageId{0}
                                         : from.previous_batch_head;
                    plan.final_tail_link = plan.copy_prev;
                    break;
                }
            }
        }
    }
    if (plan.promote) {
        // Release: the run, the source batch, and every batch
        // newer than the source. Severing still applies to
        // the boundary batch when it is not the source.
        for (std::size_t i = 0; i <= source; ++i) released[i] = 1;
        if (run_released && boundary != count && boundary != source) {
            plan.sever_target = plan.batches[boundary].head;
        }
    } else {
        plan.final_tail_link =
            (boundary == count) ? PageId{0} : group.version_chain_head;
        if (run_released && boundary != count) {
            plan.sever_target = plan.batches[boundary].head;
        }
    }
    // The release bookkeeping: pages to quarantine, value
    // chains to free, records removed. For the promotion
    // source only the records newer than the promoted one —
    // the records before the first kept one — are removed:
    // the promoted record moves to the leaf and the copy's
    // records stay in the chain.
    for (std::size_t i = 0; i < count; ++i) {
        if (!released[i]) continue;
        const BatchInfo& batch = plan.batches[i];
        plan.release_pages.insert(plan.release_pages.end(),
                                  batch.pages.begin(),
                                  batch.pages.end());
        std::size_t removed = batch.records.size();
        if (plan.promote && i == source) {
            removed = 0;
            while (removed < batch.records.size() &&
                   !batch.record_kept[removed]) {
                ++removed;
            }
        }
        plan.records_removed += removed;
        for (std::size_t j = 0; j < removed; ++j) {
            if (batch.records[j].value.chain_head != kNoPage) {
                plan.release_value_chains.push_back(
                    batch.records[j].value.chain_head);
            }
            // Aborted traces among the removed records: a
            // creator (or deleter) that resolves aborted is,
            // in a batch, necessarily a trace of the one abort
            // path that publishes without undo (07 section
            // 7.3) — an ordinary abort's undo removes its
            // records before its outcome is published, so no
            // batch can name it. The batch is about to be
            // unlinked, but a streaming reader may still
            // resolve the ID against the outcome, so the
            // outcome's drop is deferred to the batch's
            // release point (collect_leaf registers these).
            const VersionRecord& record = batch.records[j];
            if (resolve_status(inner, record.creator).outcome ==
                FsmTxResolution::Outcome::kAborted) {
                plan.released_aborted_ids.push_back(record.creator);
            }
            if (record.deleter != 0 &&
                resolve_status(inner, record.deleter).outcome ==
                    FsmTxResolution::Outcome::kAborted) {
                plan.released_aborted_ids.push_back(record.deleter);
            }
        }
    }
    plan.has_work = plan.promote || plan.sever_target != 0 ||
                    !plan.release_pages.empty();
    // Aborted leftovers in batches that stay linked: a record
    // naming a round-start aborted transaction (as creator,
    // or as a deleter mark this round does not clear) means
    // the pass has not retired that outcome's every trace.
    // (Batches the plan releases are the mirror case, handled
    // in the release bookkeeping above: their aborted traces
    // go to released_aborted_ids and defer the drop to the
    // batch's release point instead of blocking it outright.)
    if (aborted_at_start != nullptr) {
        for (std::size_t i = 0; i < count; ++i) {
            if (released[i]) continue;
            for (const VersionRecord& record : plan.batches[i].records) {
                if (aborted_at_start->contains(record.creator) ||
                    (record.deleter != 0 &&
                     aborted_at_start->contains(record.deleter))) {
                    aborted_leftover = true;
                }
            }
        }
        if (plan.promote) {
            // The copy stays linked: a copied record whose
            // creator is a round-start aborted transaction
            // (possible — records older than the promoted one
            // are copied verbatim, collectable or not) is a
            // surviving trace too.
            for (const VersionRecord& record : plan.copy_records) {
                if (aborted_at_start->contains(record.creator)) {
                    aborted_leftover = true;
                }
            }
        }
    }
    return plan;
}

// Refreshes one overflow chain's FSM garbage figures from
// its owner's collectability (05 section 3's overflow row):
// every page of the chain gets garbageBytes = the full page
// size when the chain is collectable, 0 while it is retained.
// Returns the number of pages enumerated. The enumeration is
// the bounded walk free_chain_pages uses (the head's declared
// total length, stopping at the first non-overflow page).
//
// The retained direction is almost always a no-op, by
// monotonicity: a version's collectability — creator aborted
// (a permanent outcome), successor or deleter committed at
// or below the horizon — can only ever turn true, because
// the horizon (the oldest live snapshot, or the current
// commit sequence) never moves backwards and finished
// outcomes never change. So a chain whose owner is retained
// now was retained at every earlier evaluation too, and its
// figure is already 0; the head check below just avoids
// re-walking retained chains on every round, and repairs
// the figure in the one case the invariant could be broken
// from outside this code — a snapshot loaded at open whose
// figures predate it.
std::expected<std::size_t, ErrorState> refresh_chain_garbage(
    DbInner& inner, PageId head, bool collectable) {
    if (head == kNoPage) return std::size_t{0};
    if (!collectable) {
        const auto entry = inner.fsm().entry(head);
        if (entry && entry->garbage_bytes == 0) {
            return std::size_t{0};  // already reads retained
        }
    }
    auto pages = enumerate_chain(inner, head);
    if (!pages) return std::unexpected(pages.error());
    const std::uint16_t garbage =
        collectable ? static_cast<std::uint16_t>(kPageSize)
                    : std::uint16_t{0};
    for (const PageId id : pages.value()) {
        inner.fsm().set_garbage_bytes(id, garbage);
    }
    return pages.value().size();
}

// Evaluates one leaf without collecting anything: walks its
// version groups against the round's horizon, refreshes the
// chain figures of every version the walk decided about (05
// section 3 — vacuum evaluating a version is the refresh's
// only trigger), and returns the leaf's AGGREGATE garbage for
// candidate ranking (05 section 6): the in-leaf figure plus,
// for each collectable chain, its aggregate — chain length ×
// 4096, which is exactly the sum of its pages' refreshed
// figures. A leaf the walk finds is not a leaf (its FSM entry
// went stale under the round) evaluates to 0.
std::expected<std::uint64_t, ErrorState> evaluate_leaf(
    DbInner& inner, PageId leaf_id, std::uint64_t horizon) {
    auto fetched = inner.pool.fetch(leaf_id, LatchMode::kRead);
    if (!fetched) return std::unexpected(fetched.error());
    PageImage image = image_of(fetched.value());
    const TreePage page{std::span<std::byte, kPageSize>(image)};
    if (page.type() != PageType::kLeaf) return std::uint64_t{0};
    LeafWalk walk = walk_leaf(inner, page, horizon);
    std::uint64_t aggregate = walk.garbage_bytes;
    // Spill batches (05 section 4, class 5): the analysis
    // refreshes each batch's page figures (4096 per page once
    // every record in the batch is collectable, else 0),
    // disposes of the group's key chain, and contributes the
    // fully collectable batches' pages to the aggregate — a
    // batch is a candidate through its referencing leaf,
    // ranked by batch length × 4096 (05 section 6).
    bool leftover_unused = false;
    for (const GroupWalk& group : walk.groups) {
        if (group.version_chain_head == 0) continue;
        auto plan = analyse_group_batches(inner, walk, group, horizon,
                                          nullptr, leftover_unused);
        if (!plan) return std::unexpected(plan.error());
        aggregate += plan.value().fully_collectable_pages * kPageSize;
    }
    for (const PageId head : walk.value_chains) {
        auto pages = refresh_chain_garbage(inner, head,
                                           /*collectable=*/true);
        if (!pages) return std::unexpected(pages.error());
        aggregate += pages.value() * kPageSize;
    }
    for (const PageId head : walk.key_chains) {
        auto pages = refresh_chain_garbage(inner, head,
                                           /*collectable=*/true);
        if (!pages) return std::unexpected(pages.error());
        aggregate += pages.value() * kPageSize;
    }
    for (const PageId head : walk.retained_chains) {
        auto done = refresh_chain_garbage(inner, head,
                                          /*collectable=*/false);
        if (!done) return std::unexpected(done.error());
    }
    return aggregate;
}

// Collects the garbage versions of one leaf and rewrites the
// page in place with the survivors compacted, logged as a
// PageRewrite (03 section 2.6). Returns true when a rewrite
// happened. The rewrite spends one page of the round's quantum
// at the moment it is decided (a leaf with nothing collectable
// costs no quantum, only the evaluation); chain pages freed
// afterwards spend their own. The decisions are walk_leaf's,
// shared with the round's evaluation pass.
std::expected<bool, ErrorState> collect_leaf(Round& round, PageId leaf_id) {
    DbInner& inner = round.inner;
    auto fetched = inner.pool.fetch(leaf_id, LatchMode::kWrite);
    if (!fetched) return std::unexpected(fetched.error());
    PageGuard guard = std::move(fetched).value();
    PageImage before = image_of(guard);
    TreePage page{std::span<std::byte, kPageSize>(before)};
    if (page.type() != PageType::kLeaf || page.cell_count() == 0) {
        return false;
    }

    // Survivor cells are kept as write-form data whose spans
    // point into `before` (which outlives the rebuild below);
    // collected versions contribute their value chain heads,
    // and a fully collected group its key chain head, to the
    // post-rewrite freeing lists. A leaf whose only garbage
    // is aborted deleter marks still rewrites: clearing the
    // marks is physical work the pass owes the outcome drop.
    LeafWalk walk = walk_leaf(inner, page, round.horizon);
    // The batch analysis for every group with a spill tail
    // (05 section 4, class 5): it refreshes the batch figures,
    // disposes of the groups' key chains, flags any aborted
    // traces the round cannot retire (the outcome drop reads
    // the flag at round end), and plans the batch work —
    // whole-batch releases, severing, promotion.
    std::vector<BatchPlan> plans;
    plans.reserve(walk.groups.size());
    bool batch_work = false;
    for (const GroupWalk& group : walk.groups) {
        if (group.version_chain_head == 0) {
            plans.emplace_back();
            continue;
        }
        auto plan = analyse_group_batches(
            inner, walk, group, round.horizon,
            &round.aborted_at_start, round.batch_aborted_leftovers);
        if (!plan) return std::unexpected(plan.error());
        batch_work = batch_work || plan.value().has_work;
        plans.push_back(std::move(plan).value());
    }
    if (walk.collected == 0 && walk.marks_cleared == 0 && !batch_work) {
        return false;
    }
    // The rewrite is the round's unit of work: it spends one
    // page of quantum here, at the decision point, so callers
    // that merely evaluate leaves (the discovery sweep) never
    // pay for pages they do not touch. A spent-out budget
    // discards the evaluation — the next round re-derives it —
    // and marks the round cut short: this leaf's garbage was
    // found but not collected, so the pass is not complete
    // even if this leaf happens to be the last one the
    // caller's loop visits.
    if (!round.spend_page()) {
        round.cut_short = true;
        return false;
    }

    // Promotion copies first (05 section 4.2's order begins
    // with the leaf rewrite, but a copy the leaf is about to
    // name must be published before the rewrite names it —
    // the chain-staging rule): each plan whose promotion
    // leaves older records behind writes its copy batch now,
    // through the round's sink (tx-0 PageImages), and learns
    // the head the leaf's tail will carry.
    {
        VacuumSink copy_sink(inner);
        OverflowChains chains(inner);
        for (BatchPlan& plan : plans) {
            if (!plan.copy_needed) continue;
            PageId copy_head = 0;
            auto written = chains.write_batch(copy_sink, plan.copy_records,
                                              plan.copy_prev, &copy_head);
            if (!written) {
                if (copy_head != 0) {
                    (void)chains.free_chain(copy_head);
                }
                return std::unexpected(written.error());
            }
            plan.final_tail_link = written.value();
        }
    }

    // Does the leaf itself change? In-leaf collection or mark
    // clearing, a promotion (a new cell arrives), or a tail
    // link that moves (every batch released: the link zeroes;
    // a promotion: the link names the copy). A round whose
    // only batch work is severing leaves the leaf untouched.
    bool leaf_changes = walk.collected > 0 || walk.marks_cleared > 0;
    for (std::size_t g = 0; g < walk.groups.size(); ++g) {
        if (plans[g].promote ||
            plans[g].final_tail_link !=
                walk.groups[g].version_chain_head) {
            leaf_changes = true;
        }
    }

    // The survivor image: same header facts (high key — whose
    // chain the page keeps referencing — and right link), the
    // surviving cells compacted in slot order. A subset of a
    // page that fit always fits. Each group's batch link is
    // written onto its LAST surviving cell (the group's oldest
    // cell carries it, 01 section 3.4 — collection may have
    // removed the cell that carried it in), and a promotion
    // group's promoted cell takes the group's place.
    PageImage fresh{};
    if (leaf_changes) {
        TreePage::init(std::span<std::byte, kPageSize>(fresh),
                       PageType::kLeaf, /*level=*/0,
                       page.high_key_descriptor());
        TreePage rebuilt{std::span<std::byte, kPageSize>(fresh)};
        rebuilt.set_right_link(page.right_link());
        for (std::size_t g = 0; g < walk.groups.size(); ++g) {
            const GroupWalk& group = walk.groups[g];
            const BatchPlan& plan = plans[g];
            for (std::size_t i = group.survivor_begin;
                 i < group.survivor_end; ++i) {
                TreePage::LeafCellData data = walk.survivors[i];
                data.version_chain_head =
                    (i + 1 == group.survivor_end)
                        ? plan.final_tail_link
                        : PageId{0};
                if (!rebuilt.insert_leaf_cell(rebuilt.cell_count(),
                                              data)) {
                    return std::unexpected(
                        ErrorState{Error::Corrupt});
                }
            }
            if (plan.promote) {
                TreePage::LeafCellData data;
                data.key = group.key_stored;
                data.key_length = group.key_length;
                data.key_chain_head = group.key_chain_head;
                data.value = plan.promoted.value.stored;
                data.value_length = plan.promoted.value.total_length;
                data.value_chain_head = plan.promoted.value.chain_head;
                data.creator = plan.promoted.creator;
                data.deleter = plan.promoted.deleter;
                data.version_chain_head = plan.final_tail_link;
                if (!rebuilt.insert_leaf_cell(rebuilt.cell_count(),
                                              data)) {
                    return std::unexpected(
                        ErrorState{Error::Corrupt});
                }
            }
        }
    }

    if (leaf_changes) {
        // Log, then install (03 section 2.6): an FPI of the
        // before-image first when the page's stamp predates the
        // last completed checkpoint (03 section 3.1 — a rewrite is
        // a whole-page change, so the FPI is what lets recovery
        // place the page before applying the post-image), then the
        // PageRewrite itself, a tx-0 record carrying the complete
        // post-image. The rewrite is atomic per page: recovery
        // either replays it whole or not at all.
        if (TreePage::page_lsn_of(before) <
            inner.last_checkpoint_end_lsn()) {
            LogRecord image;
            image.type = LogRecordType::kPageImage;
            image.page_id = leaf_id;
            image.page_image = before;
            auto published = inner.append_log_record(image);
            if (!published) return std::unexpected(published.error());
            inner.pool.note_page_record(leaf_id, published.value());
            inner.pool.note_page_fpi(leaf_id, published.value());
        }
        LogRecord rewrite;
        rewrite.type = LogRecordType::kPageRewrite;  // tx 0
        rewrite.page_id = leaf_id;
        rewrite.page_image = fresh;
        auto appended = inner.append_log_record(rewrite);
        if (!appended) return std::unexpected(appended.error());
        {
            auto bytes = guard.bytes();
            std::copy(fresh.begin(), fresh.end(), bytes.begin());
        }
        TreePage(guard.bytes()).set_page_lsn(appended.value());
        guard.mark_dirty();
        inner.pool.note_page_record(leaf_id, appended.value());
        // Publish the recomputed FSM entry for the rewritten page
        // (05 section 3's recompute rule, via note_tree_page).
        inner.note_tree_page(leaf_id, image_of(guard));
        ++round.result.pages_touched;
    }
    std::uint64_t batch_records_removed = 0;
    for (const BatchPlan& plan : plans) {
        batch_records_removed += plan.records_removed;
    }
    round.result.versions_reclaimed +=
        walk.collected + batch_records_removed;

    // The leaf's references are settled; the guard is released
    // before the batch work below walks other pages through
    // the pool, as with the chain freeing at this function's
    // end (holding the leaf's write latch across it would only
    // widen the latch footprint).
    guard = PageGuard{};

    // Severing (05 section 4.2): exactly one logged act after
    // the leaf rewrite per group that released batches below
    // a retained one — a tx-0 PageRewrite of the oldest
    // retained batch's first page, identical to its current
    // image except the previous-batch field, now 0. No FPI
    // precedes it (06 section 5.1: a PageRewrite is a
    // post-image) and no FSM action follows it (05 section
    // 3): the retained batch's entry does not change.
    for (const BatchPlan& plan : plans) {
        if (plan.sever_target == 0) continue;
        auto fetched = inner.pool.fetch(plan.sever_target,
                                        LatchMode::kWrite);
        if (!fetched) return std::unexpected(fetched.error());
        PageGuard sever_guard = std::move(fetched).value();
        OverflowPage sever_page(sever_guard.bytes());
        sever_page.set_previous_batch_head(0);
        LogRecord sever;
        sever.type = LogRecordType::kPageRewrite;  // tx 0
        sever.page_id = plan.sever_target;
        sever.page_image = image_of(sever_guard);
        auto appended = inner.append_log_record(sever);
        if (!appended) return std::unexpected(appended.error());
        OverflowPage(sever_guard.bytes())
            .set_page_lsn(appended.value());
        sever_guard.mark_dirty();
        inner.pool.note_page_record(plan.sever_target,
                                    appended.value());
    }

    // Only now — the rewrites that dropped the references are
    // logged — are the chains freed (06 section 5.4): the
    // collected versions' value chains, the fully collected
    // groups' key chains, and the value chains of the records
    // the released batches held.
    for (const PageId head : walk.value_chains) {
        auto freed = free_chain_pages(round, head);
        if (!freed) return std::unexpected(freed.error());
    }
    for (const PageId head : walk.key_chains) {
        auto freed = free_chain_pages(round, head);
        if (!freed) return std::unexpected(freed.error());
    }
    for (const BatchPlan& plan : plans) {
        for (const PageId head : plan.release_value_chains) {
            auto freed = free_chain_pages(round, head);
            if (!freed) return std::unexpected(freed.error());
        }
    }

    // Last, the released batch pages are marked Quarantined
    // (05 sections 4.2 and 5.3) — never Free: a reader may be
    // streaming a batch at this moment, holding only an
    // operation ticket, so the pages pass through the
    // operation-epoch quarantine with the ticket count at
    // severing as their release point. Marking spends quantum
    // page by page and may stop between pages; an unmarked
    // page is a leak the open-time rebuild recovers, never a
    // corruption.
    {
        const std::uint64_t release_after = inner.op_tickets_issued();
        // The outcome-drop deferrals for the batches released
        // above, registered BEFORE the marking loop and
        // unconditionally: the severing is already logged, so
        // the batches are unlinked whether or not the quantum
        // funds every page's marking, and a reader streaming
        // one under its ticket is owed the outcome's survival
        // until the epoch passes this same release point.
        for (const BatchPlan& plan : plans) {
            for (const TxId id : plan.released_aborted_ids) {
                inner.defer_aborted_outcome_drop(id, release_after);
            }
        }
        bool marking = true;
        for (const BatchPlan& plan : plans) {
            if (!marking) break;
            for (const PageId id : plan.release_pages) {
                if (!round.spend_page()) {
                    marking = false;
                    break;
                }
                inner.note_page_quarantined(id, release_after);
            }
        }
    }
    return true;
}

// True when the leaf is physically empty (no cells at all)
// under a fresh read latch — the unlink precondition of 05
// section 5.4, checked after the collection pass has had its
// chance to make an Empty-state leaf physically empty.
std::expected<bool, ErrorState> leaf_is_empty(DbInner& inner,
                                              PageId leaf_id) {
    auto fetched = inner.pool.fetch(leaf_id, LatchMode::kRead);
    if (!fetched) return std::unexpected(fetched.error());
    TreePage view(fetched.value().bytes());
    return view.type() == PageType::kLeaf && view.cell_count() == 0;
}

}  // namespace

// ------------------------------------------------------------------
// One bounded round (05 section 5.3)
// ------------------------------------------------------------------

std::expected<VacuumRoundResult, ErrorState> run_vacuum_round(
    DbInner& inner, std::string_view trigger) {
    const internal::Config& cfg = inner.config();
    const auto started = std::chrono::steady_clock::now();
    // The start line of 00 section 5.3, symmetric with the
    // checkpoint task's: every round names its trigger
    // (interval, garbage-share, delete-count, or manual),
    // whether or not it finds work; the summary line below
    // still only follows a round that did work.
    inner.text_log().info(
        "vacuum", "start (trigger=" + std::string(trigger) + ")");
    // The aborted-outcome eligibility set for the round-end
    // drop, snapshotted before any phase runs: only outcomes
    // already published NOW can be retired by this round's
    // pass, because the pass is guaranteed to walk every leaf
    // after this point — an outcome published mid-pass may
    // name versions on leaves the pass already walked.
    const std::unordered_set<TxId> aborted_at_start =
        inner.aborted_tx_ids();
    Round round{inner,
                inner.oldest_active_snapshot(),
                started + std::chrono::milliseconds(cfg.vacuum_max_ms),
                cfg.vacuum_max_pages,
                VacuumRoundResult{},
                false,
                false,
                aborted_at_start};

    // Quarantine release first: pages unlinked by earlier
    // rounds whose epoch has passed rejoin the free set before
    // any candidate is judged (their entries carry no garbage,
    // so this is bookkeeping, charged to no quantum). The
    // deferred chain frees of 06 section 5.3 are pumped at the
    // same point (their pages likewise carry no garbage once
    // freed; the count is not tallied — the chains were never
    // this round's work).
    round.result.quarantined_released =
        inner.release_quarantined_pages();
    inner.release_deferred_chain_frees();

    // Phase 0 — evaluation and the overflow refresh (05
    // section 3). An overflow page's garbage figure is not
    // image-derived: it follows its referencing version's
    // collectability, and vacuum evaluating the version is
    // the refresh's only trigger. So before any candidate is
    // chosen, the round evaluates every in-tree leaf against
    // its horizon — refreshing the chain figures of the
    // versions it finds collectable (the full page size per
    // chain page) and of the ones it retains (zero) — and
    // records each leaf's aggregate garbage for the ranking
    // below. Evaluation is bookkeeping, not collection work:
    // it is bounded by the round's time budget and the stop
    // flag, never by the page quantum, so a round whose
    // quantum is already spoken for still leaves exact
    // figures behind — the totals the garbage-ratio trigger
    // reads (05 section 6) and the next round's candidates
    // both depend on them. A leaf the pass does not reach
    // (the deadline intervened) simply keeps its stale
    // figures, the delay 05 section 3 explicitly accepts.
    std::map<PageId, std::uint64_t> aggregate_garbage;
    {
        const std::vector<FsmEntry> pre = inner.fsm().entries();
        for (PageId id = 0; id < pre.size(); ++id) {
            if (std::chrono::steady_clock::now() >= round.deadline ||
                inner.scheduler().stop_requested()) {
                break;
            }
            const FsmEntry& entry = pre[static_cast<std::size_t>(id)];
            if (entry.kind != FsmKind::kTreeLeaf) continue;
            if (entry.state != FsmState::kInTree &&
                entry.state != FsmState::kEmpty) {
                continue;
            }
            auto aggregate = evaluate_leaf(inner, id, round.horizon);
            if (!aggregate) return std::unexpected(aggregate.error());
            if (aggregate.value() > 0) {
                aggregate_garbage[id] = aggregate.value();
            }
        }
    }

    // The candidate set is a snapshot of the FSM: Empty-state
    // leaves first (05 section 5.3 — an unlinked leaf stops
    // costing descent and scan work at all), then garbage
    // leaves by aggregate garbage, heaviest first — the
    // leaf's own garbage plus its collectable chains'
    // (05 section 6: a chain is a candidate through its
    // referencing leaf, ranked by its aggregate). Entries can go
    // stale under the round (a foreground split rewrites the
    // figures; a page can even change role), so every step
    // re-derives its decisions from the latched page image and
    // the round's horizon — the snapshot only chooses WHERE to
    // look, never WHAT is collectable.
    std::vector<PageId> empty_candidates;
    struct GarbageCandidate {
        PageId id;
        std::uint64_t aggregate_garbage;
    };
    std::vector<GarbageCandidate> garbage_candidates;
    const std::vector<FsmEntry> snapshot = inner.fsm().entries();
    const std::size_t entries_size = snapshot.size();
    {
        const std::uint64_t page_bytes = kPageSize;
        for (PageId id = 0; id < entries_size; ++id) {
            const FsmEntry& entry = snapshot[static_cast<std::size_t>(id)];
            if (entry.kind != FsmKind::kTreeLeaf) continue;
            if (entry.state == FsmState::kEmpty) {
                empty_candidates.push_back(id);
            } else if (entry.state == FsmState::kInTree &&
                       cfg.vacuum_dead_percent_threshold > 0) {
                // The per-page candidacy rule: the page's
                // garbage share of its used bytes (page size
                // minus free bytes) crosses the configured
                // percent — with the garbage taken as the
                // leaf's aggregate, so a leaf whose garbage
                // is mostly overflow chain is a candidate on
                // the chain's footprint, not just its in-leaf
                // bytes. A leaf phase 0 did not reach falls
                // back to its FSM entry's figure, the
                // pre-refresh behaviour.
                const auto evaluated = aggregate_garbage.find(id);
                const std::uint64_t aggregate =
                    evaluated != aggregate_garbage.end()
                        ? evaluated->second
                        : entry.garbage_bytes;
                if (aggregate == 0) continue;
                const std::uint64_t used =
                    page_bytes > entry.free_bytes
                        ? page_bytes - entry.free_bytes
                        : 1;
                if (aggregate * 100 >=
                    used * cfg.vacuum_dead_percent_threshold) {
                    garbage_candidates.push_back(
                        GarbageCandidate{id, aggregate});
                }
            }
        }
    }
    std::sort(garbage_candidates.begin(), garbage_candidates.end(),
              [](const GarbageCandidate& a, const GarbageCandidate& b) {
                  if (a.aggregate_garbage != b.aggregate_garbage) {
                      return a.aggregate_garbage > b.aggregate_garbage;
                  }
                  return a.id < b.id;
              });

    VacuumSink sink(inner);
    Tree tree(inner);
    // Leaves already handled this round (a leaf is evaluated at
    // most once per round, whichever phase reaches it first).
    std::vector<char> processed(entries_size, 0);

    // The unlink step, shared by every phase: the leaf must be
    // physically empty under a fresh latch; the splice itself
    // spends one page of quantum. On success the nested top
    // action is closed with the dummy CLR of 03 section 2.6 —
    // exactly as the abort and recovery paths close theirs —
    // the leaf's page is quarantined with the operation epoch
    // at the splice as its release point, and the chains the
    // erased separator and the leaf's high key referenced are
    // freed (reference removal first, 06 section 5.4).
    auto try_unlink = [&](PageId id) -> std::expected<void, ErrorState> {
        auto empty = leaf_is_empty(inner, id);
        if (!empty) return std::unexpected(empty.error());
        if (!empty.value()) return {};  // refilled, or never emptied
        if (!round.spend_page()) return {};
        auto unlinked = tree.unlink_empty_leaf(id, sink);
        if (!unlinked) return std::unexpected(unlinked.error());
        if (!unlinked.value().unlinked) return {};
        ++round.result.pages_touched;
        LogRecord dummy;
        dummy.type = LogRecordType::kCLR;  // tx 0, undo_next 0
        dummy.page_id = 0;
        auto closed = inner.append_log_record(dummy);
        if (!closed) return std::unexpected(closed.error());
        inner.note_page_quarantined(id, inner.op_tickets_issued());
        auto freed =
            free_chain_pages(round, unlinked.value().separator_chain_head);
        if (!freed) return std::unexpected(freed.error());
        freed = free_chain_pages(round,
                                 unlinked.value().high_key_chain_head);
        if (!freed) return std::unexpected(freed.error());
        return {};
    };

    // Phase 1 — Empty-state leaves first (05 section 6): an
    // Empty leaf can still physically hold its collectable
    // tombstone, so collection runs before the unlink check.
    for (const PageId id : empty_candidates) {
        if (!round.budget_left()) {
            round.cut_short = true;
            break;
        }
        processed[static_cast<std::size_t>(id)] = 1;
        auto collected = collect_leaf(round, id);
        if (!collected) return std::unexpected(collected.error());
        if (!round.budget_left()) {
            round.cut_short = true;
            break;
        }
        auto unlinked = try_unlink(id);
        if (!unlinked) return std::unexpected(unlinked.error());
    }

    // Phase 2 — garbage leaves, heaviest first (05 section 6).
    // A rewrite that leaves the leaf physically empty unlinks
    // it in the same round (05 section 5.2: a leaf whose last
    // live entry vacuum collected proceeds to stage 2).
    for (const GarbageCandidate& candidate : garbage_candidates) {
        if (!round.budget_left()) {
            round.cut_short = true;
            break;
        }
        if (processed[static_cast<std::size_t>(candidate.id)]) continue;
        processed[static_cast<std::size_t>(candidate.id)] = 1;
        auto collected = collect_leaf(round, candidate.id);
        if (!collected) return std::unexpected(collected.error());
        if (collected.value()) {
            if (!round.budget_left()) {
                round.cut_short = true;
                break;
            }
            auto unlinked = try_unlink(candidate.id);
            if (!unlinked) return std::unexpected(unlinked.error());
        }
    }

    // Phase 3 — the discovery sweep. An FSM entry is recomputed
    // only when its page is dirtied (05 section 3), so a
    // version that became collectable when its successor's
    // transaction COMMITTED — after the leaf was last dirtied —
    // is invisible in the figures: the entry still shows the
    // successor as active and the garbage as zero. The design
    // anticipates exactly this lag (05 section 3: a stale
    // figure "can delay a chain's collection to the round that
    // examines its leaf"), so a round with quantum left
    // examines the remaining in-tree leaves in PageID order and
    // lets collect_leaf re-derive every decision from the
    // latched image and the CURRENT status table. The sweep is
    // what collects committed tombstones in-session (the
    // delete-pressure trigger of 05 section 6 exists to summon
    // rounds for them), and it costs no quantum for leaves with
    // nothing to collect.
    for (PageId id = 0; id < entries_size; ++id) {
        if (!round.budget_left()) {
            round.cut_short = true;
            break;
        }
        if (processed[static_cast<std::size_t>(id)]) continue;
        const FsmEntry& entry =
            snapshot[static_cast<std::size_t>(id)];
        if (entry.kind != FsmKind::kTreeLeaf ||
            entry.state != FsmState::kInTree) {
            continue;
        }
        processed[static_cast<std::size_t>(id)] = 1;
        auto collected = collect_leaf(round, id);
        if (!collected) return std::unexpected(collected.error());
        if (collected.value()) {
            if (!round.budget_left()) {
                round.cut_short = true;
                break;
            }
            auto unlinked = try_unlink(id);
            if (!unlinked) return std::unexpected(unlinked.error());
        }
    }

    // The round ends: the delete-count trigger's baseline
    // moves to the current counter (05 section 6 — the arm
    // measures deletes since vacuum last ran), and the status
    // table drops the finished outcomes at or below the round's
    // horizon (01 section 4.3, rule 3), which is what bounds
    // the table's growth over a long-lived database. The
    // aborted arm of the drop is gated on this round having
    // run a COMPLETE pass — no phase cut short, and no aborted
    // trace left behind in a retained spill batch (05 section
    // 4.1's whole-batch rule can defer one past the pass) —
    // and on the eligibility set snapshotted at round start:
    // the pass is what physically retired those outcomes'
    // versions and deleter marks. Outcomes named by batches
    // this round (or an earlier one) RELEASED are gated
    // inside the drop itself, on the release points the
    // severing registered: they drop on the first later round
    // whose epoch has passed them (see
    // DbInner::drop_status_outcomes_below).
    inner.set_vacuum_delete_baseline(inner.committed_delete_count());
    inner.drop_status_outcomes_below(
        round.horizon, aborted_at_start,
        /*complete_pass=*/!round.cut_short &&
            !round.batch_aborted_leftovers);

    if (round.result.did_work()) {
        const auto duration = std::chrono::duration_cast<
            std::chrono::milliseconds>(
            std::chrono::steady_clock::now() - started);
        inner.text_log().info(
            "vacuum",
            "done versions_reclaimed=" +
                std::to_string(round.result.versions_reclaimed) +
                " pages_touched=" +
                std::to_string(round.result.pages_touched) +
                " duration_ms=" + std::to_string(duration.count()));
    }
    return round.result;
}

// ------------------------------------------------------------------
// Scheduler registration (05 section 6, 00 section 6.1)
// ------------------------------------------------------------------

void register_vacuum_task(DbInner& inner) {
    const internal::Config& cfg = inner.config();
    TaskSpec spec;
    spec.name = "vacuum";
    spec.interval = std::chrono::seconds(cfg.vacuum_interval_seconds);
    spec.priority = 0;  // before checkpoint (00 section 6.1)
    spec.wal_dependent = true;
    // The workload trigger of 05 section 6, evaluated by the
    // scheduler on every wakeup: either arm suffices. The
    // garbage arm compares the FSM's total garbage against the
    // database's page bytes at the configured percent; the
    // delete arm compares committed deletes against the
    // baseline the last round left. A threshold of 0 disables
    // its arm. The predicate only reads atomics and the FSM's
    // own locked total, so it is cheap and safe under the
    // scheduler's evaluation lock.
    const std::uint64_t dead_percent = cfg.vacuum_dead_percent_threshold;
    const std::uint64_t delete_threshold = cfg.vacuum_delete_threshold;
    spec.run = [&inner, dead_percent, delete_threshold](TaskTrigger trigger)
        -> std::expected<TaskOutcome, ErrorState> {
        // The trigger name the round's start line carries (00
        // section 5.3): the scheduler's TaskTrigger distinguishes
        // interval / workload / requested; for a workload run the
        // specific arm is re-evaluated here — the predicate's own
        // terms, garbage share first — so the line names the arm
        // that actually fired (a tie or a just-cleared predicate
        // degrades to the other arm, never to a wrong claim of
        // manual or interval).
        std::string_view trigger_name = "manual";
        if (trigger == TaskTrigger::kInterval) {
            trigger_name = "interval";
        } else if (trigger == TaskTrigger::kWorkload) {
            const std::uint64_t total_bytes =
                inner.page_count() * static_cast<std::uint64_t>(kPageSize);
            const bool garbage_due =
                dead_percent > 0 && total_bytes > 0 &&
                inner.fsm().total_garbage_bytes() * 100 >=
                    total_bytes * dead_percent;
            const bool deletes_due =
                delete_threshold > 0 &&
                inner.committed_delete_count() -
                        inner.vacuum_delete_baseline() >=
                    delete_threshold;
            trigger_name = garbage_due    ? "garbage-share"
                           : deletes_due  ? "delete-count"
                                          : "garbage-share";
        }
        auto round = run_vacuum_round(inner, trigger_name);
        if (!round) return std::unexpected(round.error());
        return round.value().did_work() ? TaskOutcome::kDidWork
                                        : TaskOutcome::kIdle;
    };
    // The workload arm is registered only when at least one of
    // its thresholds is enabled — the checkpoint task's rule in
    // start_scheduler — so a configuration that disables every
    // trigger leaves the task unable to fire and the scheduler
    // threadless.
    if (dead_percent == 0 && delete_threshold == 0) {
        inner.scheduler().register_task(std::move(spec));
        return;
    }
    spec.workload_due = [&inner, dead_percent, delete_threshold] {
        if (dead_percent > 0) {
            const std::uint64_t total_bytes =
                inner.page_count() * static_cast<std::uint64_t>(kPageSize);
            if (total_bytes > 0 &&
                inner.fsm().total_garbage_bytes() * 100 >=
                    total_bytes * dead_percent) {
                return true;
            }
        }
        if (delete_threshold > 0 &&
            inner.committed_delete_count() -
                    inner.vacuum_delete_baseline() >=
                delete_threshold) {
            return true;
        }
        return false;
    };
    inner.scheduler().register_task(std::move(spec));
}

}  // namespace jomodb
