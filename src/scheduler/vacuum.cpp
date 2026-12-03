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
// (bounded by the head's declared total length, stopping at
// the first non-overflow page), split from the marking so the
// round can spend quantum page by page as it marks. The
// enumeration reads the pages, so it must complete before any
// page is freed — a freed page could be reused and rewritten
// under the walk (06 section 5.3).
std::expected<std::vector<PageId>, ErrorState> enumerate_chain(
    DbInner& inner, PageId head) {
    std::vector<PageId> pages;
    PageId current = head;
    std::uint64_t bound = 0;  // page-count bound from the head's total
    while (current != kNoPage) {
        auto guard = inner.pool.fetch(current, LatchMode::kRead);
        if (!guard) return std::unexpected(guard.error());
        if (!OverflowPage::is_overflow_image(guard.value().bytes())) {
            break;  // the unpublished tail of a partial chain
        }
        const OverflowPage page(guard.value().bytes());
        if (pages.empty()) {
            bound = (page.total_length() + kOverflowPayloadSize - 1) /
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
LeafWalk walk_leaf(DbInner& inner, const TreePage& page,
                   std::uint64_t horizon) {
    LeafWalk walk;
    const std::size_t content_span = kPageSize - page.content_start();
    walk.garbage_bytes = content_span - page.live_content_bytes();
    constexpr std::uint64_t kUnbounded = ~std::uint64_t{0};
    const std::size_t cells = page.cell_count();
    std::size_t slot = 0;
    while (slot < cells) {
        std::size_t group_end = slot + 1;
        while (group_end < cells &&
               same_key(page.leaf_cell(group_end),
                        page.leaf_cell(slot))) {
            ++group_end;
        }
        bool have_successor = false;
        std::uint64_t successor_csn = 0;
        bool group_any_survivor = false;
        const PageId group_key_chain =
            page.leaf_cell(slot).key_chain_head;
        for (std::size_t i = slot; i < group_end; ++i) {
            const TreePage::LeafCell cell = page.leaf_cell(i);
            const FsmTxResolution creator =
                resolve_status(inner, cell.creator);
            bool keep = true;
            if (creator.outcome == FsmTxResolution::Outcome::kAborted) {
                keep = false;  // rule 3; not a successor either
            } else if (creator.outcome ==
                       FsmTxResolution::Outcome::kActive) {
                have_successor = true;
                successor_csn = kUnbounded;
            } else {
                const std::uint64_t csn = resolution_csn(creator);
                if (!have_successor) {
                    bool tombstone = false;
                    if (cell.deleter != 0) {
                        const FsmTxResolution deleter =
                            resolve_status(inner, cell.deleter);
                        if (resolution_committed(deleter) &&
                            resolution_csn(deleter) <= horizon) {
                            tombstone = true;
                        }
                    }
                    keep = !tombstone;
                } else {
                    keep = successor_csn > horizon;
                }
                have_successor = true;
                successor_csn = csn;
            }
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
        if (!group_any_survivor && group_key_chain != kNoPage) {
            walk.key_chains.push_back(group_key_chain);
        }
        if (group_any_survivor && group_key_chain != kNoPage) {
            walk.retained_chains.push_back(group_key_chain);
        }
        slot = group_end;
    }
    return walk;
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
    const LeafWalk walk = walk_leaf(inner, page, horizon);
    std::uint64_t aggregate = walk.garbage_bytes;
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
    const LeafWalk walk = walk_leaf(inner, page, round.horizon);
    if (walk.collected == 0 && walk.marks_cleared == 0) return false;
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

    // The survivor image: same header facts (high key — whose
    // chain the page keeps referencing — and right link), the
    // surviving cells compacted in slot order. A subset of a
    // page that fit always fits.
    PageImage fresh{};
    TreePage::init(std::span<std::byte, kPageSize>(fresh),
                   PageType::kLeaf, /*level=*/0,
                   page.high_key_descriptor());
    TreePage rebuilt{std::span<std::byte, kPageSize>(fresh)};
    rebuilt.set_right_link(page.right_link());
    for (const TreePage::LeafCellData& data : walk.survivors) {
        if (!rebuilt.insert_leaf_cell(rebuilt.cell_count(), data)) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
    }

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
    round.result.versions_reclaimed += walk.collected;
    ++round.result.pages_touched;

    // Only now — the rewrite that dropped the chain heads is
    // logged — are the chains freed (06 section 5.4). The
    // guard is released first: freeing walks the chain pages
    // through the pool, and holding the leaf's write latch
    // across it would only widen the latch footprint.
    guard = PageGuard{};
    for (const PageId head : walk.value_chains) {
        auto freed = free_chain_pages(round, head);
        if (!freed) return std::unexpected(freed.error());
    }
    for (const PageId head : walk.key_chains) {
        auto freed = free_chain_pages(round, head);
        if (!freed) return std::unexpected(freed.error());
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
    Round round{inner,
                inner.oldest_active_snapshot(),
                started + std::chrono::milliseconds(cfg.vacuum_max_ms),
                cfg.vacuum_max_pages,
                VacuumRoundResult{}};
    // The aborted-outcome eligibility set for the round-end
    // drop, snapshotted before any phase runs: only outcomes
    // already published NOW can be retired by this round's
    // pass, because the pass is guaranteed to walk every leaf
    // after this point — an outcome published mid-pass may
    // name versions on leaves the pass already walked.
    const std::unordered_set<TxId> aborted_at_start =
        inner.aborted_tx_ids();

    // Quarantine release first: pages unlinked by earlier
    // rounds whose epoch has passed rejoin the free set before
    // any candidate is judged (their entries carry no garbage,
    // so this is bookkeeping, charged to no quantum).
    round.result.quarantined_released =
        inner.release_quarantined_pages();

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
    // run a COMPLETE pass — no phase cut short — and on the
    // eligibility set snapshotted at round start: the pass is
    // what physically retired those outcomes' versions and
    // deleter marks (see DbInner::drop_status_outcomes_below).
    inner.set_vacuum_delete_baseline(inner.committed_delete_count());
    inner.drop_status_outcomes_below(round.horizon, aborted_at_start,
                                     /*complete_pass=*/!round.cut_short);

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
