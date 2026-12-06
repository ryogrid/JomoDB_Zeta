#pragma once

// DbInner: the shared internal state behind the Db handle (decision
// D12). Holds the disk manager, the (segmented, ARIES) log manager,
// the buffer pool, and the lock manager; the page allocator lives
// here (02 section 6), the root latch guards the in-memory root
// PageId (01 section 4), and a registry tracks live transactions so
// the internal close() can force-roll-back the ones still
// active and shutdown() can abort and account for every one of
// them (06 section 1).
//
// Restart state lives in the meta page (design-mvcc/03 section
// 6): two copies inside the DB file, published alternately with
// increasing generations. The checkpoint protocol of 03 section 4
// lives in wal/checkpoint.cpp, behind take_checkpoint() (sharp)
// and run_checkpoint() (fuzzy); recovery is recovery/recovery.cpp.
// The configuration the instance was opened with (00 section 4)
// is stored here and consumed by the scheduler (00 section 6),
// the text logger, and the components' own settings.

#include <atomic>
#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <shared_mutex>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "common/config.hpp"
#include "common/text_log.hpp"
#include "scheduler/scheduler.hpp"
#include "tx/memory_budget.hpp"
#include "storage/buffer_pool.hpp"
#include "storage/disk_manager.hpp"
#include "storage/free_space_map.hpp"
#include "jomodb/jomodb.hpp"
#include "tx/lock_manager.hpp"
#include "wal/checkpoint.hpp"
#include "wal/log_manager.hpp"
#include "wal/log_record.hpp"
#include "storage/meta_page.hpp"
#include "storage/page.hpp"
#include "core/tx_state.hpp"

namespace jomodb {

// The transaction manager's answer about one transaction ID
// (design-mvcc/01 section 4.3): active, committed with its
// commit sequence, aborted, or unknown — no entry, which
// visibility reads as "committed at sequence 0" (sound by the
// horizon rule: outcomes are dropped only below the vacuum
// horizon, and a transaction that never published an outcome
// here — a read-only transaction, a recovered page's creator —
// has no version whose resolution could come out differently).
struct TxStatus {
    enum class Kind { kActive, kCommitted, kAborted, kUnknown };
    Kind kind = Kind::kUnknown;
    std::uint64_t commit_sequence = 0;  // valid when kCommitted
};

struct DbInner {
    // Create path: the DB file is new; the initial checkpoint is
    // appended before returning, so a created database is born
    // with a completed checkpoint as its restart point. Open path:
    // both files exist; loads the meta page (or reconstructs it
    // through the 03 section 6.5 ladder), analyzes the retained
    // log, and runs ARIES recovery (design-mvcc/04) before
    // returning.
    static std::expected<std::shared_ptr<DbInner>, ErrorState> create(const std::string& path,
                                                   const Options& options);
    static std::expected<std::shared_ptr<DbInner>, ErrorState> open_existing(
        const std::string& path, const Options& options);
    // The internal open entry points of 00 section 4.3: the host
    // (the public facade after discovery, or a test) hands over
    // the effective configuration outright. The Config's
    // frame_count is the pool size here — the public path stamps
    // Options::frame_count into it before calling, which is how
    // Options keeps precedence there (00 section 4.3). The
    // two-argument forms above run with the compiled-in defaults
    // (plus the Options frame count) and no configuration file.
    static std::expected<std::shared_ptr<DbInner>, ErrorState> create(
        const std::string& path, const Options& options,
        const internal::LoadedConfig& loaded);
    static std::expected<std::shared_ptr<DbInner>, ErrorState> open_existing(
        const std::string& path, const Options& options,
        const internal::LoadedConfig& loaded);

    // `log_start` is the log manager's starting offset (0 for a new
    // database, recovery's valid_log_end when reopening) and
    // `tx_id_seed` the first transaction ID to hand out (past every
    // ID the log already mentions, so IDs never repeat while their
    // records are retained). `meta` is the current meta page
    // content and `meta_copy` the physical copy holding it (the
    // next publish writes the other one, 03 section 6.1).
    // `loaded_config` is the configuration the instance was opened
    // with (00 section 4.3): stored for the components that
    // consume it (checkpoint triggers, the text logger).
    DbInner(DiskManager&& disk_manager, std::size_t frame_count,
            MetaPage meta, MetaCopy meta_copy, std::string path,
            std::uint64_t segment_size, Lsn log_start,
            std::uint64_t tx_id_seed,
            internal::LoadedConfig loaded_config);
    DbInner(const DbInner&) = delete;
    DbInner& operator=(const DbInner&) = delete;
    // Best-effort internal close if shutdown() never succeeded
    // (07 section 1).
    ~DbInner();

    // The graceful shutdown protocol of 07 section 1 — since
    // D17 the ONLY public termination operation: enter the
    // closing state FIRST (so no new transaction can begin),
    // abort every still-active transaction, verify that none
    // remains active, then take the shutdown checkpoint
    // (take_checkpoint with the clean-shutdown flag, which makes
    // the DB file durable and complete before the certificate is
    // published) and close the files. On success the instance is
    // fully terminated (the destructor's internal close()
    // becomes a no-op). A successful shutdown is idempotent; a
    // failed one returns the first error encountered, leaves
    // the Db closing WITH THE FILES STILL OPEN, and may be
    // retried.
    std::expected<void, ErrorState> shutdown();
    bool is_closed() const { return closed_.load(); }
    // The closing state (shutdown semantics, 07 section 1): set
    // before the abort pass, it refuses new transactions at the
    // transaction layer (Db::begin, Tx::check_usable) while the
    // tree layer — which refuses raw operations only once
    // closed_ is set — stays usable for the aborts' undo. closed_
    // is set when the abort pass is done, exactly as in close().
    bool is_closing() const { return closing_.load(); }

    // Page allocator (02 section 6, design-mvcc/05 section
    // 5.5): hands out the lowest Free page the FSM knows about
    // first — a reused PageID needs no meta page rewrite, the
    // file does not grow — and only extends the file (meta
    // page_count, rewritten as before) when no reusable page
    // exists. The caller formats the page itself via
    // BufferPool::new_page.
    std::expected<PageId, ErrorState> allocate_page();
    // The batch form: `count` PageIds under one meta page
    // rewrite (for the extension part). Overflow chain creation
    // (design-mvcc/06 section 3.3) allocates a whole chain this
    // way — the chain's pages must all be named before any is
    // filled, because each page carries its successor's PageId.
    // The IDs are NOT necessarily consecutive: reused Free
    // pages (lowest first) precede the freshly extended range.
    std::expected<std::vector<PageId>, ErrorState> allocate_pages(
        std::size_t count);

    // ---- Page-kind bookkeeping (design-mvcc/05 section 2,
    // design-mvcc/06 section 5.4) --------------------------------
    // This vocabulary is now backed by the free space map
    // itself (storage/free_space_map.hpp): the FSM's entry for
    // a page IS its kind/state record, with the byte figures
    // alongside. Overflow chain creation registers its pages
    // InUse; chain freeing (abort cleanup, the detached-chain
    // transition, recovery's loser cleanup) marks them Free;
    // tree pages are registered — with their figures recomputed
    // from the published image — through note_tree_page below.
    // The translations are mechanical: the FSM's Empty state
    // reads back as kInTree (the page is in the tree; emptiness
    // is the FSM's finer distinction), Quarantined — which this
    // phase never produces — would also read back as kInTree.
    enum class PageKind : std::uint8_t {
        kTreeLeaf,
        kTreeInternal,
        kOverflow,
    };
    enum class PageState : std::uint8_t {
        kInTree,  // a linked tree page
        kInUse,   // an overflow page in a retained chain
        kFree,    // detached and reusable
    };
    struct PageKindEntry {
        PageKind kind = PageKind::kOverflow;
        PageState state = PageState::kInUse;
    };
    void note_page_kind(PageId id, PageKind kind, PageState state);
    // Recomputes a tree page's FSM entry from its (post-
    // operation) image and publishes it: kind from the header,
    // state, and the exact free/garbage figures of 05 section
    // 2, with version collectability resolved against the
    // status table and the current vacuum horizon. This is the
    // recompute half of 05 section 3's update table — the
    // logging sinks call it for every tree page they publish,
    // so dirtying a page and updating its FSM entry are one
    // combined step, as the design prescribes.
    void note_tree_page(PageId id, const PageImage& image);
    // Marks a page Free, preserving its recorded kind (an
    // unrecorded page is taken to be an overflow page — chain
    // freeing is the only caller, and freeing is idempotent:
    // marking a Free page Free again is a no-op, design-mvcc/06
    // section 5.3).
    void mark_page_free(PageId id);
    std::optional<PageKindEntry> page_kind(PageId id) const;

    // The free space map (design-mvcc/05): owned here, next to
    // the buffer pool, as the design prescribes. The checkpoint
    // writer serialises it (wal/checkpoint.cpp); vacuum — the
    // next task — is its other consumer.
    FreeSpaceMap& fsm() { return fsm_; }
    const FreeSpaceMap& fsm() const { return fsm_; }

    // The open-time FSM correction of 05 section 7, run once by
    // open_existing after recovery (and on the fast path, where
    // it is the only pass): the entry array is rebuilt by a
    // reachability walk from the root — tree pages and the
    // pages of every chain a retained cell or header references
    // are reached and get entries computed from their images
    // (overflow pages keep the garbage figure the loaded
    // snapshot carried, the one figure that is not
    // image-derived); every other page is Free. This is the
    // catch-all that recovers leaked chain pages (06 section
    // 5.3): a page no retained version reaches is reusable no
    // matter what any snapshot claimed. When no snapshot was
    // loaded the same walk IS the section 7 rebuild, and a torn
    // page met while classifying fails the open with
    // Error::Corrupt, as the design states for the rebuild scan;
    // with a snapshot loaded, classification of an unreached
    // page is best-effort (its bytes are irrelevant — it is
    // Free either way). One refinement, for the free list's
    // safety: a torn tree page in correction mode does not
    // fail the open (03 section 3.2 surfaces it at access; the
    // root is verified separately by open_existing), but it
    // makes the walk incomplete, and an incomplete walk frees
    // nothing — pages it could not reach keep their snapshot
    // entries, because "not reached" no longer proves "not
    // live". `snapshot_loaded` says which case ran, for the
    // text log line.
    std::expected<void, ErrorState> rebuild_fsm(bool snapshot_loaded);

    // Transaction IDs come from this counter (06 section 1). The
    // meta page's next_tx_id is refreshed from it whenever the meta
    // page is rewritten, and the open path seeds the counter past
    // the log's maximum, so an ID is never reused.
    TxId allocate_tx_id() { return next_tx_id_.fetch_add(1); }

    // Live-transaction registry (06 section 1): Db::begin
    // registers, ~Tx unregisters. The internal close()
    // force-rolls-back every registered transaction that is
    // still active; shutdown() aborts them and verifies through
    // active_tx_count() that none remains active. Registration
    // re-checks the closing / closed state under the registry
    // mutex: once shutdown() (or the internal close()) has set
    // it, no registration can slip in behind the abort pass — a
    // begin() that loses that race fails with
    // Error::DbClosed instead.
    bool try_register_tx(TxState* state);
    void unregister_tx(TxState* state);
    std::size_t active_tx_count();

    // ---- MVCC status table and snapshots (design-mvcc/01
    // section 4) -----------------------------------------------
    // The commit sequence counts published commits: it holds 0
    // at open ("nothing published yet") and publication allocates
    // by incrementing first, so the first published commit
    // sequence is 1 and 0 stays reserved for the frozen sentinel
    // (committed-at-0). Snapshot assignment, publication, and
    // status reads all take status_mutex_, which is what orders
    // a snapshot against the publications it must or must not
    // see (01 section 4.3, rule 1).

    // Db::begin's snapshot assignment: registers `tx` as active
    // and returns the current commit sequence as its snapshot
    // S(T). Called before try_register_tx; a begin that then
    // fails retires the entry with retire_tx_status.
    std::uint64_t begin_snapshot(TxId tx);
    // Commit's publication step (01 section 4.3, rule 1): runs
    // after the Commit record's WAL flush — allocates the next
    // commit sequence and records committed@csn. From this
    // moment, snapshots at or past the returned sequence resolve
    // the transaction's versions as visible.
    std::uint64_t publish_committed(TxId tx);
    // Abort's publication step (01 section 4.3, rule 2): records
    // the aborted outcome. The abort procedure calls this only
    // after its undo has fully run, so no cell can still name
    // the transaction as a live creator/deleter when the outcome
    // becomes visible to vacuum. One caller is the exception:
    // commit phase 1's I/O failure (07 section 7.3) publishes
    // without undo, deliberately — its versions and deleter
    // marks stay in the chains under this entry's protection,
    // and drop_status_outcomes_below's aborted arm carries the
    // conditions that keep that sound.
    void publish_aborted(TxId tx);
    // Drops a transaction's status entry without an outcome.
    // Only for endings that provably published no versions and
    // no deleter marks — a read-only transaction's commit or
    // rollback, a failed begin — where "unknown" (committed at
    // 0) can never be consulted about this ID.
    void retire_tx_status(TxId tx);
    // The status table's answer for one ID (01 section 5.1's
    // status(x)): a short critical section, taken per cell by
    // the version store's visibility walk.
    TxStatus status_of(TxId tx) const;
    // The current commit sequence (the value a begin right now
    // would snapshot).
    std::uint64_t commit_sequence() const;
    // The vacuum horizon of 01 section 7: the oldest snapshot
    // among live (still-active) transactions, or the current
    // commit sequence when none is live. Phase 3's vacuum
    // consumes this; versions a live snapshot can still resolve
    // to are never reclaimed.
    std::uint64_t oldest_active_snapshot() const;
    // The IDs whose outcome is currently published as
    // aborted. A vacuum round snapshots this set at its start:
    // the snapshot is the eligibility set for the aborted arm
    // of drop_status_outcomes_below below.
    std::unordered_set<TxId> aborted_tx_ids() const;
    // Drops finished status outcomes a vacuum round at
    // `horizon` no longer needs (01 section 4.3, rule 3). The
    // two arms have different soundness arguments:
    //
    //   - A COMMITTED outcome with csn <= horizon drops
    //     unconditionally: after the drop the ID reads as
    //     unknown — committed at sequence 0 — which is exact
    //     for every snapshot that can still exist, because
    //     every live snapshot is at or past the horizon.
    //   - An ABORTED outcome drops only when BOTH hold: the
    //     round ran a COMPLETE collection pass (no phase cut
    //     by the page quantum, the time quantum, or the stop
    //     flag), and the ID is in `aborted_at_round_start`,
    //     the set snapshotted when that pass began. The extra
    //     conditions exist because one abort path breaks rule
    //     2's premise: commit phase 1's I/O failure (07 section
    //     7.3) publishes the aborted outcome WITHOUT running
    //     undo, so the transaction's versions and deleter marks
    //     are still physically in the chains, invisible only
    //     because the entry resolves them as aborted. Dropping
    //     the entry would read the ID as committed at 0 — the
    //     inserts would become visible and the marks would
    //     take effect. A complete pass is what retires the
    //     physical traces: it collects the aborted versions
    //     (05 section 4, rule 3) and clears the aborted
    //     deleter marks on the survivors of every leaf, after
    //     which no cell can still consult the ID. An ID that
    //     aborted DURING the pass is not in the snapshot set —
    //     the pass may have walked its leaves before the
    //     outcome was published — so it waits for a later
    //     round.
    //   - Even a complete pass is not sufficient for an ID
    //     named by defer_aborted_outcome_drop below: a spill
    //     batch the pass RELEASED is unlinked, but a reader
    //     that copied the batch's head before the severing
    //     may still be streaming it under its operation
    //     ticket, resolving statuses with no latch held (01
    //     section 5.2). Such an ID drops only once the
    //     operation epoch has passed the release point
    //     recorded for its batch — the same drain condition
    //     that frees the batch's pages — re-checked here on
    //     every call.
    //
    // Active entries are never dropped.
    void drop_status_outcomes_below(
        std::uint64_t horizon,
        const std::unordered_set<TxId>& aborted_at_round_start,
        bool complete_pass);
    // Records that the aborted outcome of `tx` — published,
    // in the one case that matters, by commit phase 1's I/O
    // failure without undo (07 section 7.3) — must not be
    // dropped until the operation epoch passes
    // `release_after`, the release point of a spill batch
    // vacuum unlinked while the batch still named the
    // transaction (as a record's creator, or as a deleter
    // mark on one). Vacuum calls this at the severing, with
    // the same value it records in the batch pages'
    // quarantine entries; repeated calls keep the largest
    // point, so an ID named by several released batches waits
    // for all of them. The drop re-checks the point against
    // oldest_active_op_ticket() on every round and forgets
    // the deferral once it has drained.
    void defer_aborted_outcome_drop(TxId tx,
                                    std::uint64_t release_after);

    // ---- Operation epochs and tree-page quarantine
    // (design-mvcc/05 sections 5.3 and 5.4) -------------------
    // Vacuum unlinks an empty leaf, but the leaf's PageID must
    // not be reused while any tree operation that was in
    // flight at the splice could still hold the ID — a scan
    // following right links, a descent that copied the ID out
    // of a parent — because the holder would find a page of a
    // different key range (or a different kind) under it. The
    // mechanism is an operation epoch: every public Tree
    // operation takes a ticket on entry (begin_op_ticket) and
    // returns it on exit. Tickets are numbered by a monotone
    // counter. When vacuum unlinks a leaf it records the
    // counter's value at the splice as the page's
    // `release_after`; the page sits in the FSM's Quarantined
    // state — visible, accounted, but not allocatable — until
    // every ticket numbered <= release_after has been returned
    // (oldest_active_op_ticket() > release_after), at which
    // point release_quarantined_pages() moves it to Free.
    // Overflow chain pages are never quarantined: no descent
    // holds a chain PageID the way descents hold tree PageIDs.
    // They have their own deferral instead — the deferred
    // chain frees of 06 section 5.3, below — because a reader
    // CAN hold a chain's address across the latch release that
    // follows its resolution of a version (01 section 5.2),
    // under the protection of its own liveness as an active
    // transaction.
    class OpTicket {
      public:
        OpTicket() = default;
        OpTicket(DbInner* inner, std::uint64_t number)
            : inner_(inner), number_(number) {}
        OpTicket(const OpTicket&) = delete;
        OpTicket& operator=(const OpTicket&) = delete;
        OpTicket(OpTicket&& other) noexcept
            : inner_(other.inner_), number_(other.number_) {
            other.inner_ = nullptr;
        }
        OpTicket& operator=(OpTicket&& other) noexcept {
            if (this != &other) {
                release();
                inner_ = other.inner_;
                number_ = other.number_;
                other.inner_ = nullptr;
            }
            return *this;
        }
        ~OpTicket() { release(); }
        std::uint64_t number() const { return number_; }

      private:
        void release();
        DbInner* inner_ = nullptr;
        std::uint64_t number_ = 0;
    };
    // Takes the ticket a tree operation holds for its whole
    // duration. Cheap: one atomic increment and a short vector
    // push under a mutex the ticket path never holds across
    // page work.
    OpTicket begin_op_ticket();
    // The number of tickets issued so far: the epoch counter
    // vacuum reads at a splice.
    std::uint64_t op_tickets_issued() const {
        return op_tickets_issued_.load();
    }
    // The smallest ticket number still in flight, or the
    // current op_tickets_issued() when none is (05 section
    // 5.3's formula) — the value release_after is compared
    // against.
    std::uint64_t oldest_active_op_ticket() const;
    // Records `id` as quarantined with the given release
    // point, and publishes the FSM's Quarantined state for it
    // (figures zeroed: the page holds nothing any more).
    void note_page_quarantined(PageId id, std::uint64_t release_after);
    // Moves every quarantined page whose release point has
    // passed to Free; returns how many moved. Called at the
    // start of a vacuum round and by the page allocator before
    // it consults the free set, so a passed page is never
    // stranded behind a quiet database.
    std::size_t release_quarantined_pages();
    // Open-path seeding: a checkpoint snapshot can carry
    // Quarantined entries across a restart, but the release
    // points are in-memory only. After a restart no operation
    // from before the crash can still hold a PageID, so every
    // such page is seeded with release_after = 0 — releasable
    // at the first release pass.
    void seed_quarantine_from_fsm();

    // ---- Deferred chain frees (design-mvcc/06 section 5.3) --
    // Runtime abort cleanup frees no chain on the spot. A
    // conversion chain was referenced, between the conversion
    // and the abort's undo, by a committed version's cell, and
    // a reader may have copied its head PageID out of that
    // cell and still be streaming the chain under no latch —
    // its only pin is its liveness as an active transaction.
    // defer_chain_free therefore records the chain with the
    // transaction-ID bound of the moment (every transaction
    // then in existence has a smaller ID), and
    // release_deferred_chain_frees frees a recorded chain only
    // once the status table holds no active transaction below
    // its bound — every transaction that was active at the
    // abort has ended, so no such reader remains. (The whole
    // cleanup list rides the same deferral, not just the
    // conversion chains that strictly need it: the distinction
    // would cost more bookkeeping than the delay costs pages.)
    // Pumped wherever release_quarantined_pages is pumped —
    // the page allocator and the start of a vacuum round — and
    // additionally at the end of every abort and commit and
    // once at shutdown, after the abort pass has brought the
    // active count to zero and every entry drains. In-memory
    // only: a crash forgets the list, the chains stay marked
    // in use, and the open-time FSM rebuild reclaims them by
    // reachability — a leak, never a corruption.
    void defer_chain_free(PageId head);
    // Frees every deferred chain whose bound has drained;
    // returns how many chains were freed.
    std::size_t release_deferred_chain_frees();

    // ---- Vacuum trigger bookkeeping (design-mvcc/05 section
    // 6) -------------------------------------------------------
    // The delete-count trigger arm counts the deletes
    // transactions have COMMITTED since vacuum last ran. The
    // transaction layer reports them at publication time
    // (tx.cpp's commit path), so aborted or still-running
    // deletes never arm the trigger. The baseline is the
    // counter's value at the end of the last vacuum round;
    // the scheduler's workload predicate compares the two.
    void note_committed_deletes(std::uint64_t count) {
        committed_deletes_.fetch_add(count);
    }
    std::uint64_t committed_delete_count() const {
        return committed_deletes_.load();
    }
    std::uint64_t vacuum_delete_baseline() const {
        return vacuum_delete_baseline_.load();
    }
    void set_vacuum_delete_baseline(std::uint64_t value) {
        vacuum_delete_baseline_.store(value);
    }

    // Root pointer (01 section 4): the in-memory copy is
    // authoritative while the DB is open and is guarded by the root
    // latch (a std::shared_mutex held only to copy or swap the ID —
    // it never guards page bytes). root_page_id() copies the ID out
    // under a shared lock.
    PageId root_page_id() const;
    // Root installation (03 section 5): under the root latch's
    // exclusive lock, if the current root is still `expected`, swap
    // it to `new_root` and rewrite the meta page; returns ok(true)
    // if the swap happened, ok(false) if the root had already
    // changed (the caller then posts its separator by re-descent
    // instead, and the prepared root page becomes unreachable).
    std::expected<bool, ErrorState> swap_root_page_id(PageId expected, PageId new_root);
    std::uint64_t page_count() const;

    // The current meta page content, exposed for the layers that
    // consume its restart fields (recovery reads the checkpoint
    // pointers, 03 section 6.4). A snapshot copy: meta_ is mutated
    // under the allocator mutex by the publish path, so the struct
    // is copied out under the same mutex. next_tx_id is refreshed
    // from the live counter, as in a publish.
    MetaPage meta_snapshot() const;

    // Encodes `record` with the ARIES codec and appends it to the
    // log; returns its LSN. The caller fills every field, including
    // tx_id and prev_lsn (chain bookkeeping belongs to the
    // transaction layer and to recovery, not to this raw append).
    //
    // The append also maintains the in-memory active transaction
    // table (att_snapshot below) for records that carry a
    // transaction ID: the append and the table update happen
    // under the same mutex, so the table is always consistent
    // with the log prefix — every record below a checkpoint's
    // Begin LSN is reflected in a snapshot taken after that
    // Begin was appended, and every record the snapshot is ahead
    // of lies above the Begin, where analysis re-reads it anyway
    // (03 section 4.1, 04 section 4.1). That atomicity is what
    // makes the fuzzy checkpoint's ATT snapshot sound.
    std::expected<Lsn, ErrorState> append_log_record(LogRecord& record);

    // A snapshot of the in-memory active transaction table: one
    // entry per transaction that has appended at least one record
    // and has not yet appended its End record, with the status
    // its latest record implies (Running / Committing / Aborting)
    // and its first and last record LSNs — exactly the ATT an
    // EndCheckpoint record carries (03 section 4.1). Sorted by
    // transaction ID (the table is a std::map), so checkpoint
    // records are deterministic.
    std::vector<AttEntry> att_snapshot() const;

    // Appends an EndCheckpoint record for the checkpoint writer:
    // like append_log_record, but when the record's DPT snapshot
    // is empty its redo_start_lsn is first set to the LSN the
    // record itself lands at (03 section 4.2 — the redo point of
    // an empty-DPT checkpoint is its own EndCheckpoint). Doing
    // this inside the append's critical section is what makes
    // the value exact: appends serialise on the ATT mutex, so
    // the append point cannot move between the read and the
    // append.
    std::expected<Lsn, ErrorState> append_end_checkpoint(LogRecord& record);

    // Publishes the meta page for a completed checkpoint (03
    // sections 4.1 step 5 and 6.3): last completed checkpoint,
    // redo start, the log start the truncation step is about
    // to produce, and the fsm_snapshot_lsn naming the
    // FsmSnapshot chunk set this checkpoint emitted just before
    // its EndCheckpoint (05 section 7; 0 when it emitted none),
    // in one generation, fsynced before returning — the fsync
    // is what licenses the unlinks that follow it.
    std::expected<void, ErrorState> publish_checkpoint_meta(
        Lsn end_lsn, Lsn redo_start, Lsn log_start_candidate,
        Lsn fsm_snapshot_lsn);

    // The configuration this instance was opened with (00
    // section 4.3) and where it came from (the file read, or
    // empty for the compiled-in defaults).
    const internal::Config& config() const { return config_; }
    const std::string& config_source() const { return config_source_; }

    // The transaction memory budget (design-mvcc/07 section
    // 3): the one counter every live transaction's staged bytes
    // are charged against, built from the loaded
    // configuration's memory.transaction_limit_bytes.
    MemoryBudget& memory_budget() { return memory_budget_; }
    const MemoryBudget& memory_budget() const { return memory_budget_; }
    // The current charged total over all live transactions —
    // the test-visible counter of 07 section 2 (the suites
    // assert the soft-limit behaviour against it).
    std::uint64_t transaction_memory_charged_bytes() const {
        return memory_budget_.charged_bytes();
    }
    // The text logger (00 section 5): a no-op unless the
    // configuration named a log file.
    TextLog& text_log() { return text_log_; }

    // The background scheduler (00 section 6): owns the one
    // background thread, started by start_scheduler() at the
    // end of a successful open and stopped at the beginning of
    // shutdown() / close(). Exposed so the vacuum task of 05
    // can replace its placeholder registration and tests can
    // drive tasks through run_task_now.
    Scheduler& scheduler() { return scheduler_; }

    // WAL bytes appended since the last completed checkpoint
    // (any kind): the append position now minus the append
    // position captured when that checkpoint completed. This
    // is the checkpoint task's workload counter of 00 section
    // 6.2 — measured from the completion point, so a
    // checkpoint's own End record (appended before completion)
    // never counts toward re-triggering its successor.
    std::uint64_t wal_appended_since_checkpoint() const {
        const Lsn next = log.next_lsn();
        const Lsn base = checkpoint_wal_base_.load();
        return next >= base ? next - base : 0;
    }

    // The FPI reference point of 03 section 3.1: the end LSN of
    // the last completed checkpoint. A page whose stamp is older
    // earns a PageImage record before its first modification
    // after that checkpoint. Set by take_checkpoint() and, at
    // open, from the meta page (recovery's undo runs against the
    // previous checkpoint's value until the recovery-end
    // checkpoint replaces it).
    Lsn last_checkpoint_end_lsn() const {
        return last_ckpt_end_lsn_.load();
    }
    void note_checkpoint_end(Lsn end_lsn) {
        last_ckpt_end_lsn_.store(end_lsn);
        // The completion also closes the pool's PageImage epoch
        // (03 section 3.2): entries for pages clean at this
        // moment lapse, entries for pages still dirty carry
        // into the new epoch (see BufferPool::prune_epoch_fpi).
        // The open-time adoption call runs on a fresh pool,
        // whose map is empty, so this is a no-op there.
        pool.prune_epoch_fpi();
    }

    // The sharp checkpoint of design-mvcc/03 section 4, for the
    // call sites that run quiesced (creation, recovery end,
    // shutdown): the degenerate case of the checkpoint protocol
    // — flush every dirty page and sync the DB file first, then
    // run the ordinary protocol (wal/checkpoint.cpp), whose
    // snapshots are then truthfully empty (ATT empty by the
    // precondition, DPT empty because nothing is dirty) with
    // redo_start_lsn = the EndCheckpoint's own LSN. With
    // `clean_shutdown` it then publishes the meta page once more
    // with the clean-shutdown flag and the log end, the
    // certificate the fast restart path verifies (03 section
    // 6.3). The precondition — no active transaction, no appends
    // in flight from other threads — is the callers' to
    // establish (shutdown's abort pass + closing state; open's
    // recovery runs before any Db is handed out).
    std::expected<void, ErrorState> take_checkpoint(bool clean_shutdown);

    // The fuzzy runtime checkpoint of 03 section 4: callable
    // while transactions run (the protocol is in
    // wal/checkpoint.cpp). Serialised against every other
    // checkpoint of this instance. The no-argument form is a
    // manual run (the trigger name its log lines carry); the
    // scheduler's checkpoint task passes the arm that fired
    // ("interval" / "wal_threshold").
    std::expected<CheckpointOutcome, ErrorState> run_checkpoint();
    std::expected<CheckpointOutcome, ErrorState> run_checkpoint(
        std::string_view trigger);

    // Publishes the current meta content once more (to the other
    // copy, next generation). Used by the open path after a
    // ladder reconstruction, which must rewrite BOTH meta copies
    // (03 section 6.5): take_checkpoint's publish wrote one, this
    // writes the other with the same content.
    std::expected<void, ErrorState> republish_meta();

    DiskManager disk;
    LogManager log;
    BufferPool pool;
    LockManager locks;

    // The database file path (the log segments and spill files
    // derive their names from it); the transaction layer's abort
    // path opens a LogReader over it to walk record chains.
    const std::string& path() const { return path_; }

  private:
    // The internal close protocol of 07 section 1 (D3, as
    // amended by D17): force-roll-back every still-active
    // transaction, write back all dirty pages, sync the DB
    // file, flush and sync the WAL, close the files.
    // Idempotent. Not part of the public API: it is the
    // destructor's best-effort fallback and the open paths'
    // cleanup; programs terminate a Db with shutdown().
    std::expected<void, ErrorState> close();

    // Publishes meta_ as the next generation: writes it to the
    // meta copy that does NOT hold the current newest content,
    // with generation + 1, and fsyncs the DB file before
    // returning, so no caller relies on a meta state that is not
    // durable (03 section 6.1). On failure the in-memory
    // generation and current-copy marker are rolled back, so a
    // later publish retries the same target.
    // Precondition: allocator_mutex_ held (or the object is still
    // being constructed).
    std::expected<void, ErrorState> write_meta_locked();
    // append_log_record with att_mutex_ already held: encodes,
    // appends, and applies the ATT transition the record implies.
    std::expected<Lsn, ErrorState> append_log_record_locked(
        LogRecord& record);
    // The ATT transition of one appended record (03 section 4.1,
    // 04 section 3.1): Update/PageImage/PageRewrite create the
    // entry if absent and advance last_lsn; CLR marks Aborting;
    // Commit marks Committing; Abort marks Aborting; End removes
    // the entry. Precondition: att_mutex_ held.
    void note_att_locked(const LogRecord& record, Lsn lsn);
    // Returns one operation ticket (see begin_op_ticket).
    void end_op_ticket(std::uint64_t number);
    // Snapshots the registry and aborts every still-active
    // transaction in it (the abort procedure of tx.cpp).
    void force_rollback_all();
    // Registers the three built-in scheduler tasks of 00
    // section 6.1 (checkpoint, the vacuum placeholder, the
    // deadlock sweep) over this instance's components, wires
    // the WAL-poison check, and starts the scheduler thread.
    // Called at the very end of create() / open_existing(),
    // after recovery has completed and the open line is
    // logged — the scheduler's tasks assume a fully open
    // database. The vacuum registration is a placeholder (its
    // run body reports nothing-to-do): the vacuum task of 05
    // replaces it by name through scheduler().register_task.
    void start_scheduler();
    // The text log's open line (00 section 5.3): the database
    // path, the effective configuration source, and the format
    // version. Emitted once per successful create / open, after
    // recovery has run.
    void log_open_line();

    std::string path_;
    // The configuration the instance was opened with and its
    // source (00 section 4.3); the text logger built from it.
    // config_ and config_source_ are immutable after
    // construction; text_log_ serialises its own writes.
    internal::Config config_;
    std::string config_source_;
    TextLog text_log_;
    // The transaction memory budget (07 section 3.1), owned
    // here as the design prescribes; TxState's charge handles
    // point at it, and DbInner outlives every transaction.
    MemoryBudget memory_budget_;
    // The background scheduler (00 section 6), constructed
    // over the text logger above (declared earlier, so it is
    // initialised before this member and destroyed after it).
    // Its thread is started by start_scheduler() at the end of
    // open and joined by shutdown() / close() before any
    // component it drives is torn down.
    Scheduler scheduler_;
    // The workload-trigger bookkeeping of 00 section 6.2: the
    // append position captured when the last checkpoint of any
    // kind completed (the constructor seeds it with the log's
    // start position), and the highest append end the append
    // path has already notified the scheduler about. The
    // second is guarded by att_mutex_ (the append path holds
    // it); the first is atomic because checkpoint completion
    // and the append path update/read it from different
    // threads.
    std::atomic<Lsn> checkpoint_wal_base_{0};
    Lsn wal_notified_lsn_ = 0;  // under att_mutex_
    // The in-memory active transaction table (see
    // append_log_record): att_mutex_ serialises every log append
    // together with its table update, and the checkpoint's ATT
    // snapshot is a copy taken under the same mutex.
    mutable std::mutex att_mutex_;
    std::map<TxId, AttEntry> att_;  // under att_mutex_
    // Serialises checkpoints of this instance against each
    // other (create / recovery-end / shutdown / runtime /
    // scheduler): the protocol's steps assume one run at a
    // time.
    std::mutex checkpoint_mutex_;
    MetaPage meta_;
    // The physical copy (page 0 or 1) holding meta_'s content as
    // the newest valid generation; write_meta_locked publishes to
    // the other copy. Under allocator_mutex_, like meta_ itself.
    MetaCopy meta_copy_ = MetaCopy::kA;
    PageId root_id_;
    mutable std::shared_mutex root_latch_;
    mutable std::mutex allocator_mutex_;
    std::mutex close_mutex_;
    std::atomic<bool> closed_{false};
    std::atomic<bool> closing_{false};
    bool close_attempted_ = false;     // under close_mutex_
    bool shutdown_done_ = false;       // under close_mutex_
    std::atomic<Lsn> last_ckpt_end_lsn_{0};
    std::atomic<std::uint64_t> next_tx_id_{1};
    mutable std::mutex registry_mutex_;
    std::unordered_set<TxState*> registry_;  // under registry_mutex_
    // The free space map (design-mvcc/05 section 2): one entry
    // per page, synchronised by its own mutex. Sized to the
    // meta page's page count at construction, grown by
    // allocation, replaced wholesale by a loaded snapshot and
    // by the open-time correction (rebuild_fsm).
    FreeSpaceMap fsm_;
    // The MVCC status table and commit sequence (01 section
    // 4.3), both under status_mutex_. Finished outcomes stay in
    // the table until Phase 3's vacuum drops the ones below its
    // horizon (01 section 4.3, rule 3); the table is empty and
    // the sequence 0 at open, which is what makes every version
    // recovery leaves behind read as committed at 0 (01
    // section 8).
    mutable std::mutex status_mutex_;
    struct StatusEntry {
        TxStatus::Kind kind = TxStatus::Kind::kActive;
        std::uint64_t commit_sequence = 0;
    };
    std::map<TxId, StatusEntry> status_table_;  // under status_mutex_
    std::uint64_t commit_seq_ = 0;              // under status_mutex_
    // Aborted outcomes whose drop is deferred until the
    // operation epoch passes a recorded point (see
    // defer_aborted_outcome_drop): TxId -> the largest
    // release_after among the quarantined batches that named
    // the transaction. Under status_mutex_, like the table it
    // gates. In-memory only, like the quarantine's release
    // points: after a restart no pre-restart reader exists
    // and recovery has undone every loser, so no deferral can
    // outlive its session.
    std::unordered_map<TxId, std::uint64_t>
        deferred_aborted_drops_;  // under status_mutex_
    // Operation-epoch state (05 sections 5.3/5.4): the ticket
    // counter is atomic because begin_op_ticket reads it on
    // every tree operation; the in-flight set and the
    // quarantine map are small (bounded by the thread count
    // and the unlinked-but-unreleased page count) and take
    // only short critical sections — no page work happens
    // under either mutex.
    std::atomic<std::uint64_t> op_tickets_issued_{0};
    mutable std::mutex op_ticket_mutex_;
    std::vector<std::uint64_t> active_op_tickets_;  // op_ticket_mutex_
    std::mutex quarantine_mutex_;
    // Quarantined tree PageID -> its release_after epoch.
    std::unordered_map<PageId, std::uint64_t> quarantine_;
    // Deferred chain frees (06 section 5.3): chain heads an
    // abort released, each with the transaction-ID bound of
    // its deferral — a chain is freed once no active
    // transaction below the bound remains. In-memory only,
    // like the quarantine's release points.
    std::mutex deferred_chain_mutex_;
    struct DeferredChainFree {
        PageId head = 0;
        TxId bound = 0;  // every then-existing tx has id < bound
    };
    std::vector<DeferredChainFree> deferred_chain_frees_;  // deferred_chain_mutex_
    // The delete counter and vacuum's baseline over it (05
    // section 6): plain atomics, bumped at commit publication
    // and read by the scheduler's workload predicate.
    std::atomic<std::uint64_t> committed_deletes_{0};
    std::atomic<std::uint64_t> vacuum_delete_baseline_{0};
};

}  // namespace jomodb
