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
// is stored here and consumed by the checkpoint trigger and the
// text logger.

#include <atomic>
#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <shared_mutex>
#include <string>
#include <unordered_set>

#include "common/config.hpp"
#include "common/text_log.hpp"
#include "tx/memory_budget.hpp"
#include "storage/buffer_pool.hpp"
#include "storage/disk_manager.hpp"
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

    // Page allocator (02 section 6): hands out meta.page_count as
    // the new PageId, increments it and rewrites the meta page (a
    // direct positioned write, not through the buffer pool). The
    // caller formats the page itself via BufferPool::new_page.
    std::expected<PageId, ErrorState> allocate_page();
    // The batch form: hands out `count` consecutive PageIds with
    // a single meta page rewrite, returning the first. Overflow
    // chain creation (design-mvcc/06 section 3.3) allocates a
    // whole chain this way — the chain's pages must all be named
    // before any is filled, because each page carries its
    // successor's PageId.
    std::expected<PageId, ErrorState> allocate_pages(std::size_t count);

    // ---- Page-kind bookkeeping (design-mvcc/05 section 2,
    // design-mvcc/06 section 5.4) --------------------------------
    // The session-scoped precursor of Phase 3's persistent FSM:
    // for every page the session has seen allocated or freed,
    // its kind (tree leaf / tree internal / overflow) and state,
    // in 05 section 2's vocabulary. Overflow chain creation
    // registers its pages InUse; chain freeing (abort cleanup,
    // the detached-chain transition, recovery's loser cleanup)
    // marks them Free. Tree pages are registered by the logging
    // sinks at publication. The table is bookkeeping only in
    // this phase — allocation does not consult it (PageIds are
    // still handed out append-only, as tree pages have always
    // been) — and Phase 3's FSM, which rebuilds the same
    // information from the page images at open (05 section 7),
    // supersedes it. Entries for pages a session never touched
    // are simply absent.
    enum class PageKind : std::uint8_t {
        kTreeLeaf,
        kTreeInternal,
        kOverflow,
    };
    enum class PageState : std::uint8_t {
        kInTree,  // a linked tree page
        kInUse,   // an overflow page in a retained chain
        kFree,    // detached and reusable (Phase 3 consumes this)
    };
    struct PageKindEntry {
        PageKind kind = PageKind::kOverflow;
        PageState state = PageState::kInUse;
    };
    void note_page_kind(PageId id, PageKind kind, PageState state);
    // Marks a page Free, preserving its recorded kind (an
    // unrecorded page is taken to be an overflow page — chain
    // freeing is the only caller, and freeing is idempotent:
    // marking a Free page Free again is a no-op, design-mvcc/06
    // section 5.3).
    void mark_page_free(PageId id);
    std::optional<PageKindEntry> page_kind(PageId id) const;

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
    // becomes visible to vacuum.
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
    // redo start, and the log start the truncation step is about
    // to produce, in one generation, fsynced before returning —
    // the fsync is what licenses the unlinks that follow it.
    std::expected<void, ErrorState> publish_checkpoint_meta(
        Lsn end_lsn, Lsn redo_start, Lsn log_start_candidate);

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
    // checkpoint of this instance.
    std::expected<CheckpointOutcome, ErrorState> run_checkpoint();

    // The configuration-driven checkpoint trigger (00 sections
    // 4.4 and 6): called at the end of a successful commit /
    // rollback, it runs a fuzzy checkpoint when the configured
    // interval has elapsed since the last completed checkpoint
    // or the configured WAL threshold has been appended past it.
    // A checkpoint already in flight, a closing database, and a
    // failed opportunistic checkpoint are all silent no-ops (the
    // failure is text-logged): the trigger must never fail or
    // block the operation that noticed it was due. The scheduler
    // of 00 section 6 will own this policy later; until then this
    // hook is what consumes the two checkpoint.* settings.
    void maybe_checkpoint();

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
    // Snapshots the registry and aborts every still-active
    // transaction in it (the abort procedure of tx.cpp).
    void force_rollback_all();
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
    // The in-memory active transaction table (see
    // append_log_record): att_mutex_ serialises every log append
    // together with its table update, and the checkpoint's ATT
    // snapshot is a copy taken under the same mutex.
    mutable std::mutex att_mutex_;
    std::map<TxId, AttEntry> att_;  // under att_mutex_
    // Serialises checkpoints of this instance against each
    // other (create / recovery-end / shutdown / runtime /
    // opportunistic): the protocol's steps assume one run at a
    // time.
    std::mutex checkpoint_mutex_;
    // When the last checkpoint completed (any kind), as
    // steady-clock milliseconds: the interval half of
    // maybe_checkpoint's trigger. Seeded at construction, so the
    // first interval is measured from the open.
    std::atomic<std::int64_t> last_checkpoint_ms_{0};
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
    // The page-kind bookkeeping table (see the public section
    // above): session-scoped, under its own mutex.
    mutable std::mutex page_kinds_mutex_;
    std::map<PageId, PageKindEntry> page_kinds_;  // under page_kinds_mutex_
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
};

}  // namespace jomodb
