// Transaction layer (06-transactions-and-locking.md,
// design-mvcc/01 section 7, design-mvcc/03): Db::begin, the Tx
// operations, and the abort procedure.
//
// Operation protocol for a write, in order:
//   0. Stage the entry (design-mvcc/07 section 5.2): the key
//      and payload are copied into the staged write set — or
//      streamed to the transaction's spill file when the
//      budget/staging rules say so — before any lock is taken.
//      A spill-staged entry is not applied in this call at all:
//      it applies at commit, in operation order (07 sections
//      5.3 and 7.3), and own reads resolve it through the
//      staged overlay (07 section 7.2).
//   1. Acquire the key lock (exclusive; the request waits per
//      design-mvcc/02). On a deadlock-victim, timeout, or
//      interruption outcome the transaction aborts before
//      anything is logged.
//   2. Read the chain head through the tree (under the lock):
//      the writer's view of design-mvcc/01 section 5.3.
//   3. Push the write-set entry: its kind is the version-level
//      inverse of the operation (insert-version / overwrite-own
//      / delete-mark), with the before-image where the inverse
//      needs one and the current chain head as the entry's undo
//      target.
//   4. Apply the change through the tree with a CaptureSink: the
//      tree snapshots every page before modifying it and the sink
//      diffs snapshot vs current image into ONE physiological
//      Update record per page (design-mvcc/03 section 2.3),
//      preceded by a PageImage record when the FPI trigger fires
//      (03 section 3.1), and stamps the page with the record's
//      LSN. Splits the operation triggers are logged as their own
//      page Updates under this transaction (03 section 2.6's
//      redo-only system treatment applies to splits during
//      rollback/recovery instead — see abort_transaction).
// Any error the tree returns in step 4 aborts the transaction
// (the M3 rule, noted in 06 section 3): the write set already
// holds this operation's entry, so rollback undoes the partial
// application, and no silent partial success survives.
//
// Reads (Get, ScanRange) take no key locks (01 section 6): they
// resolve each key's version chain against the transaction's
// snapshot — the commit sequence at Begin — through the version
// store (01 sections 5.1 and 5.2).
//
// Commit appends the Commit record and flushes the log through
// its end (the durability point), publishes the outcome in the
// status table — allocating the commit sequence; the single
// instant the transaction's versions become visible (01 section
// 5.1) — then appends the End record off the critical path (03
// section 2.4). Rollback appends the Abort record, undoes the
// write set newest-entry-first — each entry's version-level
// inverse applied through the tree, logged as CLRs whose
// undoNextLSN closes the entry's chain at its first forward
// record, with dummy CLRs closing any split the forward
// operation or the undo itself performed (03 section 2.6) — then
// appends the End record, publishes the aborted outcome (only
// after the undo has run, 01 section 4.3 rule 2), and releases
// the locks.
#include "jomodb/jomodb.hpp"

#include <algorithm>
#include <chrono>
#include <cstring>
#include <map>
#include <thread>
#include <utility>

#include "core/db_inner.hpp"
#include "wal/log_record.hpp"
#include "storage/page.hpp"
#include "tree/overflow_chain.hpp"
#include "tree/page_change_sink.hpp"
#include "tree/page_diff.hpp"
#include "tree/tree.hpp"
#include "tx/version_store.hpp"
#include "core/tx_state.hpp"

namespace jomodb {
namespace {

template <typename T, typename U>
std::expected<T, ErrorState> fail_like(const std::expected<U, ErrorState>& r) {
    return std::unexpected(r.error());
}

// Acquires the key lock (design-mvcc/02: requests WAIT — the
// no-wait rule is retired). On kGranted, records the key in the
// transaction's lock list (first acquisition only) and returns.
// Any other outcome means the lock is not held and the caller
// runs the abort procedure: a deadlock victim or a lock-wait
// timeout surfaces as Error::TxAborted, an interruption (the Db
// is shutting down) as Error::DbClosed — lock_failure_error
// below makes that mapping at each call site (02 sections 5.2
// and 5.3; the public error taxonomy is unchanged).
LockResult acquire_lock(TxState& state, std::string_view key,
                        LockMode mode) {
    const LockResult result = state.db->locks.acquire(state.id, key, mode);
    if (result != LockResult::kGranted) return result;
    const std::string owned(key);
    if (std::find(state.lock_keys.begin(), state.lock_keys.end(),
                  owned) == state.lock_keys.end()) {
        state.lock_keys.push_back(owned);
    }
    return result;
}

// The public error a failed lock acquisition reports, once the
// caller has run the abort procedure (02 sections 5.2/5.3).
Error lock_failure_error(LockResult result) {
    return result == LockResult::kInterrupted ? Error::DbClosed
                                              : Error::TxAborted;
}

void release_locks(TxState& state) {
    state.db->locks.release_all(state.id, state.lock_keys);
    state.lock_keys.clear();
}

// Appends one record for this transaction, chaining prev_lsn, and
// advances the chain head. Returns the record's LSN.
std::expected<Lsn, ErrorState> append_record(TxState& state, LogRecord& record) {
    record.tx_id = state.id;
    record.prev_lsn = state.last_lsn;
    auto appended = state.db->append_log_record(record);
    if (appended) {
        state.last_lsn = appended.value();
    }
    return appended;
}

// The checks every Tx method starts with (07 sections 1–2): a
// closed Db answers DbClosed (close force-rolled-back every live
// transaction, so this is also what a Tx of a closed Db sees),
// and so does a closing one — shutdown() sets the closing state
// before its abort pass, so an operation that arrives while its
// transaction is being aborted fails here instead of starting
// work the abort is about to undo; a finished transaction
// answers TxNotActive; and once the log manager's sticky I/O
// error has latched, the Db is poisoned and every operation
// answers it — a transaction whose commit flush failed was
// aborted without runtime rollback (its outcome is decided by
// the WAL at the next recovery, 07 section 2), so its applied
// values must never be observed in-process, and no new work may
// build on a state recovery would not reproduce.
std::expected<void, ErrorState> check_usable(const TxState& state) {
    if (state.db->is_closed() || state.db->is_closing()) {
        return std::unexpected(ErrorState{Error::DbClosed});
    }
    if (state.phase != TxState::Phase::kActive) {
        return std::unexpected(ErrorState{Error::TxNotActive});
    }
    if (const auto sticky = state.db->log.sticky_error()) {
        return std::unexpected(*sticky);
    }
    return {};
}

// ------------------------------------------------------------------
// Staging and memory accounting (design-mvcc/07)
// ------------------------------------------------------------------

// The fixed bookkeeping charges of 07 section 2: a
// per-transaction amount, and a per-staged-entry amount for the
// entry's descriptor and container bookkeeping. The accounting
// is approximate by design (07 section 3.3): container capacity
// overallocation is not counted.
constexpr std::uint64_t kTxBookkeepingChargeBytes = 512;
constexpr std::uint64_t kStagedEntryChargeBytes = 128;

// FNV-1a over the key bytes: the overlay index's bucket hash.
// The index stores hashes and entry indices only — never a
// second copy of the key bytes (07 invariant 2); collisions are
// resolved by comparing against the staged copy or spill
// record.
std::uint64_t hash_key(std::string_view key) {
    std::uint64_t hash = 14695981039346656037ull;
    for (const char c : key) {
        hash ^= static_cast<unsigned char>(c);
        hash *= 1099511628211ull;
    }
    return hash;
}

std::span<const std::byte> key_bytes_of(std::string_view key) {
    return {reinterpret_cast<const std::byte*>(key.data()), key.size()};
}

// Creates the transaction's spill file on first use (07
// section 6.1: lazily, at its first spill).
std::expected<void, ErrorState> ensure_spill_file(TxState& state) {
    if (state.spill_file) return {};
    auto created = SpillFile::create(state.db->path(), state.id);
    if (!created) return fail_like<void>(created);
    state.spill_file = std::move(created).value();
    return {};
}

// Whether a staged entry's key equals `key`: compared against
// the staged copy when resident, streamed against the spill
// record when spilled (the key is never materialised for a
// comparison).
std::expected<bool, ErrorState> staged_key_equals(
    const TxState& state, const TxState::StagedWrite& entry,
    std::string_view key) {
    if (entry.key_ref) {
        return state.spill_file->key_equals(*entry.key_ref, key);
    }
    return entry.key == key;
}

// The index of the latest staged entry for `key`, or nullopt:
// the overlay index maps the key to its LATEST entry (07
// section 7.2); earlier entries are never consulted by reads.
std::expected<std::optional<std::size_t>, ErrorState> find_latest_staged(
    const TxState& state, std::string_view key) {
    const auto it = state.staged_index.find(hash_key(key));
    if (it == state.staged_index.end()) return std::nullopt;
    for (std::size_t j = it->second.size(); j-- > 0;) {
        const std::size_t index = it->second[j];
        auto equal = staged_key_equals(state, state.staged_writes[index], key);
        if (!equal) return std::unexpected(equal.error());
        if (equal.value()) return index;
    }
    return std::nullopt;
}

// Whether two staged entries name the same key (any storage
// combination), streamed when either side is spilled.
std::expected<bool, ErrorState> staged_entries_equal(
    const TxState& state, const TxState::StagedWrite& a,
    const TxState::StagedWrite& b) {
    if (a.key_ref && b.key_ref) {
        return state.spill_file->keys_equal(*a.key_ref, *b.key_ref);
    }
    if (a.key_ref) return state.spill_file->key_equals(*a.key_ref, b.key);
    if (b.key_ref) return state.spill_file->key_equals(*b.key_ref, a.key);
    return a.key == b.key;
}

// A staged entry's key as an owned string: a copy of the staged
// copy, or the spill record read back whole. Used where an
// operation needs the key bytes in hand (commit-time
// application, scan merging) — the transient copy is the
// caller's, charged there as an operation copy (07 section 2).
std::expected<std::string, ErrorState> staged_key_materialise(
    const TxState& state, const TxState::StagedWrite& entry) {
    if (!entry.key_ref) return entry.key;
    auto bytes = state.spill_file->read_key(*entry.key_ref);
    if (!bytes) return std::unexpected(bytes.error());
    const auto& v = bytes.value();
    return std::string(reinterpret_cast<const char*>(v.data()), v.size());
}

// Releases every charge the transaction holds (07 section 3.2):
// clearing the staged write set discharges the entries' RAII
// charges, and the per-transaction bookkeeping charge is reset
// explicitly. Called at every terminal transition; the spill
// file OBJECT is left alone here (its unlink is
// close_spill_file's, and a failed commit deliberately leaves
// both the file and the handle for the open-time cleanup).
void clear_staged_charges(TxState& state) {
    state.staged_writes.clear();
    state.staged_index.clear();
    state.bookkeeping_charge.reset();
}

// Unlinks the transaction's spill file, if it has one (07
// sections 6.1 and 8: the terminal-transition step). A failure
// is ignored: the file is volatile staging, and a leftover is
// the open-time cleanup's job, never a correctness problem.
void close_spill_file(TxState& state) {
    if (!state.spill_file) return;
    auto unlinked = state.spill_file->unlink_and_close();
    (void)unlinked;
    state.spill_file.reset();
}

// Removes a just-staged entry (the Delete-that-found-nothing
// path: the operation is not staged after all, and its charges
// are released with it). The entry must be the most recently
// staged one. If it was the spill file's only referencing
// entry, the file goes too.
void discard_staged(TxState& state, std::size_t index) {
    TxState::StagedWrite& entry = state.staged_writes[index];
    const std::uint64_t hash = entry.key_hash;
    auto it = state.staged_index.find(hash);
    if (it != state.staged_index.end()) {
        auto& bucket = it->second;
        bucket.erase(std::remove(bucket.begin(), bucket.end(), index),
                     bucket.end());
        if (bucket.empty()) state.staged_index.erase(it);
    }
    state.staged_writes.erase(state.staged_writes.begin() +
                              static_cast<std::ptrdiff_t>(index));
    if (state.spill_file) {
        const bool referenced =
            std::any_of(state.staged_writes.begin(), state.staged_writes.end(),
                        [](const TxState::StagedWrite& e) {
                            return e.key_ref.has_value() ||
                                   e.value_ref.has_value();
                        });
        if (!referenced) close_spill_file(state);
    }
}

// Stages one Put (07 section 5.2): the payload is the
// transaction's private data, so staging happens BEFORE the
// key lock is taken — spill I/O stays out of the lock's hold
// time, and a transaction that goes on to wait (or to die as a
// deadlock victim) already has its staged state in final form.
// The staging decision (07 sections 5.1/5.2, OD-3 — made once,
// never revisited):
//   - a key at or above the granularity is spill-staged;
//   - a value at or above it is try_charge'd: memory-staged
//     when the budget admits it, spill-staged when it does not;
//   - below the granularity, everything is memory-staged.
// The entry is deferred when it is spill-staged itself, or
// when the key already has an unapplied entry (the contagion
// rule of 07 section 4). Returns the staged entry's index. A
// spill I/O error fails the staging; the caller aborts the
// transaction (07 section 9.2).
std::expected<std::size_t, ErrorState> stage_put(
    TxState& state, std::string_view key, std::span<const std::byte> val) {
    MemoryBudget& budget = state.db->memory_budget();
    auto latest = find_latest_staged(state, key);
    if (!latest) return std::unexpected(latest.error());
    const bool contagion =
        latest.value().has_value() &&
        !state.staged_writes[latest.value().value()].applied;

    TxState::StagedWrite entry;
    entry.kind = TxState::StagedWrite::Kind::kPut;
    entry.key_hash = hash_key(key);
    entry.descriptor_charge = budget.charge(kStagedEntryChargeBytes);

    const bool key_spilled = key.size() >= kSpillGranularityBytes;
    std::optional<MemoryCharge> value_try;
    bool value_spilled = false;
    if (val.size() >= kSpillGranularityBytes) {
        if (auto admitted = budget.try_charge(val.size())) {
            value_try = std::move(*admitted);
        } else {
            value_spilled = true;
        }
    }
    if (key_spilled && value_spilled) {
        // One record serves both references (07 section 6.3's
        // Put-payload record carries key and value together).
        if (auto ensured = ensure_spill_file(state); !ensured) {
            return std::unexpected(ensured.error());
        }
        auto ref = state.spill_file->append_put(key_bytes_of(key), val);
        if (!ref) return std::unexpected(ref.error());
        entry.key_ref = ref.value();
        entry.value_ref = ref.value();
    } else if (key_spilled) {
        if (auto ensured = ensure_spill_file(state); !ensured) {
            return std::unexpected(ensured.error());
        }
        auto ref = state.spill_file->append_key_only(key_bytes_of(key));
        if (!ref) return std::unexpected(ref.error());
        entry.key_ref = ref.value();
    } else if (value_spilled) {
        if (auto ensured = ensure_spill_file(state); !ensured) {
            return std::unexpected(ensured.error());
        }
        auto ref = state.spill_file->append_put(key_bytes_of(key), val);
        if (!ref) return std::unexpected(ref.error());
        entry.value_ref = ref.value();
    }
    if (!entry.key_ref) {
        entry.key = std::string(key);
        entry.key_charge = budget.charge(key.size());
    }
    if (value_spilled) {
        // Spilled whole: no payload charge (07 section 2 — a
        // payload held in the spill file is not charged).
    } else if (value_try) {
        entry.value_charge = std::move(*value_try);
        entry.value.assign(val.begin(), val.end());
    } else {
        entry.value_charge = budget.charge(val.size());
        entry.value.assign(val.begin(), val.end());
    }
    entry.deferred =
        entry.key_ref.has_value() || entry.value_ref.has_value() || contagion;
    const std::size_t index = state.staged_writes.size();
    state.staged_writes.push_back(std::move(entry));
    state.staged_index[hash_key(key)].push_back(index);
    return index;
}

// Stages one Delete (07 section 5.2): only its key is staged —
// at or above the granularity it is spill-staged, below it
// memory-staged — plus a tombstone entry. Deferral follows the
// same rules as stage_put.
std::expected<std::size_t, ErrorState> stage_delete(TxState& state,
                                                    std::string_view key) {
    MemoryBudget& budget = state.db->memory_budget();
    auto latest = find_latest_staged(state, key);
    if (!latest) return std::unexpected(latest.error());
    const bool contagion =
        latest.value().has_value() &&
        !state.staged_writes[latest.value().value()].applied;

    TxState::StagedWrite entry;
    entry.kind = TxState::StagedWrite::Kind::kDelete;
    entry.key_hash = hash_key(key);
    entry.descriptor_charge = budget.charge(kStagedEntryChargeBytes);
    if (key.size() >= kSpillGranularityBytes) {
        if (auto ensured = ensure_spill_file(state); !ensured) {
            return std::unexpected(ensured.error());
        }
        auto ref = state.spill_file->append_key_only(key_bytes_of(key));
        if (!ref) return std::unexpected(ref.error());
        entry.key_ref = ref.value();
    } else {
        entry.key = std::string(key);
        entry.key_charge = budget.charge(key.size());
    }
    entry.deferred = entry.key_ref.has_value() || contagion;
    const std::size_t index = state.staged_writes.size();
    state.staged_writes.push_back(std::move(entry));
    state.staged_index[hash_key(key)].push_back(index);
    return index;
}

// ------------------------------------------------------------------
// Physiological capture (design-mvcc/03 section 2.3)
// ------------------------------------------------------------------


// The PageChangeSink the transaction layer hands to the tree:
// turns each page modification into its WAL record(s) and stamps
// the page. Two modes:
//
//   kUpdate (a forward operation): every modification is an
//     Update record of the transaction, chained; created pages
//     are published as PageImage records of the transaction.
//     FPI: a page whose before-image stamp predates the last
//     completed checkpoint earns a chained PageImage (pre-image)
//     before its first Update (03 section 3.1).
//
//   kClr (one write-set entry's undo inside abort_transaction):
//     the data page's modification is a CLR carrying the entry's
//     undo target; structural modifications (a split the undo
//     itself triggered) are logged as transaction-0 records —
//     redo-only system changes, exactly as 03 section 2.6
//     prescribes for splits during rollback — and created pages
//     are published as transaction-0 PageImages. An FPI the undo
//     needs is a chained record of the transaction (it is part
//     of the undo's own history, and the chain walk skips it).
class CaptureSink final : public PageChangeSink {
  public:
    enum class Mode { kUpdate, kClr };

    CaptureSink(TxState& state, TxState::WriteEntry& entry, Mode mode,
                Lsn undo_target)
        : state_(state), entry_(entry), mode_(mode),
          undo_target_(undo_target) {}

    // True once a data CLR has been appended (kClr mode): the
    // caller then owes no fallback CLR for the entry.
    bool wrote_clr() const { return wrote_clr_; }
    // True when the undo itself split a page (kClr mode): the
    // caller owes a dummy CLR closing that nested top action.
    bool split_happened() const { return split_happened_; }

    std::expected<void, ErrorState> data_page_changed(
        PageGuard& guard, const PageImage& before) override {
        return log_change(guard, before, /*structural=*/false);
    }

    std::expected<void, ErrorState> structural_page_changed(
        PageGuard& guard, const PageImage& before) override {
        if (mode_ == Mode::kClr) {
            split_happened_ = true;
        } else {
            // The tree sink knows a split happened; record the
            // fact in the write-set entry at write time (the
            // abort procedure closes the nested top action with
            // a dummy CLR and trusts this flag — it does not
            // re-derive the fact from the log).
            entry_.split = true;
        }
        return log_change(guard, before, /*structural=*/true);
    }

    std::expected<void, ErrorState> page_created(PageGuard& guard) override {
        const auto bytes = guard.bytes();
        // An overflow chain page is not split machinery: its
        // creation is an ordinary part of the operation that
        // wrote the chain (design-mvcc/06 section 5.1), not a
        // nested top action, so it does not set the split flags
        // the dummy-CLR bookkeeping reads.
        const bool is_overflow =
            !bytes.empty() &&
            bytes[0] == static_cast<std::byte>(PageType::kOverflow);
        if (!is_overflow) {
            if (mode_ == Mode::kClr) {
                split_happened_ = true;
            } else {
                // A page created by a forward operation is split
                // machinery's product (a split sibling, a chain
                // split's new pages, a grown root): same recording
                // as structural_page_changed.
                entry_.split = true;
            }
        }
        // A created page is published whole, as it stands (03
        // section 3.1, trigger 2): the PageImage IS its first
        // record, so it needs no FPI and does not stamp (the
        // image's own page_lsn field travels with it — the tree
        // leaves it 0 for a fresh page).
        LogRecord record;
        record.type = LogRecordType::kPageImage;
        record.page_id = guard.page_id();
        std::copy(bytes.begin(), bytes.end(), record.page_image.begin());
        if (mode_ == Mode::kClr) {
            record.tx_id = 0;
            record.prev_lsn = 0;
            auto published = state_.db->append_log_record(record);
            if (!published) return fail_like<void>(published);
            state_.db->pool.note_page_record(guard.page_id(),
                                             published.value());
            guard.mark_dirty();
            note_page_kind(guard);
            return {};
        }
        auto appended = append_record(state_, record);
        if (!appended) return fail_like<void>(appended);
        entry_.last_lsn = state_.last_lsn;
        // The publication is the page's first record: it is what
        // puts the page in the dirty page table (03 section 4.1).
        state_.db->pool.note_page_record(guard.page_id(),
                                         appended.value());
        guard.mark_dirty();
        note_page_kind(guard);
        return {};
    }

    // A batch copy's link switch (design-mvcc/01 section 3.4):
    // the guard's page already carries its final image, and the
    // whole image is the record — a PageRewrite post-image (03
    // section 2.6), so no FPI precedes it (06 section 5.1: a
    // PageRewrite needs none). In kClr mode the rewrite is a
    // transaction-0 system record and the copy is a nested top
    // action, so the caller owes the dummy CLR that closes it
    // (split_happened_), exactly as for a split the undo itself
    // triggered. Forward mode never performs a batch copy —
    // its rewrite targets are the head, always in-leaf — but
    // the sink stays total: a chained rewrite, with the entry
    // marked as for a split.
    std::expected<void, ErrorState> page_rewrite(PageGuard& guard) override {
        LogRecord record;
        record.type = LogRecordType::kPageRewrite;
        record.page_id = guard.page_id();
        const auto bytes = guard.bytes();
        std::copy(bytes.begin(), bytes.end(), record.page_image.begin());
        if (mode_ == Mode::kClr) {
            record.tx_id = 0;
            record.prev_lsn = 0;
            split_happened_ = true;
            auto appended = state_.db->append_log_record(record);
            if (!appended) return fail_like<void>(appended);
            state_.db->pool.note_page_record(guard.page_id(),
                                             appended.value());
            stamp_rewritten_page(guard, appended.value());
            guard.mark_dirty();
            note_page_kind(guard);
            return {};
        }
        auto appended = append_record(state_, record);
        if (!appended) return fail_like<void>(appended);
        entry_.last_lsn = state_.last_lsn;
        entry_.split = true;
        state_.db->pool.note_page_record(guard.page_id(),
                                         appended.value());
        stamp_rewritten_page(guard, appended.value());
        guard.mark_dirty();
        note_page_kind(guard);
        return {};
    }

  private:
    // Stamps a page published by page_rewrite with its record's
    // LSN, through the codec that owns the page's format (the
    // two formats keep the field at the same offset, but each
    // page is stamped by its own layer).
    void stamp_rewritten_page(PageGuard& guard, Lsn lsn) {
        const auto bytes = guard.bytes();
        if (!bytes.empty() &&
            bytes[0] == static_cast<std::byte>(PageType::kOverflow)) {
            OverflowPage(guard.bytes()).set_page_lsn(lsn);
        } else {
            TreePage(guard.bytes()).set_page_lsn(lsn);
        }
    }

    // FSM registration (design-mvcc/05 sections 2–3): every
    // page this sink publishes is registered in DbInner's free
    // space map, as one combined step with dirtying the page —
    // the design's update table (05 section 3) makes the
    // modification and the entry update atomic with respect to
    // readers of either. A tree page's entry is recomputed from
    // the published image, figures and all, by
    // DbInner::note_tree_page; an overflow page registers
    // kind/state only, its figures being page-granular (05
    // section 2). The kind is read off the published image's
    // type byte.
    void note_page_kind(PageGuard& guard) {
        const auto bytes = guard.bytes();
        const bool is_tree =
            !bytes.empty() &&
            (bytes[0] == static_cast<std::byte>(PageType::kLeaf) ||
             bytes[0] == static_cast<std::byte>(PageType::kInternal));
        if (is_tree) {
            PageImage image;
            std::copy(bytes.begin(), bytes.end(), image.begin());
            state_.db->note_tree_page(guard.page_id(), image);
            return;
        }
        state_.db->note_page_kind(guard.page_id(),
                                  DbInner::PageKind::kOverflow,
                                  DbInner::PageState::kInUse);
    }

    // Appends the FPI PageImage for `before` when the trigger of
    // 03 section 3.1 fires: the page's stamp predates the last
    // completed checkpoint, so redo cannot trust the on-disk
    // image past that checkpoint and needs the pre-image in the
    // log. Chained, in both modes (see the class comment).
    std::expected<void, ErrorState> append_fpi_if_needed(
        const PageGuard& guard, const PageImage& before) {
        if (TreePage::page_lsn_of(before) >=
            state_.db->last_checkpoint_end_lsn()) {
            return {};
        }
        LogRecord record;
        record.type = LogRecordType::kPageImage;
        record.page_id = guard.page_id();
        record.page_image = before;
        auto appended = append_record(state_, record);
        if (!appended) return fail_like<void>(appended);
        // The FPI is the page's first record since the last
        // checkpoint-era clean state in the common case: report
        // it to the dirty page table (03 section 4.1).
        state_.db->pool.note_page_record(guard.page_id(),
                                         appended.value());
        if (mode_ == Mode::kUpdate) entry_.last_lsn = state_.last_lsn;
        return {};
    }

    std::expected<void, ErrorState> log_change(PageGuard& guard,
                                               const PageImage& before,
                                               bool structural) {
        const bool system_record = structural && mode_ == Mode::kClr;
        auto fpi = append_fpi_if_needed(guard, before);
        if (!fpi) return fpi;

        PageImage after;
        const auto bytes = guard.bytes();
        std::copy(bytes.begin(), bytes.end(), after.begin());
        std::vector<LogSpan> spans = diff_page_spans(before, after);
        if (spans.empty()) {
            // The modification rewrote identical bytes (e.g. an
            // undo putting back the value already present): no
            // record — the codec forbids an empty Update, and an
            // empty CLR would say nothing the chain does not
            // already say via the FPI above or the caller's
            // fallback CLR.
            return {};
        }
        LogRecord record;
        record.page_id = guard.page_id();
        record.spans = std::move(spans);
        if (system_record) {
            record.type = LogRecordType::kUpdate;
            record.tx_id = 0;
            record.prev_lsn = 0;
            auto appended = state_.db->append_log_record(record);
            if (!appended) return fail_like<void>(appended);
            state_.db->pool.note_page_record(guard.page_id(),
                                             appended.value());
            // The record is redo-only; the page's stamp is its
            // LSN like any modifying record's.
            TreePage(guard.bytes()).set_page_lsn(appended.value());
            guard.mark_dirty();
            note_page_kind(guard);
            return {};
        }
        record.type =
            mode_ == Mode::kClr ? LogRecordType::kCLR : LogRecordType::kUpdate;
        if (mode_ == Mode::kClr) record.undo_next_lsn = undo_target_;
        auto appended = append_record(state_, record);
        if (!appended) return fail_like<void>(appended);
        state_.db->pool.note_page_record(guard.page_id(),
                                         appended.value());
        if (mode_ == Mode::kUpdate) {
            entry_.last_lsn = state_.last_lsn;
            // One more Update record in this transaction's WAL
            // chain (design-mvcc/02 section 5.1, criterion 1) —
            // counted here, at the append, because this sink is
            // the one place that knows a record (not merely an
            // operation) was written.
            state_.update_record_count.fetch_add(
                1, std::memory_order_relaxed);
        } else {
            wrote_clr_ = true;
        }
        TreePage(guard.bytes()).set_page_lsn(appended.value());
        guard.mark_dirty();
        note_page_kind(guard);
        return {};
    }

    TxState& state_;
    TxState::WriteEntry& entry_;
    Mode mode_;
    Lsn undo_target_;
    bool wrote_clr_ = false;
    bool split_happened_ = false;
};

// A dummy CLR (03 section 2.6): transaction 0, no spans, no page —
// the marker that a nested top action (a split) is complete and
// never needs undoing. Appended unchained: it belongs to no
// transaction's chain.
std::expected<void, ErrorState> append_dummy_clr(DbInner& inner) {
    LogRecord dummy;
    dummy.type = LogRecordType::kCLR;
    dummy.tx_id = 0;
    dummy.prev_lsn = 0;
    dummy.page_id = 0;
    auto appended = inner.append_log_record(dummy);
    if (!appended) return fail_like<void>(appended);
    return {};
}

// ------------------------------------------------------------------
// Application: a staged entry reaches the tree (design-mvcc/01
// sections 5–6, design-mvcc/07 sections 5.3 and 7.3)
// ------------------------------------------------------------------

// Where one Put's payload comes from at application time: the
// staged memory copy, or the spill file (streamed into the
// overflow chain in bounded chunks — never assembled whole,
// 07 section 7.3). `key_spill` likewise names the key's spill
// record when the key itself is spilled, so its key chain can
// stream from the file; the key string itself is materialised
// by the caller for the tree's lookup path.
struct PutPayload {
    std::span<const std::byte> memory;
    const SpillReference* value_spill = nullptr;
    const SpillReference* key_spill = nullptr;
    std::uint64_t value_size = 0;
};

// Applies one Put to the tree, assuming the caller holds the
// key's exclusive lock and has staged the entry. This is the
// apply-at-operation-time path of 01 sections 5–6, shared by
// Tx::put (for a memory-staged entry, during the call) and by
// the commit path (for a deferred entry, in operation order).
// On failure the caller decides the transaction's fate (abort
// at operation time; the commit failure rules of 07 section
// 7.3 at commit).
std::expected<void, ErrorState> apply_put(TxState& state,
                                          std::string_view key,
                                          PutPayload payload) {
    DbInner& inner = *state.db;
    Tree tree(inner);
    // The chain head, read under the lock (the writer's view of
    // 01 section 5.3). The lock makes the head stable: no other
    // writer can touch this key, and readers never modify
    // chains.
    auto head = tree.head_state(key);
    if (!head) return fail_like<void>(head);
    const Tree::HeadState& hs = head.value();
    // The writer's-view decision of 01 section 5.3: overwriting
    // the transaction's own live version rewrites that cell in
    // place (the chain does not grow); every other case — no
    // chain, an own version this transaction deleted, another
    // transaction's live or deleted head — inserts a new version
    // at the head, leaving the old head untouched.
    const bool overwrite_own =
        hs.exists && hs.creator == state.id && hs.deleter == 0;

    // The conversion of design-mvcc/06 section 3.4 (insert path
    // only). Inserting a new head over a head that holds its
    // non-empty value inline would leave a non-newest version
    // holding an inline value, which the representation
    // invariant forbids — so the head's value first moves into
    // a value chain of its own, under its own write-set entry
    // (pushed before the insert's entry, so reverse-order undo
    // removes the new version first and converts back second).
    // The conversion chain's head is recorded for the
    // abort-time freeing of 06 section 5.4 as soon as its
    // allocation lands.
    if (!overwrite_own && hs.exists && hs.value.has_value() &&
        hs.value->chain_head == 0 && hs.value->total_length > 0) {
        TxState::WriteEntry conv;
        conv.kind = TxState::WriteEntry::Kind::kConvertValue;
        conv.key = std::string(key);
        conv.before = hs.value;
        conv.target_creator = hs.creator;
        conv.first_lsn = state.last_lsn;
        conv.last_lsn = state.last_lsn;
        state.write_set.push_back(std::move(conv));
        std::expected<void, ErrorState> converted;
        {
            CaptureSink sink(state, state.write_set.back(),
                             CaptureSink::Mode::kUpdate, /*undo_target=*/0);
            PageId conv_head = 0;
            auto written = tree.chains().write_chain(
                sink, kChainKindValue,
                std::span<const std::byte>(hs.value->stored), &conv_head);
            if (conv_head != 0) state.created_chains.push_back(conv_head);
            if (!written) {
                converted = fail_like<void>(written);
            } else {
                const ValueData chained{{}, hs.value->total_length,
                                        conv_head};
                converted = tree.rewrite_version_value(key, hs.creator,
                                                       chained, sink);
            }
        }
        if (!converted) return converted;
    }

    // The write-set entry, pushed BEFORE the tree applies
    // anything, so a partially applied operation is undone by
    // the abort (the M3 rule in the file header).
    TxState::WriteEntry entry;
    entry.kind = overwrite_own ? TxState::WriteEntry::Kind::kOverwriteOwn
                               : TxState::WriteEntry::Kind::kInsertVersion;
    entry.key = std::string(key);
    if (overwrite_own) entry.before = hs.value;
    entry.first_lsn = state.last_lsn;
    entry.last_lsn = state.last_lsn;
    state.write_set.push_back(std::move(entry));
    CaptureSink sink(state, state.write_set.back(),
                     CaptureSink::Mode::kUpdate, /*undo_target=*/0);

    // The chains this operation needs, written before the cells
    // that reference them (06 section 5.2's chain-staging rule:
    // a chain page's publication precedes the referencing
    // record, so no durable state ever names a chain page the
    // log does not contain). Each head is recorded for
    // abort-time freeing as soon as its allocation lands, so
    // even a half-written chain is accounted for.
    ValueData new_value;
    if (payload.value_size > kValueInlineMax) {
        PageId value_head = 0;
        std::expected<PageId, ErrorState> written;
        if (payload.value_spill) {
            // Streamed from the spill file a page at a time
            // (07 section 7.3): the reader fills each page's
            // staging from the record, so the payload is never
            // assembled whole in memory.
            const SpillReference& ref = *payload.value_spill;
            SpillFile& spill = *state.spill_file;
            auto reader = [&spill, &ref](std::uint64_t offset,
                                         std::span<std::byte> out) {
                return spill.read_value_at(ref, offset, out);
            };
            written = tree.chains().write_chain_streaming(
                sink, kChainKindValue, payload.value_size, reader,
                &value_head);
        } else {
            written = tree.chains().write_chain(sink, kChainKindValue,
                                                payload.memory, &value_head);
        }
        if (value_head != 0) state.created_chains.push_back(value_head);
        if (!written) return fail_like<void>(written);
        new_value = ValueData{{}, payload.value_size, value_head};
    } else if (payload.value_spill) {
        // A spilled payload at inline size cannot occur (the
        // spill granularity is far above the inline maximum);
        // read it back whole rather than invent a third form.
        auto bytes = state.spill_file->read_value(*payload.value_spill);
        if (!bytes) return fail_like<void>(bytes);
        new_value = ValueData{std::move(bytes).value(), payload.value_size,
                              0};
    } else {
        new_value = ValueData{
            std::vector<std::byte>(payload.memory.begin(),
                                   payload.memory.end()),
            payload.value_size, 0};
    }
    PageId key_chain = 0;
    if (!overwrite_own && !hs.exists && key.size() > kKeyInlineMax) {
        // A brand-new long key: its key chain holds the bytes
        // past the stored prefix (06 section 3.2). An existing
        // key needs none — insert_version adopts the descriptor
        // its cells already carry.
        std::expected<PageId, ErrorState> written;
        if (payload.key_spill) {
            const SpillReference& ref = *payload.key_spill;
            SpillFile& spill = *state.spill_file;
            auto reader = [&spill, &ref](std::uint64_t offset,
                                         std::span<std::byte> out) {
                return spill.read_key_at(ref, offset + kKeyPrefixBytes,
                                         out);
            };
            written = tree.chains().write_chain_streaming(
                sink, kChainKindKey, key.size() - kKeyPrefixBytes, reader,
                &key_chain);
        } else {
            const auto key_bytes = key_bytes_of(key);
            written = tree.chains().write_chain(
                sink, kChainKindKey, key_bytes.subspan(kKeyPrefixBytes),
                &key_chain);
        }
        if (key_chain != 0) state.created_chains.push_back(key_chain);
        if (!written) return fail_like<void>(written);
    }

    // Apply through the tree; the sink appends one physiological
    // Update per modified page (plus FPIs and split records) and
    // stamps each page with its record's LSN.
    std::expected<void, ErrorState> applied;
    if (overwrite_own) {
        // The superseded representation's chain (if any) is
        // detached by the rewrite: recorded now, freed at commit
        // or left referenced by the abort's undo (06 section
        // 5.3's reference-removal-first rule, at the
        // transaction's own reclamation points).
        if (hs.value.has_value() && hs.value->chain_head != 0) {
            state.detached_chains.push_back(hs.value->chain_head);
        }
        applied = tree.rewrite_version_value(key, state.id, new_value, sink);
    } else {
        applied = tree.insert_version(key, new_value, key_chain, state.id,
                                      sink);
        if (applied) state.created_versions.push_back(std::string(key));
    }
    return applied;
}

// Applies one Delete to the tree, assuming the caller holds
// the key's exclusive lock: the deleter mark of 01 section
// 5.3. Error::NotFound (no chain, or a head already deleted in
// the latest state) is returned as-is — at operation time the
// transaction continues; the cell is never physically removed
// by a delete.
std::expected<void, ErrorState> apply_delete(TxState& state,
                                             std::string_view key) {
    Tree tree(*state.db);
    auto head = tree.head_state(key);
    if (!head) return fail_like<void>(head);
    if (!head.value().exists || head.value().deleter != 0) {
        return std::unexpected(ErrorState{Error::NotFound});
    }
    TxState::WriteEntry entry;
    entry.kind = TxState::WriteEntry::Kind::kDeleteMark;
    entry.key = std::string(key);
    entry.before = head.value().value;
    entry.first_lsn = state.last_lsn;
    entry.last_lsn = state.last_lsn;
    state.write_set.push_back(std::move(entry));
    CaptureSink sink(state, state.write_set.back(),
                     CaptureSink::Mode::kUpdate, /*undo_target=*/0);
    return tree.mark_head_deleted(key, state.id, sink);
}

// Commit phase 1 (07 section 7.3): applies every deferred
// staged entry, in operation order, through the same paths a
// memory-staged operation uses at call time. The transaction
// still holds every key lock, so the equivalence argument of
// 07 section 5.3 covers this phase. A Delete whose target is
// already absent at application is the desired end state (its
// call-time existence check passed against the staged view,
// and an earlier entry of this same commit phase may have
// changed the head since) — it is not an error here.
std::expected<void, ErrorState> apply_deferred_entries(TxState& state) {
    for (std::size_t i = 0; i < state.staged_writes.size(); ++i) {
        TxState::StagedWrite& entry = state.staged_writes[i];
        if (entry.applied) continue;
        auto key = staged_key_materialise(state, entry);
        if (!key) return std::unexpected(key.error());
        // The materialised key is a transient operation copy
        // (07 section 2), charged for the application's
        // duration.
        auto key_hold =
            state.db->memory_budget().charge(key.value().size());
        std::expected<void, ErrorState> applied;
        if (entry.kind == TxState::StagedWrite::Kind::kPut) {
            PutPayload payload;
            payload.value_size = entry.value_ref
                                     ? entry.value_ref->value_length
                                     : entry.value.size();
            if (entry.value_ref) {
                payload.value_spill = &*entry.value_ref;
            } else {
                payload.memory = entry.value;
            }
            if (entry.key_ref) payload.key_spill = &*entry.key_ref;
            applied = apply_put(state, key.value(), payload);
        } else {
            applied = apply_delete(state, key.value());
            if (!applied && applied.error().error == Error::NotFound) {
                applied = {};
            }
        }
        if (!applied) return applied;
        entry.applied = true;
        entry.deferred = false;
        // The payload now lives in pages and the WAL: release
        // its charge and its staging (07 section 5.3).
        entry.value.clear();
        entry.value_ref.reset();
        entry.value_charge.reset();
    }
    return {};
}

// The scan overlay of 07 section 7.2: merges the staged
// write set's unapplied entries into a snapshot scan's result.
// For every key whose LATEST staged entry is unapplied, that
// entry — not the snapshot — decides the key's presence and
// value in the writer's own scan: a Put replaces (or
// introduces) the entry, a Delete hides it. Keys whose latest
// staged entry is applied are already reflected in the
// snapshot walk through the chain. The merge runs over a
// key-ordered map, so the result stays in key order.
std::expected<std::vector<Entry>, ErrorState> overlay_staged_entries(
    TxState& state, std::vector<Entry> base, std::string_view start,
    std::string_view end) {
    // The distinct keys with an unapplied latest entry, by
    // staged index of that latest entry.
    std::vector<std::size_t> latest_unapplied;
    for (std::size_t i = 0; i < state.staged_writes.size(); ++i) {
        if (state.staged_writes[i].applied) continue;
        bool replaced = false;
        for (std::size_t& slot : latest_unapplied) {
            auto equal = staged_entries_equal(state, state.staged_writes[slot],
                                              state.staged_writes[i]);
            if (!equal) return std::unexpected(equal.error());
            if (equal.value()) {
                slot = i;
                replaced = true;
                break;
            }
        }
        if (!replaced) latest_unapplied.push_back(i);
    }
    if (latest_unapplied.empty()) return base;

    std::map<std::string, std::vector<std::byte>> merged;
    for (auto& entry : base) {
        merged.emplace(std::move(entry.key), std::move(entry.value));
    }
    for (const std::size_t index : latest_unapplied) {
        TxState::StagedWrite& entry = state.staged_writes[index];
        // Range membership, streamed for a spilled key (an
        // empty bound is unbounded on that side).
        bool in_range = false;
        if (entry.key_ref) {
            bool low_ok = start.empty();
            bool high_ok = end.empty();
            if (!low_ok) {
                auto cmp = state.spill_file->key_compare(*entry.key_ref,
                                                         start);
                if (!cmp) return std::unexpected(cmp.error());
                low_ok = cmp.value() >= 0;
            }
            if (!high_ok) {
                auto cmp =
                    state.spill_file->key_compare(*entry.key_ref, end);
                if (!cmp) return std::unexpected(cmp.error());
                high_ok = cmp.value() < 0;
            }
            in_range = low_ok && high_ok;
        } else {
            in_range = (start.empty() || entry.key >= start) &&
                       (end.empty() || entry.key < end);
        }
        if (!in_range) continue;
        auto key = staged_key_materialise(state, entry);
        if (!key) return std::unexpected(key.error());
        if (entry.kind == TxState::StagedWrite::Kind::kDelete) {
            merged.erase(key.value());
            continue;
        }
        if (entry.value_ref) {
            auto bytes = state.spill_file->read_value(*entry.value_ref);
            if (!bytes) return std::unexpected(bytes.error());
            merged[key.value()] = std::move(bytes).value();
        } else {
            merged[key.value()] = entry.value;
        }
    }
    std::vector<Entry> out;
    out.reserve(merged.size());
    for (auto& [key, value] : merged) {
        out.push_back(Entry{std::move(key), std::move(value)});
    }
    return out;
}

// Undoes one write-set entry (abort_transaction, step 3):
// applies the entry's version-level inverse through the tree
// with a CLR-mode CaptureSink, and closes the entry's chain: the
// data CLR (or, when the undo changed no bytes, a fallback empty
// CLR) carries undoNextLSN = entry.first_lsn, and a dummy CLR
// closes each split — the forward operation's (recorded in the
// entry at write time by the sink, which the tree tells about
// structural changes directly) and the undo's own.
std::expected<void, ErrorState> finish_entry(TxState& state,
                                             std::size_t index) {
    TxState::WriteEntry& entry = state.write_set[index];
    if (entry.first_lsn == entry.last_lsn) {
        return {};  // the operation appended nothing; nothing to undo
    }
    const bool forward_split = entry.split;

    // Apply the entry's inverse through the tree (no lock
    // acquisition — this transaction still holds all its locks).
    CaptureSink sink(state, entry, CaptureSink::Mode::kClr, entry.first_lsn);
    Tree tree(*state.db);
    std::expected<void, ErrorState> applied = {};
    // Error::BufferFull is transient — other transactions hold
    // the frames the undo needs, and they release them as they
    // finish — so it is retried: an undo that gave up on it
    // would leave this transaction's writes visible to later
    // transactions in this process, which no recovery pass would
    // ever clean up (recovery only runs at open). Other errors
    // are final: rollback is best-effort past them and recovery
    // finishes the job (06 section 4). The retry is bounded by a
    // generous wall-clock budget per undo step (10 s, sleeping
    // with backoff from 100 µs up to 2 ms — a spin count would
    // make the bound depend on machine speed); exhausting it
    // degrades to the best-effort behaviour, reported through
    // the caller's first_error.
    const auto deadline =
        std::chrono::steady_clock::now() + std::chrono::seconds(10);
    auto backoff = std::chrono::microseconds(100);
    for (;;) {
        // The version-level inverse of the forward operation
        // (design-mvcc/01 section 5.3, recorded as the entry's
        // kind at write time). Entries run newest-first, so the
        // chain head is exactly the cell the forward operation
        // left. A removal or clear that finds nothing is the
        // desired end state already — the forward operation may
        // have failed before its change landed (the M3 rule).
        switch (entry.kind) {
            case TxState::WriteEntry::Kind::kInsertVersion: {
                auto removed =
                    tree.erase_version(entry.key, state.id, sink);
                applied = removed ? std::expected<void, ErrorState>{}
                                  : std::unexpected(removed.error());
                break;
            }
            case TxState::WriteEntry::Kind::kOverwriteOwn:
                applied = tree.rewrite_version_value(entry.key, state.id,
                                                     *entry.before, sink);
                break;
            case TxState::WriteEntry::Kind::kConvertValue:
                // Restore the converted cell's inline
                // representation (design-mvcc/06 section 3.4):
                // the cell is named by its creator, not by this
                // transaction.
                applied = tree.rewrite_version_value(
                    entry.key, entry.target_creator, *entry.before, sink);
                break;
            case TxState::WriteEntry::Kind::kDeleteMark: {
                auto cleared =
                    tree.clear_deleter(entry.key, state.id, sink);
                applied = cleared ? std::expected<void, ErrorState>{}
                                  : std::unexpected(cleared.error());
                break;
            }
        }
        if (applied || applied.error().error != Error::BufferFull) {
            break;
        }
        if (std::chrono::steady_clock::now() >= deadline) {
            break;
        }
        std::this_thread::sleep_for(backoff);
        backoff = std::min(backoff * 2, std::chrono::microseconds(2000));
    }
    if (!applied) return applied;

    if (!sink.wrote_clr()) {
        // The undo changed no bytes (the before-image was already
        // in place, or the forward operation's data update never
        // landed): the chain still has to close at the entry's
        // first forward record, so write the fallback CLR —
        // empty spans, undoNextLSN = the undo target.
        LogRecord clr;
        clr.type = LogRecordType::kCLR;
        clr.page_id = 0;
        clr.undo_next_lsn = entry.first_lsn;
        auto appended = append_record(state, clr);
        if (!appended) return fail_like<void>(appended);
    }
    // One dummy CLR per nested top action this entry performed:
    // the forward operation's split, and a split the undo itself
    // performed (03 section 2.6).
    if (forward_split) {
        auto dummy = append_dummy_clr(*state.db);
        if (!dummy) return dummy;
    }
    if (sink.split_happened()) {
        auto dummy = append_dummy_clr(*state.db);
        if (!dummy) return dummy;
    }
    return {};
}

}  // namespace

// The abort procedure proper: the caller holds the
// terminal-transition claim (abort_transaction below, or
// Tx::commit for its internal abort).
std::expected<void, ErrorState> abort_transaction_impl(TxState& state) {
    std::expected<void, ErrorState> first_error = {};

    // Step 2 of 06 section 3, in ARIES form: the Abort record
    // comes before the undo, so a crash during the undo leaves a
    // transaction analysis already knows is aborting (04 section
    // 6.2). A read-only transaction wrote no records and needs
    // no Abort record.
    if (!state.write_set.empty()) {
        LogRecord record;
        record.type = LogRecordType::kAbort;
        auto appended = append_record(state, record);
        if (!appended && first_error) {
            first_error = fail_like<void>(appended);
        }
    }

    // Step 3: undo the write set in reverse order. Everything
    // the undo needs is in memory — the entries' before-images
    // and split flags were recorded at write time — so no
    // read-back of the log is needed here.
    if (!state.write_set.empty()) {
        for (std::size_t i = state.write_set.size(); i-- > 0;) {
            auto undone = finish_entry(state, i);
            if (!undone && first_error) first_error = undone;
        }
        // The End record closes the transaction's chain (04
        // section 6.2): with it durable or not, recovery can tell
        // a finished abort from an interrupted one.
        LogRecord end;
        end.type = LogRecordType::kEnd;
        auto appended = append_record(state, end);
        if (!appended && first_error) {
            first_error = fail_like<void>(appended);
        }
    }

    // Free the overflow chains this transaction created
    // (design-mvcc/06 section 5.4): the undo has removed or
    // de-converted every cell that referenced them, and this
    // transaction still holds all its key locks, so no other
    // writer can have adopted them. Freeing is the unlogged
    // bookkeeping update of 06 section 5.3; a failure is ignored
    // (a chain that stays marked in use is a leak, never a
    // corruption). The DETACHED chains are deliberately not
    // freed here: the undo restored the representations that
    // reference them.
    if (!state.created_chains.empty()) {
        Tree tree(*state.db);
        for (const PageId head : state.created_chains) {
            auto freed = tree.chains().free_chain(head);
            (void)freed;
        }
        state.created_chains.clear();
    }

    // Publish the outcome (design-mvcc/01 section 4.3): a
    // writer's aborted outcome is published only now, after the
    // undo has fully run — a reader resolving this transaction
    // as aborted must never meet a version the undo has not yet
    // removed. A read-only transaction published nothing, so its
    // entry is simply retired.
    if (!state.write_set.empty()) {
        state.db->publish_aborted(state.id);
    } else {
        state.db->retire_tx_status(state.id);
    }

    // Step 4: locks are released last (06 section 5).
    release_locks(state);
    state.phase = TxState::Phase::kAborted;
    // The spill file is unlinked and every memory charge
    // released (design-mvcc/07 sections 7.4 and 8): unapplied
    // staged entries needed no undo at all — nothing was logged
    // or paged for them — and applied ones are undone above.
    close_spill_file(state);
    clear_staged_charges(state);
    state.terminal_done.store(true);
    return first_error;
}

std::expected<void, ErrorState> abort_transaction(TxState& state) {
    // The terminal-transition claim (see TxState): a second
    // concurrent caller — shutdown's abort pass racing this
    // transaction's own unwinding out of an interrupted lock
    // wait, or a commit that claimed the transition first —
    // waits for the claim owner's procedure to finish instead
    // of running it again on the same state.
    if (state.abort_claimed.exchange(true)) {
        while (!state.terminal_done.load()) {
            std::this_thread::yield();
        }
        return {};
    }
    return abort_transaction_impl(state);
}

// ------------------------------------------------------------------
// Tx handle
// ------------------------------------------------------------------

Tx::Tx(std::shared_ptr<DbInner> inner, std::unique_ptr<TxState> state)
    : inner_(std::move(inner)), state_(std::move(state)) {}

Tx::Tx(Tx&& other) noexcept = default;
Tx& Tx::operator=(Tx&& other) noexcept = default;

Tx::~Tx() {
    if (!state_) return;
    if (state_->phase == TxState::Phase::kActive) {
        // A destructor cannot report errors; a rollback failure
        // here is left for recovery to finish, which is safe by
        // 06 section 4.
        auto aborted = abort_transaction(*state_);
        (void)aborted;
    }
    inner_->unregister_tx(state_.get());
}

std::expected<void, ErrorState> Tx::put(std::string_view key,
                     std::span<const std::byte> val) {
    TxState& state = *state_;
    if (auto usable = check_usable(state); !usable) return usable;
    DbInner& inner = *state.db;
    // The configured size limits come first (design-mvcc/06
    // section 1.1): a key above storage.max_key_bytes fails
    // with Error::KeyTooLarge and a value above
    // storage.max_value_bytes with Error::ValueTooLarge, even
    // when the payload would also exceed the format's inline
    // capacity. Argument errors leave the transaction active
    // and untouched (07 section 3).
    if (key.size() > inner.config().storage_max_key_bytes) {
        return std::unexpected(ErrorState{Error::KeyTooLarge});
    }
    if (val.size() > inner.config().storage_max_value_bytes) {
        return std::unexpected(ErrorState{Error::ValueTooLarge});
    }
    if (auto valid = validate_key_arg(key, /*allow_empty=*/false);
        !valid) {
        return valid;
    }
    // Stage the entry BEFORE the lock (design-mvcc/07 section
    // 5.2). A spill I/O failure fails the operation with
    // Error::Io and aborts the transaction — and does not
    // poison the WAL (07 section 9.2).
    auto staged = stage_put(state, key, val);
    if (!staged) {
        auto error = fail_like<void>(staged);
        auto aborted = abort_transaction(state);
        (void)aborted;
        return error;
    }
    const std::size_t staged_index = staged.value();
    // The exclusive key lock (01 section 6, 02): the request
    // waits; on a deadlock-victim, timeout, or interruption
    // outcome the transaction aborts before anything is logged.
    if (const LockResult lock = acquire_lock(state, key, LockMode::kExclusive);
        lock != LockResult::kGranted) {
        auto aborted = abort_transaction(state);
        (void)aborted;
        return std::unexpected(ErrorState{lock_failure_error(lock)});
    }
    TxState::StagedWrite& entry = state.staged_writes[staged_index];
    if (entry.deferred) {
        // Spill-staged (or deferred by the contagion rule): the
        // staged entry alone carries the write until commit
        // applies it in operation order (07 sections 5.3/7.3).
        return {};
    }
    // Memory-staged: apply now, from the staged copy (07
    // section 5.3). Any error aborts the transaction (the M3
    // rule, noted in 06 section 3): the write set already holds
    // this operation's entry, so rollback undoes the partial
    // application, and no silent partial success survives.
    PutPayload payload;
    payload.memory = entry.value;
    payload.value_size = entry.value.size();
    auto applied = apply_put(state, entry.key, payload);
    if (!applied) {
        auto aborted = abort_transaction(state);
        (void)aborted;
        return applied;
    }
    entry.applied = true;
    // The value's bytes now live in pages and the WAL, which
    // are not charged (07 section 2): release its charge and
    // its staging. The key charge is retained with the entry
    // until the transaction ends.
    entry.value.clear();
    entry.value_charge.reset();
    return {};
}

std::expected<std::vector<std::byte>, ErrorState> Tx::get(std::string_view key) {
    TxState& state = *state_;
    if (auto usable = check_usable(state); !usable) {
        return fail_like<std::vector<std::byte>>(usable);
    }
    if (auto valid = validate_key_arg(key, /*allow_empty=*/false);
        !valid) {
        return fail_like<std::vector<std::byte>>(valid);
    }
    // Own writes first (design-mvcc/07 section 7.2): when the
    // key's latest staged entry is unapplied, it — not the
    // snapshot chain — is this transaction's value for the key.
    // A spill read failure is Error::Io and aborts the
    // transaction (07 section 9.2).
    auto latest = find_latest_staged(state, key);
    if (!latest) {
        auto error = fail_like<std::vector<std::byte>>(latest);
        auto aborted = abort_transaction(state);
        (void)aborted;
        return error;
    }
    if (latest.value()) {
        TxState::StagedWrite& entry =
            state.staged_writes[latest.value().value()];
        if (!entry.applied) {
            if (entry.kind == TxState::StagedWrite::Kind::kDelete) {
                return std::unexpected(ErrorState{Error::NotFound});
            }
            if (entry.value_ref) {
                auto bytes = state.spill_file->read_value(*entry.value_ref);
                if (!bytes) {
                    auto error =
                        fail_like<std::vector<std::byte>>(bytes);
                    auto aborted = abort_transaction(state);
                    (void)aborted;
                    return error;
                }
                // The assembled value is a transient operation
                // copy, charged while the library holds it (07
                // section 2).
                auto hold = state.db->memory_budget().charge(
                    bytes.value().size());
                (void)hold;
                return std::move(bytes).value();
            }
            auto hold =
                state.db->memory_budget().charge(entry.value.size());
            (void)hold;
            return entry.value;
        }
    }
    // No key lock (design-mvcc/01 section 6): the version store
    // evaluates the key's chain against this transaction's
    // snapshot. A reader never waits for a writer and is never
    // aborted by one; a failure here is a storage-level error,
    // which aborts as before.
    VersionStore store(*state.db);
    auto value = store.get(state.id, state.snapshot, key);
    if (!value) {
        auto error = fail_like<std::vector<std::byte>>(value);
        auto aborted = abort_transaction(state);
        (void)aborted;
        return error;
    }
    if (!value.value()) {
        return std::unexpected(ErrorState{Error::NotFound});
    }
    // The materialised result is charged as a transient copy
    // while the library assembles it (07 section 2).
    auto hold = state.db->memory_budget().charge(value.value()->size());
    (void)hold;
    return *value.value();
}

std::expected<void, ErrorState> Tx::delete_(std::string_view key) {
    TxState& state = *state_;
    if (auto usable = check_usable(state); !usable) return usable;
    DbInner& inner = *state.db;
    // The configured key limit comes first, as in Put
    // (design-mvcc/06 section 1.1): Error::KeyTooLarge.
    if (key.size() > inner.config().storage_max_key_bytes) {
        return std::unexpected(ErrorState{Error::KeyTooLarge});
    }
    if (auto valid = validate_key_arg(key, /*allow_empty=*/false);
        !valid) {
        return valid;
    }
    // Stage before the lock (design-mvcc/07 section 5.2); a
    // spill I/O failure aborts the transaction (07 section
    // 9.2), as in Put.
    auto staged = stage_delete(state, key);
    if (!staged) {
        auto error = fail_like<void>(staged);
        auto aborted = abort_transaction(state);
        (void)aborted;
        return error;
    }
    const std::size_t staged_index = staged.value();
    if (const LockResult lock = acquire_lock(state, key, LockMode::kExclusive);
        lock != LockResult::kGranted) {
        auto aborted = abort_transaction(state);
        (void)aborted;
        return std::unexpected(ErrorState{lock_failure_error(lock)});
    }
    TxState::StagedWrite& entry = state.staged_writes[staged_index];
    if (entry.deferred) {
        // The delete applies at commit; its NotFound semantics
        // are decided NOW, against the writer's view: the latest
        // earlier staged entry for the key when there is one
        // (a staged Put stands, a staged Delete hides), else
        // the chain head under the lock (01 section 5.3's
        // delete rows).
        bool exists = false;
        auto latest = find_latest_staged(state, key);
        if (!latest) {
            auto error = fail_like<void>(latest);
            auto aborted = abort_transaction(state);
            (void)aborted;
            return error;
        }
        // find_latest_staged returns THIS entry (it is the
        // latest); walk the bucket for the latest EARLIER one.
        std::optional<std::size_t> earlier;
        {
            const auto it = state.staged_index.find(hash_key(key));
            if (it != state.staged_index.end()) {
                for (std::size_t j = it->second.size(); j-- > 0;) {
                    const std::size_t candidate = it->second[j];
                    if (candidate >= staged_index) continue;
                    auto equal = staged_key_equals(
                        state, state.staged_writes[candidate], key);
                    if (!equal) {
                        auto error = fail_like<void>(equal);
                        auto aborted = abort_transaction(state);
                        (void)aborted;
                        return error;
                    }
                    if (equal.value()) {
                        earlier = candidate;
                        break;
                    }
                }
            }
        }
        if (earlier) {
            exists = state.staged_writes[earlier.value()].kind ==
                     TxState::StagedWrite::Kind::kPut;
        } else {
            Tree tree(inner);
            auto head = tree.head_state(key);
            if (!head) {
                auto error = fail_like<void>(head);
                auto aborted = abort_transaction(state);
                (void)aborted;
                return error;
            }
            exists = head.value().exists && head.value().deleter == 0;
        }
        if (!exists) {
            // Not staged after all: the entry and its charges
            // are discarded, and the transaction continues (07
            // section 2's NotFound rule).
            discard_staged(state, staged_index);
            return std::unexpected(ErrorState{Error::NotFound});
        }
        return {};
    }
    // Memory-staged: apply now. apply_delete's NotFound (no
    // chain, or a head already deleted in the latest state) is
    // not an error that aborts: the staged entry is discarded
    // and the transaction continues, exactly as the
    // pre-enhancement delete behaved. Any other failure aborts
    // (the M3 rule).
    auto applied = apply_delete(state, key);
    if (!applied) {
        if (applied.error().error == Error::NotFound) {
            discard_staged(state, staged_index);
            return applied;
        }
        auto aborted = abort_transaction(state);
        (void)aborted;
        return applied;
    }
    entry.applied = true;
    return {};
}

std::expected<std::vector<Entry>, ErrorState> Tx::scan_range(std::string_view start,
                                          std::string_view end) {
    TxState& state = *state_;
    if (auto usable = check_usable(state); !usable) {
        return fail_like<std::vector<Entry>>(usable);
    }
    if (auto valid = validate_key_arg(start, /*allow_empty=*/true);
        !valid) {
        return fail_like<std::vector<Entry>>(valid);
    }
    if (auto valid = validate_key_arg(end, /*allow_empty=*/true);
        !valid) {
        return fail_like<std::vector<Entry>>(valid);
    }
    if (!start.empty() && !end.empty() && start >= end) {
        return {};
    }
    // No key locks (design-mvcc/01 section 6): the version store
    // evaluates every key's chain against this transaction's
    // snapshot as the scan passes it (01 section 5.2). The
    // result is the snapshot's fixed version set: repeatable
    // within the transaction, and free of phantoms — a key
    // inserted and committed after Begin does not appear.
    VersionStore store(*state.db);
    auto entries = store.scan_range(state.id, state.snapshot, start, end);
    if (!entries) {
        auto error = fail_like<std::vector<Entry>>(entries);
        auto aborted = abort_transaction(state);
        (void)aborted;
        return error;
    }
    // The staged overlay (design-mvcc/07 section 7.2): the
    // transaction's own unapplied writes merge into the
    // snapshot result. A spill read failure aborts, as in Get.
    auto overlaid =
        overlay_staged_entries(state, std::move(entries).value(), start, end);
    if (!overlaid) {
        auto error = fail_like<std::vector<Entry>>(overlaid);
        auto aborted = abort_transaction(state);
        (void)aborted;
        return error;
    }
    // The accumulated result entries are the call's scan state,
    // charged while the library holds them (07 section 2); the
    // charge releases when the call returns and the result
    // becomes the host's memory.
    std::uint64_t scan_bytes = 0;
    for (const Entry& entry : overlaid.value()) {
        scan_bytes += entry.key.size() + entry.value.size();
    }
    auto hold = state.db->memory_budget().charge(scan_bytes);
    (void)hold;
    return std::move(overlaid).value();
}

std::expected<void, ErrorState> Tx::commit() {
    TxState& state = *state_;
    if (auto usable = check_usable(state); !usable) return usable;
    // Claim the terminal transition (see TxState): if a
    // concurrent abort (shutdown's abort pass) already claimed
    // it, that procedure owns the transaction's ending and this
    // commit reports the abort; if this commit claims it, a
    // concurrent abort waits for the commit to finish instead
    // of undoing state the commit is publishing.
    if (state.abort_claimed.exchange(true)) {
        return std::unexpected(ErrorState{Error::TxAborted});
    }
    // Phase 1 of design-mvcc/07 section 7.3: apply the deferred
    // (spill-staged and contagion-deferred) entries, in
    // operation order, before the Commit record is appended.
    // An I/O failure here fails the commit the way a
    // commit-flush failure does (below): no runtime rollback —
    // the WAL decides the outcome at the next recovery, the
    // spill file is left in place for the open-time cleanup,
    // and if the WAL is involved its sticky poison applies. A
    // non-I/O failure (a transient BufferFull, say) instead
    // takes the ordinary abort path, which undoes whatever the
    // phase applied.
    if (auto applied = apply_deferred_entries(state); !applied) {
        if (applied.error().error == Error::Io) {
            // Resolve the transaction as ABORTED for visibility
            // (07 section 7.3): phase 1 precedes the Commit
            // record, so no Commit record for this transaction
            // can ever reach the WAL — recovery will find a
            // loser and undo it, deterministically. Publishing
            // the aborted outcome here makes the in-process
            // resolution the same one: the versions the phase
            // managed to apply before the failure (and any
            // applied at call time) stay physically in their
            // chains — no runtime undo runs on this path — but
            // with the creator resolved as aborted, no snapshot
            // can ever see them. This differs from the two
            // failure paths below (Commit-record append / flush)
            // precisely in that the outcome there is genuinely
            // undecided — the record may already be durable —
            // so those publish nothing and let the WAL decide;
            // here there is nothing left for the WAL to decide.
            if (!state.write_set.empty()) {
                state.db->publish_aborted(state.id);
            } else {
                state.db->retire_tx_status(state.id);
            }
            release_locks(state);
            state.phase = TxState::Phase::kAborted;
            clear_staged_charges(state);
            state.terminal_done.store(true);
            return applied;
        }
        auto aborted = abort_transaction_impl(state);
        (void)aborted;
        return applied;
    }
    if (!state.write_set.empty()) {
        // Append the Commit record, then flush the WAL up to and
        // including its end: the durability point (03 section
        // 2.4).
        LogRecord record;
        record.type = LogRecordType::kCommit;
        const std::size_t record_size = encode_log_record(record).size();
        auto appended = append_record(state, record);
        if (!appended) {
            // The transaction is aborted; its outcome is decided
            // by the WAL content at the next recovery (07
            // section 2). No runtime rollback is attempted — the
            // record may already be in the file.
            release_locks(state);
            state.phase = TxState::Phase::kAborted;
            clear_staged_charges(state);
            state.terminal_done.store(true);
            return fail_like<void>(appended);
        }
        auto flushed =
            state.db->log.flush_up_to(appended.value() + record_size);
        if (!flushed) {
            release_locks(state);
            state.phase = TxState::Phase::kAborted;
            clear_staged_charges(state);
            state.terminal_done.store(true);
            return flushed;
        }
        // Publish the outcome (01 section 5.1): allocating the
        // commit sequence and recording committed@csn in the
        // status table is the single instant this transaction's
        // versions become visible to snapshots taken from now
        // on. (On the two failure paths above, no outcome is
        // published: the WAL decides at recovery, in-process
        // readers keep resolving the still-active creator as
        // invisible, and check_usable's poisoned-Db rule keeps
        // any snapshot read from observing the limbo state.)
        state.db->publish_committed(state.id);
        // Vacuum's delete-pressure bookkeeping (design-mvcc/05
        // section 6): the scheduler's delete-count trigger arm
        // measures the deletes committed since vacuum last ran.
        // Counted here, at publication — the first moment the
        // deletes are irrevocable — so a transaction that later
        // aborts (or is still running) never arms the trigger
        // for deletes that may yet be undone. One count per
        // write-set entry of kind kDeleteMark: one per key this
        // transaction marked deleted.
        std::uint64_t delete_marks = 0;
        for (const auto& entry : state.write_set) {
            if (entry.kind == TxState::WriteEntry::Kind::kDeleteMark) {
                ++delete_marks;
            }
        }
        if (delete_marks > 0) {
            state.db->note_committed_deletes(delete_marks);
        }
        // Free the overflow chains this transaction's overwrites
        // detached (design-mvcc/06 section 5.3): publication is
        // the point after which no rollback can restore the
        // representations that referenced them. (The two failure
        // paths above deliberately do NOT free: the WAL decides
        // those transactions' outcomes at recovery, and their
        // chains must survive for it.) Freeing is the unlogged
        // bookkeeping update; a failure is ignored — a leaked
        // chain is reclaimed by Phase 3's FSM rebuild, never a
        // corruption.
        if (!state.detached_chains.empty()) {
            Tree tree(*state.db);
            for (const PageId chain_head : state.detached_chains) {
                auto freed = tree.chains().free_chain(chain_head);
                (void)freed;
            }
            state.detached_chains.clear();
        }
        // The End record, off the critical path (03 section 2.4):
        // the commit is already durable, so an append failure
        // here does not uncommit it — the transaction is marked
        // committed and its locks released, the error is reported
        // to the caller, and recovery writes the missing End (04
        // section 3's Committing state exists for exactly this).
        LogRecord end;
        end.type = LogRecordType::kEnd;
        auto end_appended = append_record(state, end);
        release_locks(state);
        state.phase = TxState::Phase::kCommitted;
        // The terminal transition (07 section 8): the spill
        // file — consumed by phase 1 — is unlinked and every
        // memory charge released.
        close_spill_file(state);
        clear_staged_charges(state);
        state.terminal_done.store(true);
        if (!end_appended) return fail_like<void>(end_appended);
        // The commit is complete. No checkpoint trigger runs on
        // this path any more: periodic checkpoints belong to
        // the scheduler (00 section 6), whose workload arm the
        // appends above have already notified through the
        // append funnel (DbInner::append_log_record_locked).
        return {};
    }
    // A read-only commit is a no-op apart from lock release
    // (06 section 7); its status entry is retired — it published
    // no versions and no deleter marks, so no reader can ever
    // need its outcome.
    state.db->retire_tx_status(state.id);
    release_locks(state);
    state.phase = TxState::Phase::kCommitted;
    close_spill_file(state);
    clear_staged_charges(state);
    state.terminal_done.store(true);
    return {};
}

std::expected<void, ErrorState> Tx::rollback() {
    TxState& state = *state_;
    if (auto usable = check_usable(state); !usable) return usable;
    auto aborted = abort_transaction(state);
    // A rollback appends as much WAL as a commit does; the
    // scheduler's workload notification in the append funnel
    // covers it the same way (00 section 6.2).
    return aborted;
}

// ------------------------------------------------------------------
// Db::begin
// ------------------------------------------------------------------

std::expected<Tx, ErrorState> Db::begin() const {
    if (!inner_ || inner_->is_closed() || inner_->is_closing()) {
        return std::unexpected(ErrorState{Error::DbClosed});
    }
    // A poisoned Db starts no new transactions (see check_usable).
    if (const auto sticky = inner_->log.sticky_error()) {
        return std::unexpected(*sticky);
    }
    auto state = std::make_unique<TxState>();
    state->db = inner_.get();
    state->id = inner_->allocate_tx_id();
    // The fixed per-transaction bookkeeping charge
    // (design-mvcc/07 section 2): held for the transaction's
    // life and released at its terminal transition (or by the
    // state's destruction if registration below fails).
    state->bookkeeping_charge =
        inner_->memory_budget().charge(kTxBookkeepingChargeBytes);
    // Registration comes FIRST, the snapshot second.
    // Registration re-checks the closing state under the registry
    // mutex: a shutdown() that began after the is_closed() check
    // above has either snapshotted this state for its abort pass
    // (impossible — it is not registered yet) or refuses the
    // registration here, so no transaction can slip in behind the
    // abort pass and survive it. And while this state sits in the
    // registry with its snapshot not yet taken, its snapshot
    // field still reads 0, so oldest_active_snapshot() can only
    // ever see a horizon that is too old, never too new: no
    // version this transaction might still come to see can be
    // reclaimed out from under it in the gap.
    if (!inner_->try_register_tx(state.get())) {
        return std::unexpected(ErrorState{Error::DbClosed});
    }
    // The snapshot (01 sections 2 and 4.2): registering in the
    // status table and reading the current commit sequence are
    // one step, so the snapshot can never name a commit sequence
    // whose publication this transaction could have missed.
    state->snapshot = inner_->begin_snapshot(state->id);
    Tx tx(inner_, std::move(state));
    return tx;
}

}  // namespace jomodb
