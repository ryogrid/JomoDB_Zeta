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
#include "core/stream_state.hpp"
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
// The stream-state charges of design-mvcc/08 section 6.1 (07
// section 2's stream-state bullet): a put stream's fixed state
// is its inline prefix buffer plus one payload assembly buffer;
// a read or scan stream's is its cursor and copied-out
// representation. The streamed payload bytes themselves are
// never charged — they are held nowhere.
constexpr std::uint64_t kPutStreamChargeBytes =
    kValueInlineMax + kOverflowPayloadSize + 512;
constexpr std::uint64_t kReadStreamChargeBytes = 1536;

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

// The distinct keys with an unapplied latest staged entry, by
// staged index of that latest entry: the overlay computation
// of 07 section 7.2, shared by overlay_staged_entries below
// and by the scan stream's frozen overlay (design-mvcc/08
// section 5.1), which is this set restricted to its range.
std::expected<std::vector<std::size_t>, ErrorState>
latest_unapplied_indices(TxState& state) {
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
    return latest_unapplied;
}

// ------------------------------------------------------------------
// The one-stream slot (design-mvcc/08 section 1.2)
// ------------------------------------------------------------------

// Releases the transaction's stream slot when it is held by
// `owner` (a stream state object): finish()/close() and the
// stream destructors call it; a slot held by another stream,
// or by none, is left alone.
void release_stream_slot(TxState& state, const void* owner) {
    if (state.stream_slot.owner == owner) {
        state.stream_slot = TxState::StreamSlot{};
    }
}

// Discards the transaction's open stream, if any: called at
// the terminal transitions — by the abort procedure (which
// rollback, ~Tx, shutdown's abort pass and every forced abort
// funnel through) and by Tx::commit for the read streams it
// closes implicitly. The stream state is marked closed and,
// for a scan stream, its operation ticket released; a put
// stream's artefacts stay where they are — the abort
// procedure's chain cleanup owns them (08 section 3.5). The
// stream object observes the closed flag (and the
// transaction's terminal phase) and reports TxNotActive from
// then on.
void discard_open_stream(TxState& state) {
    TxState::StreamSlot& slot = state.stream_slot;
    if (slot.kind == TxState::StreamSlot::Kind::kNone) return;
    const TxState::StreamSlot::Kind kind = slot.kind;
    void* owner = slot.owner;
    slot = TxState::StreamSlot{};
    if (owner == nullptr) return;
    switch (kind) {
        case TxState::StreamSlot::Kind::kPut:
            static_cast<PutStreamState*>(owner)->open = false;
            break;
        case TxState::StreamSlot::Kind::kGet:
            static_cast<GetStreamState*>(owner)->open = false;
            break;
        case TxState::StreamSlot::Kind::kScan: {
            auto* scan = static_cast<ScanStreamState*>(owner);
            scan->open = false;
            scan->ticket = DbInner::OpTicket{};
            break;
        }
        case TxState::StreamSlot::Kind::kNone:
            break;
    }
}

// The stream exclusions put/delete_ check before staging or
// locking anything (08 sections 1.2 and 5.1): while a
// PutStream is open on a key, a regular put/delete_ of that
// key is InvalidArgument; while a ScanStream is open, a
// put/delete_ of an in-range key is. Read streams exclude
// nothing. The rejections change no state and never abort.
std::expected<void, ErrorState> check_stream_exclusion(
    const TxState& state, std::string_view key) {
    const TxState::StreamSlot& slot = state.stream_slot;
    if (slot.kind == TxState::StreamSlot::Kind::kPut && slot.key == key) {
        return std::unexpected(ErrorState{Error::InvalidArgument});
    }
    if (slot.kind == TxState::StreamSlot::Kind::kScan) {
        const std::string_view start = slot.scan_start;
        const std::string_view end = slot.scan_end;
        // An empty range (non-empty start >= end) refuses
        // nothing; membership is the bound convention of 08
        // section 5.1.
        const bool empty_range =
            !start.empty() && !end.empty() && start >= end;
        const bool in_range = !empty_range &&
                              (start.empty() || key >= start) &&
                              (end.empty() || key < end);
        if (in_range) {
            return std::unexpected(ErrorState{Error::InvalidArgument});
        }
    }
    return {};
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
            state_.db->pool.note_page_fpi(guard.page_id(),
                                          published.value());
            guard.mark_dirty();
            note_page_kind(guard);
            return {};
        }
        auto appended = append_record(state_, record);
        if (!appended) return fail_like<void>(appended);
        entry_.last_lsn = state_.last_lsn;
        // The publication is the page's first record: it is what
        // puts the page in the dirty page table (03 section 4.1)
        // and in the epoch PageImage memory (03 section 3.2).
        state_.db->pool.note_page_record(guard.page_id(),
                                         appended.value());
        state_.db->pool.note_page_fpi(guard.page_id(),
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
        // it to the dirty page table (03 section 4.1) and to
        // the epoch PageImage memory (03 section 3.2).
        state_.db->pool.note_page_record(guard.page_id(),
                                         appended.value());
        state_.db->pool.note_page_fpi(guard.page_id(),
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
    // A value already written as an overflow chain
    // (design-mvcc/08 sections 2.4 and 3): a stream_put's
    // chain, named directly — apply_put writes no chain for
    // it, and does NOT register the head in created_chains
    // (the stream registered it at its first page).
    PageId value_chain = 0;
};

// The first-committer-wins check (design-mvcc/09 section 2;
// the rule of 01 section 6): before a write supersedes or
// marks the chain head read under the key's exclusive lock,
// the head's creator must not have committed after this
// transaction's snapshot S(T) — and, for a Put, neither must
// its deleter mark (the resurrection arm of 09 section 2.2).
// A conflict returns Error::TxAborted; every caller treats it
// as an apply failure and aborts the transaction whole (09
// section 3.1). The check runs before anything is applied, so
// the conflicting operation itself leaves nothing for the
// abort to undo on this key.
//
// The reachability argument of 09 section 2.3 is what makes
// the predicate this small. Under the lock, a non-own creator
// or deleter is never active: both fields are written only by
// the lock holder, and an outcome is published before the
// holder's terminal transition releases the lock. An aborted
// creator is reachable only as the commit-phase-1 I/O-failure
// residue (07 section 7.3) and must pass — its versions are
// invisible to every snapshot, and superseding them is the
// only way the key becomes writable before vacuum passes. An
// unknown creator reads as committed at sequence 0 and passes.
// Only the committed-after-snapshot case conflicts — which is
// why the check reads the raw TxStatus: VersionStore's
// committed_by cannot distinguish that case from active and
// aborted.
std::expected<void, ErrorState> check_write_conflict(
    const TxState& state, const Tree::HeadState& head, bool put) {
    if (!head.exists) return {};
    const DbInner& inner = *state.db;
    if (head.creator != state.id) {
        const TxStatus status = inner.status_of(head.creator);
        if (status.kind == TxStatus::Kind::kCommitted &&
            status.commit_sequence > state.snapshot) {
            return std::unexpected(ErrorState{Error::TxAborted});
        }
    }
    if (put && head.deleter != 0 && head.deleter != state.id) {
        const TxStatus status = inner.status_of(head.deleter);
        if (status.kind == TxStatus::Kind::kCommitted &&
            status.commit_sequence > state.snapshot) {
            return std::unexpected(ErrorState{Error::TxAborted});
        }
    }
    return {};
}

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
    // The FCW check (09 section 2.4), before the conversion
    // step and before any write-set entry is pushed: a
    // conflicted Put has applied nothing.
    if (auto conflict = check_write_conflict(state, hs, /*put=*/true);
        !conflict) {
        return conflict;
    }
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
    if (payload.value_chain != 0) {
        // The chain already exists (a stream_put wrote it) and
        // is already in created_chains: the cell simply names
        // it (design-mvcc/08 section 2.4).
        new_value = ValueData{{}, payload.value_size, payload.value_chain};
    } else if (payload.value_size > kValueInlineMax) {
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
    // The FCW creator arm runs before the NotFound return (09
    // section 2.2): a head created after this transaction's
    // snapshot aborts the transaction even when the head also
    // carries a deleter mark — the key saw committed write
    // activity after the snapshot. (The deleter arm is
    // Put-only: a Delete over a tombstone is the NotFound
    // below, never a mark over a mark.)
    if (head.value().exists) {
        if (auto conflict =
                check_write_conflict(state, head.value(), /*put=*/false);
            !conflict) {
            return conflict;
        }
    }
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

// Stages the result of a finished stream_put (design-mvcc/08
// section 2.4): an ordinary staged Put entry whose payload is
// the stream's prefix bytes (an inline-sized value) or the
// chain the stream wrote (chain-resident — the entry names
// the chain instead of staged bytes or a spill reference, and
// carries no payload charge, 08 section 6.1). The key follows
// the ordinary staging rules (memory-resident, or a key-only
// spill record at or above the granularity). Deferral is the
// contagion rule alone, exactly as 08 section 2.4 states it:
// the entry defers iff the key already has an unapplied staged
// entry. Returns the staged entry's index.
std::expected<std::size_t, ErrorState> stage_streamed(
    TxState& state, std::string_view key,
    std::span<const std::byte> inline_bytes, PageId chain_head,
    std::uint64_t total) {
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
    if (chain_head != 0) {
        entry.value_chain_head = chain_head;
        entry.value_chain_length = total;
    } else {
        entry.value.assign(inline_bytes.begin(), inline_bytes.end());
        entry.value_charge = budget.charge(inline_bytes.size());
    }
    entry.deferred = contagion;
    const std::size_t index = state.staged_writes.size();
    state.staged_writes.push_back(std::move(entry));
    state.staged_index[hash_key(key)].push_back(index);
    return index;
}

// The assembly of 08 section 2.2 behind PutStream::write: the
// inline prefix buffer first; the write that takes the total
// past kValueInlineMax creates the chain writer and feeds it
// the buffered prefix, and every later byte goes to the
// writer. The chain's head is registered in the transaction's
// created_chains after the append attempt that lands its
// first page (08 section 3.3) — on failure as well as on
// success, mirroring apply_put's registration before its
// result is checked: an append that allocated pages and then
// failed has still created a partial chain, and registration
// is what makes it abort-cleanup property. The caller has
// already enforced the length limit and charged the transient
// copy; a failure here is a storage error, and the caller
// aborts the transaction (08 section 2.5).
std::expected<void, ErrorState> stream_write_bytes(
    PutStreamState& stream, std::span<const std::byte> chunk) {
    TxState& state = *stream.tx;
    auto register_head = [&] {
        if (!stream.chain_registered && stream.writer &&
            stream.writer->head() != kNoPage) {
            state.created_chains.push_back(stream.writer->head());
            stream.chain_registered = true;
        }
    };
    if (!stream.writer) {
        const std::size_t room = kValueInlineMax - stream.prefix.size();
        const std::size_t take = std::min(room, chunk.size());
        stream.prefix.insert(
            stream.prefix.end(), chunk.begin(),
            chunk.begin() + static_cast<std::ptrdiff_t>(take));
        stream.total += take;
        chunk = chunk.subspan(take);
        if (chunk.empty()) return {};
        stream.writer = std::make_unique<ChainWriter>(*state.db);
        CaptureSink sink(state, stream.sink_entry,
                         CaptureSink::Mode::kUpdate, /*undo_target=*/0);
        auto appended = stream.writer->append(
            sink, std::span<const std::byte>(stream.prefix));
        register_head();
        if (!appended) return appended;
        stream.prefix.clear();
    }
    CaptureSink sink(state, stream.sink_entry,
                     CaptureSink::Mode::kUpdate, /*undo_target=*/0);
    auto appended = stream.writer->append(sink, chunk);
    register_head();
    if (!appended) return appended;
    stream.total += chunk.size();
    return {};
}

// The abandonment of design-mvcc/08 section 1.2: a put stream
// destroyed (or move-assigned over) while unfinished and its
// transaction still active runs the transaction's abort
// procedure. A finished stream, a moved-from stream, and a
// stream whose transaction already ended are inert.
void abandon_unfinished(PutStreamState& stream) {
    if (!stream.open) return;
    stream.open = false;
    TxState& state = *stream.tx;
    release_stream_slot(state, &stream);
    if (state.phase == TxState::Phase::kActive) {
        auto aborted = abort_transaction(state);
        (void)aborted;
    }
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
            payload.value_size =
                entry.value_ref ? entry.value_ref->value_length
                : entry.value_chain_head ? entry.value_chain_length
                                         : entry.value.size();
            if (entry.value_chain_head) {
                payload.value_chain = *entry.value_chain_head;
            } else if (entry.value_ref) {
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
        // its charge and its staging (07 section 5.3). A
        // chain-resident entry's chain stays in created_chains
        // (the cell names it now; abort cleanup's freeing of
        // created chains remains sound because this entry's
        // write-set entry undoes the cell first).
        entry.value.clear();
        entry.value_ref.reset();
        entry.value_chain_head.reset();
        entry.value_chain_length = 0;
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
    auto latest = latest_unapplied_indices(state);
    if (!latest) return std::unexpected(latest.error());
    const std::vector<std::size_t>& latest_unapplied = latest.value();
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
        if (entry.value_chain_head) {
            // A chain-resident entry (design-mvcc/08 section
            // 2.4): the one-shot scan materialises the chain,
            // as it does a spill record's value.
            OverflowChains chains(*state.db);
            auto bytes = chains.read_chain(*entry.value_chain_head,
                                           entry.value_chain_length,
                                           kChainKindValue);
            if (!bytes) return std::unexpected(bytes.error());
            merged[key.value()] = std::move(bytes).value();
        } else if (entry.value_ref) {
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

// ------------------------------------------------------------------
// Scan stream machinery (design-mvcc/08 section 5)
// ------------------------------------------------------------------

// Materialises a scan stream's cursor key for one next() call.
// The RETAINED locator stays in its bounded form (08 section
// 5.1: bytes, descriptor, or spill reference); the full string
// is a transient operation copy of this call — the same
// materialisation the tree's own scan performs for every key
// it visits.
std::expected<std::string, ErrorState> scan_cursor_key(
    TxState& state, const ScanStreamState::Locator& cursor) {
    if (cursor.spill) {
        auto bytes = state.spill_file->read_key(*cursor.spill);
        if (!bytes) return std::unexpected(bytes.error());
        const auto& v = bytes.value();
        return std::string(reinterpret_cast<const char*>(v.data()),
                           v.size());
    }
    if (cursor.chain_head != 0) {
        const KeyDescriptor descriptor{cursor.prefix,
                                       cursor.total_length,
                                       cursor.chain_head};
        OverflowChains chains(*state.db);
        auto bytes = chains.materialise(descriptor);
        if (!bytes) return std::unexpected(bytes.error());
        const auto& v = bytes.value();
        return std::string(reinterpret_cast<const char*>(v.data()),
                           v.size());
    }
    return std::string(
        reinterpret_cast<const char*>(cursor.bytes.data()),
        cursor.bytes.size());
}

void reset_scan_source(ScanByteSource& source) {
    source.total = 0;
    source.served = 0;
    source.head.clear();
    source.rest.reset();
    source.spill.reset();
    source.spill_is_key = false;
    source.staged_value.reset();
}

// Positions a scan stream on a tree entry (08 section 5.2):
// the cursor takes the key's descriptor form when the key is
// chained (from head_state — a key's descriptor fields are
// the same on every cell of the key), its bytes otherwise;
// the entry's key source is the stored bytes plus the key
// chain's remainder, its value source the visible version's
// representation.
std::expected<void, ErrorState> scan_position_on_tree(
    TxState& state, ScanStreamState& stream,
    VersionStore::VisibleEntry hit) {
    Tree tree(*state.db);
    auto head = tree.head_state(hit.key);
    if (!head) return std::unexpected(head.error());
    const Tree::HeadState& hs = head.value();

    ScanStreamState::Locator& cursor = stream.cursor;
    cursor.has = true;
    cursor.spill.reset();
    if (hs.key_chain_head != 0) {
        cursor.bytes.clear();
        cursor.prefix = hs.key_stored;
        cursor.total_length = hs.key_length;
        cursor.chain_head = hs.key_chain_head;
    } else {
        cursor.bytes.assign(
            reinterpret_cast<const std::byte*>(hit.key.data()),
            reinterpret_cast<const std::byte*>(hit.key.data() +
                                               hit.key.size()));
        cursor.prefix.clear();
        cursor.total_length = hit.key.size();
        cursor.chain_head = 0;
    }

    reset_scan_source(stream.key_source);
    stream.key_source.total = hs.key_length;
    stream.key_source.head = hs.key_stored;
    if (hs.key_chain_head != 0) {
        stream.key_source.rest.emplace(
            *state.db, hs.key_chain_head,
            hs.key_length - hs.key_stored.size(), kChainKindKey);
    }
    reset_scan_source(stream.value_source);
    stream.value_source.total = hit.value.total_length;
    if (hit.value.chain_head == 0) {
        stream.value_source.head = hit.value.stored;
    } else {
        stream.value_source.rest.emplace(*state.db, hit.value.chain_head,
                                         hit.value.total_length,
                                         kChainKindValue);
    }
    stream.has_current = true;
    return {};
}

// Positions a scan stream on a frozen-overlay entry (a staged
// Put; deletes never position). Infallible: every payload home
// serves lazily, at read time.
void scan_position_on_overlay(TxState& state, ScanStreamState& stream,
                              std::size_t index) {
    TxState::StagedWrite& entry = state.staged_writes[index];

    ScanStreamState::Locator& cursor = stream.cursor;
    cursor.has = true;
    cursor.prefix.clear();
    cursor.total_length = 0;
    cursor.chain_head = 0;
    if (entry.key_ref) {
        cursor.spill = *entry.key_ref;
        cursor.bytes.clear();
    } else {
        cursor.spill.reset();
        cursor.bytes.assign(
            reinterpret_cast<const std::byte*>(entry.key.data()),
            reinterpret_cast<const std::byte*>(entry.key.data() +
                                               entry.key.size()));
    }

    reset_scan_source(stream.key_source);
    if (entry.key_ref) {
        stream.key_source.spill = *entry.key_ref;
        stream.key_source.spill_is_key = true;
        stream.key_source.total = entry.key_ref->key_length;
    } else {
        stream.key_source.head.assign(
            reinterpret_cast<const std::byte*>(entry.key.data()),
            reinterpret_cast<const std::byte*>(entry.key.data() +
                                               entry.key.size()));
        stream.key_source.total = entry.key.size();
    }
    reset_scan_source(stream.value_source);
    stream.value_source.total =
        entry.value_chain_head ? entry.value_chain_length
        : entry.value_ref ? entry.value_ref->value_length
                          : entry.value.size();
    if (entry.value_chain_head) {
        stream.value_source.rest.emplace(*state.db,
                                         *entry.value_chain_head,
                                         entry.value_chain_length,
                                         kChainKindValue);
    } else if (entry.value_ref) {
        stream.value_source.spill = *entry.value_ref;
        stream.value_source.spill_is_key = false;
    } else {
        stream.value_source.staged_value = index;
    }
    stream.has_current = true;
}

// Serves the next bytes of one scan byte source (08 section
// 5.2): the spill record by sequential pread, the held head
// bytes, a staged entry's memory copy in place, or the
// remainder chain through its reader — in that composition,
// which is exactly the order the string's bytes live in.
std::expected<std::size_t, ErrorState> scan_serve(
    TxState& state, ScanByteSource& source, std::span<std::byte> dst) {
    if (dst.empty()) return std::size_t{0};
    if (source.spill) {
        const std::uint64_t remaining = source.total - source.served;
        const std::size_t n = static_cast<std::size_t>(
            std::min<std::uint64_t>(dst.size(), remaining));
        if (n == 0) return std::size_t{0};
        if (!state.spill_file) {
            return std::unexpected(ErrorState{Error::Io});
        }
        std::expected<void, ErrorState> read;
        if (source.spill_is_key) {
            read = state.spill_file->read_key_at(*source.spill,
                                                 source.served,
                                                 dst.subspan(0, n));
        } else {
            read = state.spill_file->read_value_at(*source.spill,
                                                   source.served,
                                                   dst.subspan(0, n));
        }
        if (!read) return std::unexpected(read.error());
        source.served += n;
        return n;
    }
    std::size_t copied = 0;
    if (source.served < source.head.size()) {
        const std::size_t n =
            std::min(dst.size(), source.head.size() -
                                     static_cast<std::size_t>(source.served));
        std::copy(source.head.begin() +
                      static_cast<std::ptrdiff_t>(source.served),
                  source.head.begin() +
                      static_cast<std::ptrdiff_t>(source.served + n),
                  dst.begin());
        source.served += n;
        copied += n;
        dst = dst.subspan(n);
        if (dst.empty()) return copied;
    }
    if (source.staged_value) {
        const std::vector<std::byte>& value =
            state.staged_writes[*source.staged_value].value;
        const std::size_t offset = static_cast<std::size_t>(source.served);
        const std::size_t n = std::min(dst.size(), value.size() - offset);
        std::copy(value.begin() + static_cast<std::ptrdiff_t>(offset),
                  value.begin() + static_cast<std::ptrdiff_t>(offset + n),
                  dst.begin());
        source.served += n;
        copied += n;
        return copied;
    }
    if (source.rest) {
        auto read = source.rest->read(dst);
        if (!read) return std::unexpected(read.error());
        source.served += read.value();
        copied += read.value();
    }
    return copied;
}

}  // namespace

// The abort procedure proper: the caller holds the
// terminal-transition claim (abort_transaction below, or
// Tx::commit for its internal abort).
std::expected<void, ErrorState> abort_transaction_impl(TxState& state) {
    std::expected<void, ErrorState> first_error = {};

    // An open stream is discarded as part of the abort
    // (design-mvcc/08 section 1.2): its state is marked closed
    // and its slot released before anything else, so no stream
    // call can observe the procedure half-run. A put stream's
    // chain is in created_chains and is freed by the ordinary
    // cleanup below (08 section 3.5).
    discard_open_stream(state);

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

    // Release the overflow chains this transaction created
    // (design-mvcc/06 section 5.3): the undo has removed or
    // de-converted every cell that referenced them, and this
    // transaction still holds all its key locks, so no other
    // writer can have adopted them. The release is DEFERRED,
    // not immediate: a conversion chain was referenced, until
    // the undo above de-converted it, by a committed version's
    // cell, and a reader may have copied its head PageID out
    // of that cell and still be streaming it under no latch —
    // its only pin is its liveness as an active transaction.
    // DbInner frees each chain once every transaction that was
    // active at this abort has ended (the deferred-free rule
    // of 06 section 5.3). The DETACHED chains are deliberately
    // not released here: the undo restored the representations
    // that reference them (and a detached chain whose creating
    // insert was itself undone is on created_chains already,
    // so it rides the same deferral).
    for (const PageId head : state.created_chains) {
        state.db->defer_chain_free(head);
    }
    state.created_chains.clear();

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
    // Pump the deferred chain frees (06 section 5.3): this
    // transaction's outcome is published and it is no longer
    // active, so deferrals whose only remaining witness was
    // this transaction — including, when no contemporary is
    // left, the ones recorded above — drain now.
    state.db->release_deferred_chain_frees();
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
    // The stream exclusions of design-mvcc/08 sections 1.2 and
    // 5.1, before staging or locking anything.
    if (auto excluded = check_stream_exclusion(state, key); !excluded) {
        return excluded;
    }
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
            if (entry.value_chain_head) {
                // A chain-resident staged entry (design-mvcc/08
                // section 2.4): the value is read from the chain
                // the stream wrote, as a spill-resident entry's
                // is read from its file.
                OverflowChains chains(*state.db);
                auto bytes = chains.read_chain(*entry.value_chain_head,
                                               entry.value_chain_length,
                                               kChainKindValue);
                if (!bytes) {
                    auto error =
                        fail_like<std::vector<std::byte>>(bytes);
                    auto aborted = abort_transaction(state);
                    (void)aborted;
                    return error;
                }
                auto hold = state.db->memory_budget().charge(
                    bytes.value().size());
                (void)hold;
                return std::move(bytes).value();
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
    // The stream exclusions, as in put (design-mvcc/08
    // sections 1.2 and 5.1).
    if (auto excluded = check_stream_exclusion(state, key); !excluded) {
        return excluded;
    }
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
    // Ending the transaction with a stream open (design-mvcc/08
    // section 1.2), ruled by what the stream carries: an open
    // PutStream is unfinished, which is abandonment — the
    // transaction aborts and commit reports TxAborted,
    // publishing nothing. An open read stream carries no
    // effects, so it is closed implicitly — here, before the
    // apply phase below, so a staged entry it is bound to is
    // never applied under it — and the commit proceeds.
    if (state.stream_slot.kind == TxState::StreamSlot::Kind::kPut) {
        auto aborted = abort_transaction(state);
        (void)aborted;
        return std::unexpected(ErrorState{Error::TxAborted});
    }
    if (state.stream_slot.kind != TxState::StreamSlot::Kind::kNone) {
        discard_open_stream(state);
    }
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
        // Pump the deferred chain frees (06 section 5.3): this
        // transaction has ended, so deferrals that were waiting
        // on it drain now.
        state.db->release_deferred_chain_frees();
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
    // A read-only transaction is exactly the witness deferred
    // chain frees wait on (06 section 5.3): pump them now that
    // it has ended.
    state.db->release_deferred_chain_frees();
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
// The streaming API (design-mvcc/08)
// ------------------------------------------------------------------

// The checks every stream open runs, in the order of 08
// section 1.2: the transaction is usable; the key argument is
// valid (the configured limit first, as in put — an oversized
// key is KeyTooLarge, an empty one InvalidArgument); the
// one-stream slot is empty. Each runs before any state
// changes, and the slot is claimed only when the open
// succeeds.
std::expected<void, ErrorState> check_stream_open(
    const TxState& state, std::string_view key) {
    if (key.size() > state.db->config().storage_max_key_bytes) {
        return std::unexpected(ErrorState{Error::KeyTooLarge});
    }
    if (auto valid = validate_key_arg(key, /*allow_empty=*/false);
        !valid) {
        return valid;
    }
    if (state.stream_slot.kind != TxState::StreamSlot::Kind::kNone) {
        return std::unexpected(ErrorState{Error::InvalidArgument});
    }
    return {};
}

std::expected<PutStream, ErrorState> Tx::stream_put(std::string_view key) {
    TxState& state = *state_;
    if (auto usable = check_usable(state); !usable) {
        return fail_like<PutStream>(usable);
    }
    if (auto open = check_stream_open(state, key); !open) {
        return fail_like<PutStream>(open);
    }
    // The exclusive key lock, waiting, in exactly put's order
    // (08 section 2.1: the lock precedes any tree operation,
    // and the slot is claimed only when the lock is granted
    // and the stream created). A transaction that already
    // holds the key's lock proceeds without waiting, as put
    // does.
    if (const LockResult lock = acquire_lock(state, key, LockMode::kExclusive);
        lock != LockResult::kGranted) {
        auto aborted = abort_transaction(state);
        (void)aborted;
        return std::unexpected(ErrorState{lock_failure_error(lock)});
    }
    // The FCW check at open (design-mvcc/09 section 2.5): the
    // lock is held from here to the transaction's terminal
    // transition, so the head read now still holds at finish —
    // the re-check inside apply_put there is a backstop that
    // cannot fire. Failing here costs one head read and no
    // chain pages, instead of discovering the conflict after
    // the whole value has streamed.
    {
        Tree tree(*state.db);
        auto head = tree.head_state(key);
        if (!head) {
            auto error = fail_like<PutStream>(head);
            auto aborted = abort_transaction(state);
            (void)aborted;
            return error;
        }
        if (auto conflict =
                check_write_conflict(state, head.value(), /*put=*/true);
            !conflict) {
            auto aborted = abort_transaction(state);
            (void)aborted;
            return std::unexpected(conflict.error());
        }
    }
    auto stream_state = std::make_unique<PutStreamState>();
    stream_state->tx = &state;
    stream_state->key = std::string(key);
    stream_state->charge =
        state.db->memory_budget().charge(kPutStreamChargeBytes);
    state.stream_slot.kind = TxState::StreamSlot::Kind::kPut;
    state.stream_slot.key = stream_state->key;
    state.stream_slot.owner = stream_state.get();
    return PutStream(inner_, std::move(stream_state));
}

PutStream::PutStream(std::shared_ptr<DbInner> inner,
                     std::unique_ptr<PutStreamState> state)
    : inner_(std::move(inner)), state_(std::move(state)) {}

PutStream::PutStream(PutStream&& other) noexcept = default;

PutStream& PutStream::operator=(PutStream&& other) noexcept {
    if (this != &other) {
        // Move-assigning over an unfinished stream is its
        // abandonment (08 section 1.2), exactly as destroying
        // it is.
        if (state_) abandon_unfinished(*state_);
        inner_ = std::move(other.inner_);
        state_ = std::move(other.state_);
    }
    return *this;
}

PutStream::~PutStream() {
    if (state_) abandon_unfinished(*state_);
}

std::expected<void, ErrorState> PutStream::write(
    std::span<const std::byte> chunk) {
    if (!state_ || !state_->open) {
        return std::unexpected(ErrorState{Error::TxNotActive});
    }
    PutStreamState& stream = *state_;
    TxState& state = *stream.tx;
    if (state.phase != TxState::Phase::kActive) {
        return std::unexpected(ErrorState{Error::TxNotActive});
    }
    if (chunk.empty()) return {};
    // The length limit is enforced on the running total (08
    // section 2.3): the write that would cross it accepts none
    // of its bytes and — a mid-stream error — aborts the
    // transaction (08 section 2.5).
    if (stream.total + chunk.size() >
        state.db->config().storage_max_value_bytes) {
        auto aborted = abort_transaction(state);
        (void)aborted;
        return std::unexpected(ErrorState{Error::ValueTooLarge});
    }
    // The bytes a write call passes through are a transient
    // operation copy, charged while the call runs (08 section
    // 6.1).
    auto hold = state.db->memory_budget().charge(chunk.size());
    (void)hold;
    auto written = stream_write_bytes(stream, chunk);
    if (!written) {
        auto aborted = abort_transaction(state);
        (void)aborted;
        return written;
    }
    return {};
}

std::expected<void, ErrorState> PutStream::finish() {
    if (!state_ || !state_->open) {
        return std::unexpected(ErrorState{Error::TxNotActive});
    }
    PutStreamState& stream = *state_;
    TxState& state = *stream.tx;
    if (state.phase != TxState::Phase::kActive) {
        return std::unexpected(ErrorState{Error::TxNotActive});
    }
    // The chain's tail page is published first (08 section
    // 2.4): the chain is complete before anything references
    // it, in 06 section 3.3's order.
    PageId chain_head = 0;
    if (stream.writer) {
        CaptureSink sink(state, stream.sink_entry,
                         CaptureSink::Mode::kUpdate, /*undo_target=*/0);
        auto finished = stream.writer->finish(sink);
        // Registration follows the attempt, success or
        // failure (as in stream_write_bytes): a finish that
        // allocated the tail page and then failed to publish
        // it has still created the chain's last page, and the
        // abort below can only free what created_chains names.
        if (!stream.chain_registered &&
            stream.writer->head() != kNoPage) {
            state.created_chains.push_back(stream.writer->head());
            stream.chain_registered = true;
        }
        if (!finished) {
            auto aborted = abort_transaction(state);
            (void)aborted;
            return fail_like<void>(finished);
        }
        chain_head = finished.value();
    }
    // Installation is put's second half (08 section 2.4): the
    // staged entry is created at this point in the operation
    // order, and applies now — unless an earlier unapplied
    // entry for the key defers it to commit (the staged entry
    // then carries the streamed value chain-resident, and the
    // commit path installs it in operation order).
    const std::span<const std::byte> inline_bytes = stream.prefix;
    auto staged = stage_streamed(state, stream.key, inline_bytes,
                                 chain_head, stream.total);
    if (!staged) {
        auto aborted = abort_transaction(state);
        (void)aborted;
        return fail_like<void>(staged);
    }
    TxState::StagedWrite& entry = state.staged_writes[staged.value()];
    if (!entry.deferred) {
        PutPayload payload;
        payload.value_size = stream.total;
        if (chain_head != 0) {
            payload.value_chain = chain_head;
        } else {
            payload.memory = inline_bytes;
        }
        if (entry.key_ref) payload.key_spill = &*entry.key_ref;
        auto applied = apply_put(state, stream.key, payload);
        if (!applied) {
            auto aborted = abort_transaction(state);
            (void)aborted;
            return applied;
        }
        entry.applied = true;
        entry.value.clear();
        entry.value_charge.reset();
        entry.value_chain_head.reset();
        entry.value_chain_length = 0;
    }
    // A successful finish spends the stream and releases the
    // slot; a failed one aborted the transaction above (and
    // the abort discarded the stream).
    stream.open = false;
    release_stream_slot(state, &stream);
    return {};
}

std::uint64_t PutStream::bytes_written() const {
    return state_ ? state_->total : 0;
}

std::expected<GetStream, ErrorState> Tx::stream_get(std::string_view key) {
    TxState& state = *state_;
    if (auto usable = check_usable(state); !usable) {
        return fail_like<GetStream>(usable);
    }
    if (auto open = check_stream_open(state, key); !open) {
        return fail_like<GetStream>(open);
    }
    DbInner& inner = *state.db;
    auto stream_state = std::make_unique<GetStreamState>();
    stream_state->tx = &state;
    // Resolution, exactly as get performs it (08 section
    // 4.1): the transaction's own staged writes first, and
    // only when no unapplied staged entry decides the key,
    // the snapshot walk. The resolution is made here, at
    // open, and never revisited.
    auto latest = find_latest_staged(state, key);
    if (!latest) {
        auto aborted = abort_transaction(state);
        (void)aborted;
        return fail_like<GetStream>(latest);
    }
    bool bound = false;
    if (latest.value()) {
        TxState::StagedWrite& entry =
            state.staged_writes[latest.value().value()];
        if (!entry.applied) {
            if (entry.kind == TxState::StagedWrite::Kind::kDelete) {
                return std::unexpected(ErrorState{Error::NotFound});
            }
            if (entry.value_chain_head) {
                stream_state->source = GetStreamState::Source::kChain;
                stream_state->reader.emplace(inner,
                                             *entry.value_chain_head,
                                             entry.value_chain_length,
                                             kChainKindValue);
                stream_state->size = entry.value_chain_length;
            } else if (entry.value_ref) {
                stream_state->source = GetStreamState::Source::kSpill;
                stream_state->spill_ref = *entry.value_ref;
                stream_state->size = entry.value_ref->value_length;
            } else {
                stream_state->source =
                    GetStreamState::Source::kStagedBytes;
                stream_state->staged_index = latest.value().value();
                stream_state->size = entry.value.size();
            }
            bound = true;
        }
    }
    if (!bound) {
        VersionStore store(inner);
        auto resolved = store.resolve(state.id, state.snapshot, key);
        if (!resolved) {
            auto aborted = abort_transaction(state);
            (void)aborted;
            return fail_like<GetStream>(resolved);
        }
        if (!resolved.value()) {
            return std::unexpected(ErrorState{Error::NotFound});
        }
        const ValueData& visible = resolved.value().value();
        stream_state->size = visible.total_length;
        if (visible.chain_head == 0) {
            stream_state->source = GetStreamState::Source::kBytes;
            stream_state->bytes = visible.stored;
        } else {
            stream_state->source = GetStreamState::Source::kChain;
            stream_state->reader.emplace(inner, visible.chain_head,
                                         visible.total_length,
                                         kChainKindValue);
        }
    }
    stream_state->charge =
        inner.memory_budget().charge(kReadStreamChargeBytes);
    state.stream_slot.kind = TxState::StreamSlot::Kind::kGet;
    state.stream_slot.owner = stream_state.get();
    return GetStream(inner_, std::move(stream_state));
}

GetStream::GetStream(std::shared_ptr<DbInner> inner,
                     std::unique_ptr<GetStreamState> state)
    : inner_(std::move(inner)), state_(std::move(state)) {}

GetStream::GetStream(GetStream&& other) noexcept = default;

GetStream& GetStream::operator=(GetStream&& other) noexcept {
    if (this != &other) {
        // Move-assigning over an open read stream closes the
        // overwritten one first, silently (08 section 1.2).
        close();
        inner_ = std::move(other.inner_);
        state_ = std::move(other.state_);
    }
    return *this;
}

GetStream::~GetStream() { close(); }

std::uint64_t GetStream::size() const {
    return state_ ? state_->size : 0;
}

std::expected<std::size_t, ErrorState> GetStream::read(
    std::span<std::byte> dst) {
    if (!state_ || !state_->open) {
        return std::unexpected(ErrorState{Error::TxNotActive});
    }
    GetStreamState& stream = *state_;
    TxState& state = *stream.tx;
    if (state.phase != TxState::Phase::kActive) {
        return std::unexpected(ErrorState{Error::TxNotActive});
    }
    if (dst.empty()) return std::size_t{0};
    // The bytes pass through the call: a transient operation
    // copy, charged while it runs (08 section 6.1).
    auto hold = state.db->memory_budget().charge(dst.size());
    (void)hold;
    switch (stream.source) {
        case GetStreamState::Source::kBytes:
        case GetStreamState::Source::kStagedBytes: {
            const std::vector<std::byte>& bytes =
                stream.source == GetStreamState::Source::kBytes
                    ? stream.bytes
                    : state.staged_writes[stream.staged_index].value;
            const std::size_t n = std::min(
                dst.size(), bytes.size() -
                                static_cast<std::size_t>(stream.served));
            std::copy(
                bytes.begin() +
                    static_cast<std::ptrdiff_t>(stream.served),
                bytes.begin() +
                    static_cast<std::ptrdiff_t>(stream.served + n),
                dst.begin());
            stream.served += n;
            return n;
        }
        case GetStreamState::Source::kSpill: {
            const std::uint64_t remaining = stream.size - stream.served;
            const std::size_t n = static_cast<std::size_t>(
                std::min<std::uint64_t>(dst.size(), remaining));
            if (n == 0) return std::size_t{0};
            if (!state.spill_file) {
                auto aborted = abort_transaction(state);
                (void)aborted;
                return std::unexpected(ErrorState{Error::Io});
            }
            auto read = state.spill_file->read_value_at(
                stream.spill_ref, stream.served, dst.subspan(0, n));
            if (!read) {
                auto aborted = abort_transaction(state);
                (void)aborted;
                return std::unexpected(read.error());
            }
            stream.served += n;
            return n;
        }
        case GetStreamState::Source::kChain: {
            auto read = stream.reader->read(dst);
            if (!read) {
                // A storage-class failure from read aborts the
                // transaction (08 sections 2.5 and 4.4).
                auto aborted = abort_transaction(state);
                (void)aborted;
                return std::unexpected(read.error());
            }
            stream.served += read.value();
            return read.value();
        }
    }
    return std::size_t{0};
}

void GetStream::close() {
    if (!state_ || !state_->open) return;
    state_->open = false;
    release_stream_slot(*state_->tx, state_.get());
}

std::expected<ScanStream, ErrorState> Tx::stream_scan_range(
    std::string_view start, std::string_view end) {
    TxState& state = *state_;
    if (auto usable = check_usable(state); !usable) {
        return fail_like<ScanStream>(usable);
    }
    DbInner& inner = *state.db;
    // The bounds follow scan_range's conventions exactly (08
    // section 1.3), plus the configured limit the design names
    // for the stream opens: an oversized bound is KeyTooLarge.
    if (start.size() > inner.config().storage_max_key_bytes ||
        end.size() > inner.config().storage_max_key_bytes) {
        return std::unexpected(ErrorState{Error::KeyTooLarge});
    }
    if (auto valid = validate_key_arg(start, /*allow_empty=*/true);
        !valid) {
        return fail_like<ScanStream>(valid);
    }
    if (auto valid = validate_key_arg(end, /*allow_empty=*/true);
        !valid) {
        return fail_like<ScanStream>(valid);
    }
    if (state.stream_slot.kind != TxState::StreamSlot::Kind::kNone) {
        return std::unexpected(ErrorState{Error::InvalidArgument});
    }
    // The frozen overlay (08 section 5.1): the latest
    // unapplied staged entry per key, restricted to the
    // range, as of this moment. A failure building it is a
    // storage error in an operation that has already begun
    // resolving state, and aborts — as a failed overlay
    // inside scan_range does.
    auto latest = latest_unapplied_indices(state);
    if (!latest) {
        auto aborted = abort_transaction(state);
        (void)aborted;
        return fail_like<ScanStream>(latest);
    }
    std::vector<ScanStreamState::OverlayEntry> overlay;
    for (const std::size_t index : latest.value()) {
        TxState::StagedWrite& entry = state.staged_writes[index];
        bool in_range = false;
        if (entry.key_ref) {
            bool low_ok = start.empty();
            bool high_ok = end.empty();
            if (!low_ok) {
                auto cmp = state.spill_file->key_compare(*entry.key_ref,
                                                         start);
                if (!cmp) {
                    auto aborted = abort_transaction(state);
                    (void)aborted;
                    return std::unexpected(cmp.error());
                }
                low_ok = cmp.value() >= 0;
            }
            if (!high_ok) {
                auto cmp = state.spill_file->key_compare(*entry.key_ref,
                                                         end);
                if (!cmp) {
                    auto aborted = abort_transaction(state);
                    (void)aborted;
                    return std::unexpected(cmp.error());
                }
                high_ok = cmp.value() < 0;
            }
            in_range = low_ok && high_ok;
        } else {
            in_range = (start.empty() || entry.key >= start) &&
                       (end.empty() || entry.key < end);
        }
        if (!in_range) continue;
        // The entry joins the frozen overlay with its key
        // materialised this once (08 section 5.1): the scan
        // merge consults the key on every round the entry
        // survives, and a spill-resident key is never re-read
        // per round. A failure here is a storage error while
        // building the frozen overlay, and aborts — as a
        // failed overlay inside scan_range does.
        auto key = staged_key_materialise(state, entry);
        if (!key) {
            auto aborted = abort_transaction(state);
            (void)aborted;
            return std::unexpected(key.error());
        }
        overlay.push_back(ScanStreamState::OverlayEntry{
            std::move(key).value(), index});
    }
    std::sort(overlay.begin(), overlay.end(),
              [](const ScanStreamState::OverlayEntry& a,
                 const ScanStreamState::OverlayEntry& b) {
                  return a.key < b.key;
              });
    auto stream_state = std::make_unique<ScanStreamState>();
    stream_state->tx = &state;
    stream_state->start = std::string(start);
    stream_state->end = std::string(end);
    stream_state->overlay = std::move(overlay);
    // The operation ticket is held for the stream's whole
    // life (08 section 5.1).
    stream_state->ticket = inner.begin_op_ticket();
    stream_state->charge =
        inner.memory_budget().charge(kReadStreamChargeBytes);
    state.stream_slot.kind = TxState::StreamSlot::Kind::kScan;
    state.stream_slot.scan_start = stream_state->start;
    state.stream_slot.scan_end = stream_state->end;
    state.stream_slot.owner = stream_state.get();
    return ScanStream(inner_, std::move(stream_state));
}

ScanStream::ScanStream(std::shared_ptr<DbInner> inner,
                       std::unique_ptr<ScanStreamState> state)
    : inner_(std::move(inner)), state_(std::move(state)) {}

ScanStream::ScanStream(ScanStream&& other) noexcept = default;

ScanStream& ScanStream::operator=(ScanStream&& other) noexcept {
    if (this != &other) {
        // Move-assigning over an open scan stream closes the
        // overwritten one first, silently (08 section 1.2).
        close();
        inner_ = std::move(other.inner_);
        state_ = std::move(other.state_);
    }
    return *this;
}

ScanStream::~ScanStream() { close(); }

std::expected<bool, ErrorState> ScanStream::next() {
    if (!state_ || !state_->open) {
        return std::unexpected(ErrorState{Error::TxNotActive});
    }
    ScanStreamState& stream = *state_;
    TxState& state = *stream.tx;
    if (state.phase != TxState::Phase::kActive) {
        return std::unexpected(ErrorState{Error::TxNotActive});
    }
    if (stream.finished) return false;
    stream.has_current = false;
    // The search floor for this call: the cursor key (the
    // first call seeks from the range start instead). The
    // merge of 08 section 5.1 runs over two sorted streams —
    // the tree walk and the frozen overlay — picking the
    // smaller candidate key each round; an overlay entry
    // decides its key against the tree's (a Put replaces, a
    // Delete hides), and a Delete with no entry to position
    // on simply raises the floor past its key.
    std::string floor;
    bool exclude_floor = false;
    if (stream.cursor.has) {
        auto key = scan_cursor_key(state, stream.cursor);
        if (!key) {
            auto aborted = abort_transaction(state);
            (void)aborted;
            return std::unexpected(key.error());
        }
        floor = std::move(key).value();
        exclude_floor = true;
    } else {
        floor = stream.start;
    }
    VersionStore store(*state.db);
    for (;;) {
        // The next overlay candidate: the frozen overlay is
        // key-sorted (built at open, each key materialised
        // once there), and its cursor advances monotonically —
        // past every entry the floor has passed, and past each
        // entry this call consumes — so the candidate is
        // simply the entry at the cursor. (On the first call
        // the floor is the range start and every overlay key
        // is at or past it, by the open's range filter.)
        while (stream.overlay_cursor < stream.overlay.size()) {
            const std::string& key =
                stream.overlay[stream.overlay_cursor].key;
            if (exclude_floor ? key <= floor : key < floor) {
                ++stream.overlay_cursor;
                continue;
            }
            break;
        }
        std::optional<std::size_t> overlay_index;
        std::string overlay_key;
        if (stream.overlay_cursor < stream.overlay.size()) {
            overlay_index =
                stream.overlay[stream.overlay_cursor].index;
            overlay_key = stream.overlay[stream.overlay_cursor].key;
        }
        auto hit = store.scan_first_visible(state.id, state.snapshot,
                                            floor, exclude_floor,
                                            stream.end);
        if (!hit) {
            auto aborted = abort_transaction(state);
            (void)aborted;
            return std::unexpected(hit.error());
        }
        const bool have_tree = hit.value().has_value();
        if (!overlay_index && !have_tree) {
            stream.finished = true;
            return false;
        }
        if (have_tree && (!overlay_index ||
                          hit.value()->key < overlay_key)) {
            auto positioned = scan_position_on_tree(
                state, stream, std::move(hit).value().value());
            if (!positioned) {
                auto aborted = abort_transaction(state);
                (void)aborted;
                return std::unexpected(positioned.error());
            }
            return true;
        }
        // The overlay decides this key (it is the smaller
        // candidate, or it ties the tree's). The entry is
        // consumed either way: a Delete raises the floor past
        // its key and the merge continues; a Put positions
        // the stream on it.
        TxState::StagedWrite& entry =
            state.staged_writes[overlay_index.value()];
        ++stream.overlay_cursor;
        if (entry.kind == TxState::StagedWrite::Kind::kDelete) {
            floor = overlay_key;
            exclude_floor = true;
            continue;
        }
        scan_position_on_overlay(state, stream, overlay_index.value());
        return true;
    }
}

std::expected<std::uint64_t, ErrorState> ScanStream::key_size() {
    if (!state_ || !state_->open) {
        return std::unexpected(ErrorState{Error::TxNotActive});
    }
    if (!state_->has_current) {
        return std::unexpected(ErrorState{Error::InvalidArgument});
    }
    return state_->key_source.total;
}

std::expected<std::uint64_t, ErrorState> ScanStream::value_size() {
    if (!state_ || !state_->open) {
        return std::unexpected(ErrorState{Error::TxNotActive});
    }
    if (!state_->has_current) {
        return std::unexpected(ErrorState{Error::InvalidArgument});
    }
    return state_->value_source.total;
}

std::expected<std::size_t, ErrorState> ScanStream::read_key(
    std::span<std::byte> dst) {
    if (!state_ || !state_->open) {
        return std::unexpected(ErrorState{Error::TxNotActive});
    }
    ScanStreamState& stream = *state_;
    TxState& state = *stream.tx;
    if (state.phase != TxState::Phase::kActive) {
        return std::unexpected(ErrorState{Error::TxNotActive});
    }
    if (!stream.has_current) {
        return std::unexpected(ErrorState{Error::InvalidArgument});
    }
    auto served = scan_serve(state, stream.key_source, dst);
    if (!served) {
        auto aborted = abort_transaction(state);
        (void)aborted;
        return std::unexpected(served.error());
    }
    return served.value();
}

std::expected<std::size_t, ErrorState> ScanStream::read_value(
    std::span<std::byte> dst) {
    if (!state_ || !state_->open) {
        return std::unexpected(ErrorState{Error::TxNotActive});
    }
    ScanStreamState& stream = *state_;
    TxState& state = *stream.tx;
    if (state.phase != TxState::Phase::kActive) {
        return std::unexpected(ErrorState{Error::TxNotActive});
    }
    if (!stream.has_current) {
        return std::unexpected(ErrorState{Error::InvalidArgument});
    }
    auto served = scan_serve(state, stream.value_source, dst);
    if (!served) {
        auto aborted = abort_transaction(state);
        (void)aborted;
        return std::unexpected(served.error());
    }
    return served.value();
}

void ScanStream::close() {
    if (!state_ || !state_->open) return;
    state_->open = false;
    state_->ticket = DbInner::OpTicket{};
    release_stream_slot(*state_->tx, state_.get());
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
