#pragma once

// TxState: the internal per-transaction state behind the public
// Tx handle (06-transactions-and-locking.md section 1). Owned by
// the Tx object via std::unique_ptr (its address is stable across
// Tx moves, which is what the DbInner registry of live
// transactions points at). All of the transaction machinery —
// operation protocol, abort procedure, commit — lives in tx.cpp
// and operates on this struct.

#include <atomic>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

#include "jomodb/jomodb.hpp"
#include "storage/page.hpp"
#include "tx/memory_budget.hpp"
#include "tx/spill_file.hpp"

namespace jomodb {

struct DbInner;

struct TxState {
    enum class Phase { kActive, kCommitted, kAborted };

    DbInner* db = nullptr;  // non-owning; the Tx handle's
                            // shared_ptr<DbInner> keeps it alive
    TxId id = 0;
    Phase phase = Phase::kActive;

    // The terminal-transition claim (design-mvcc/02 section
    // 5.3's shutdown hazard): abort_transaction can be entered
    // for the same state from two threads at once — the owner
    // thread unwinding out of an interrupted lock wait, and
    // DbInner's shutdown/close abort pass — and the procedure
    // mutates shared per-transaction state (the write set, the
    // staged write set, the lock list), so it must run exactly
    // once. The first caller claims it here; a later caller
    // waits on terminal_done for the claim owner to finish and
    // then returns, rather than running the procedure twice.
    std::atomic<bool> abort_claimed{false};
    // Set when a terminal transition (abort, or a commit path
    // that finished the transaction) has fully run: releases
    // any abort_transaction caller waiting on the claim above.
    std::atomic<bool> terminal_done{false};

    // The MVCC snapshot sequence S(T) (design-mvcc/01 sections
    // 2 and 4.2): the commit sequence at Db::begin, fixed for
    // the transaction's life. Get/ScanRange resolve every key's
    // version chain against it; writes ignore it (they act on
    // the latest state under the key lock, 01 section 5.3).
    std::uint64_t snapshot = 0;

    // One entry per Put/Delete that modified a page, in operation
    // order. What rollback must do with the entry is fixed by
    // `kind` — the version-level inverse of the forward operation
    // (design-mvcc/01 sections 4.3 rule 2 and 5.3):
    //
    //   kInsertVersion — the operation inserted a new version
    //     cell (creator = this transaction). Undo removes that
    //     cell, exposing the previous head again. `before` is
    //     unused (nullopt).
    //   kOverwriteOwn — the operation rewrote this transaction's
    //     own live version in place. Undo rewrites the cell's
    //     value back to `before` (the representation the cell
    //     held).
    //   kDeleteMark — the operation set the head version's
    //     deleter field to this transaction. Undo clears the
    //     mark. `before` holds the marked version's value
    //     representation, informational only.
    //   kConvertValue — the operation converted ANOTHER
    //     transaction's head version from its inline value
    //     representation to a chained one (design-mvcc/06
    //     section 3.4's conversion, the side effect of inserting
    //     a newer version over an inline head). Undo rewrites
    //     the cell named by `target_creator` back to `before`
    //     (its inline representation). The entry is pushed
    //     BEFORE the kInsertVersion entry of the same Put, so
    //     reverse-order undo removes the new version first and
    //     converts back second — the order 06 section 5.4
    //     prescribes.
    //
    // `before` is a value REPRESENTATION (design-mvcc/06
    // section 3.1: stored bytes plus chain head), not just
    // bytes: undoing an overwrite or a conversion must restore
    // the cell's chain head too, and the chain it names must
    // still exist at undo time — which is why the chains an
    // operation detaches are freed only at commit / after the
    // abort's undo completes (see detached_chains below).
    //
    // Entries are processed in reverse order, so when an entry's
    // undo runs, every later operation on the same key has
    // already been undone and the chain head is exactly the cell
    // the entry's operation left behind. The undo itself is
    // applied through the tree with CLR logging (the WAL-side
    // mechanism of 03 section 2.6 / 04 section 6.2): the CLR
    // that compensates the entry's data update carries
    // undoNextLSN = first_lsn. `split` records whether the
    // forward operation performed a split (a nested top action
    // the abort procedure closes with a dummy CLR): the tree's
    // sink knows at write time — it is told structural changes
    // and page creations separately — so the fact is recorded
    // here rather than re-derived later by walking the chain
    // back.
    struct WriteEntry {
        enum class Kind {
            kInsertVersion,
            kOverwriteOwn,
            kDeleteMark,
            kConvertValue,
        };
        Kind kind = Kind::kInsertVersion;
        std::string key;
        std::optional<ValueData> before;
        TxId target_creator = 0;  // kConvertValue: the converted cell
        Lsn first_lsn = 0;  // chain head before the operation
        Lsn last_lsn = 0;   // the operation's last forward record
        bool split = false;  // the operation split a page
    };
    std::vector<WriteEntry> write_set;

    // The number of Update WAL records this transaction has
    // appended (design-mvcc/02 section 5.1, victim criterion 1:
    // "fewest Update records written"). Counted at the append
    // site in tx.cpp's CaptureSink — NOT derived from the
    // write set, which counts operations, not records: one
    // operation can append several Update records (a split
    // touches several pages), a conversion-plus-insert Put is
    // two write-set entries, and a delete mark is an entry
    // whose record count depends on the pages it touched.
    // Atomic: the lock manager's victim selection reads it
    // through DbInner's provider from another thread while the
    // owning thread appends.
    std::atomic<std::uint64_t> update_record_count{0};

    // Overflow chains this transaction created (design-mvcc/06
    // sections 5.3 and 5.4): the heads of the key chains, value
    // chains and conversion chains its operations wrote, in
    // creation order. On abort they are released after the undo
    // completes (the undo may still read them — a conversion's
    // undo restores the inline representation, after which the
    // conversion chain is unreferenced) — released, not freed:
    // DbInner's deferred-free rule (06 section 5.3) frees each
    // one only once every transaction that was active at the
    // abort has ended, because a reader may hold a conversion
    // chain's address under no latch. On commit they stay: the
    // committed cells reference them.
    std::vector<PageId> created_chains;
    // Overflow chains this transaction's operations detached
    // from their cells (the superseded value chain of an
    // in-place overwrite). They are freed at commit (after
    // publication) or after an abort's undo completes — never
    // earlier: until then, a rollback may still restore the
    // representation that references them.
    std::vector<PageId> detached_chains;

    // The keys for which this transaction inserted a version
    // cell, in operation order (design-mvcc/01 section 4.2): the
    // created-version list exists so commit/abort bookkeeping
    // and vacuum can find the transaction's versions without
    // scanning pages. (The write set above is the rollback
    // mechanism; this list is the census.)
    std::vector<std::string> created_versions;

    // Keys this transaction holds locks on, in acquisition order,
    // each at most once (re-requests do not duplicate the entry).
    // Release-all iterates this list (06 section 2.4).
    std::vector<std::string> lock_keys;

    // LSN of this transaction's most recent WAL record (0 = none
    // yet): the prev-LSN chain head for the next record the
    // transaction appends (Update, CLR, Commit, Abort, End).
    Lsn last_lsn = 0;

    // ---- Staged write set and memory accounting
    // (design-mvcc/07) ----------------------------------------
    // One entry per Put/Delete, in operation order (07 section
    // 4). This is the STAGING record of the operation — where
    // its key and payload live until they are applied — distinct
    // from `write_set` above, which is the rollback record of
    // the operations that DID apply (their version-level
    // inverses). A memory-staged entry is applied during the
    // Put/Delete call and then releases its value charge (its
    // bytes now live in pages and the WAL, which are not
    // charged); a spill-staged entry is NOT applied during the
    // call — it applies at commit, in operation order — and once
    // a key has an unapplied entry, every later entry for that
    // key defers too (07 sections 4 and 5.3, the contagion
    // rule). Own reads resolve through the latest entry (07
    // section 7.2).
    struct StagedWrite {
        enum class Kind { kPut, kDelete };
        Kind kind = Kind::kPut;
        // The retained key: `key` holds it when memory-resident;
        // `key_ref` names its spill record when spilled (the
        // entry then keeps no second copy — 07 invariant 2).
        std::string key;
        std::optional<SpillReference> key_ref;
        // For a Put, the payload: `value` when memory-resident,
        // `value_ref` when spilled. Resident whole or spilled
        // whole, never split (07 invariant 3). Cleared when the
        // entry applies (the bytes then live in pages/WAL).
        std::vector<std::byte> value;
        std::optional<SpillReference> value_ref;
        // The third payload home (design-mvcc/08 section 2.4):
        // chain-resident. A stream_put whose finish() deferred
        // behind an earlier unapplied entry leaves its value in
        // the overflow chain the stream already wrote; the entry
        // names that chain (head + total length) instead of
        // staged bytes or a spill reference. Mutually exclusive
        // with `value` / `value_ref` as the payload's home. The
        // chain is in the transaction's created_chains (the
        // stream registered it at its first page), so an abort
        // before commit frees it by the ordinary rule, and
        // commit-time application installs the cell naming it
        // directly — no re-read, no second chain. Cleared when
        // the entry applies, like the other homes.
        std::optional<PageId> value_chain_head;
        std::uint64_t value_chain_length = 0;  // with value_chain_head
        // FNV-1a hash of the key bytes: the overlay index's
        // bucket key. The index stores no key bytes itself, so a
        // spilled key is retained exactly once (in its file).
        std::uint64_t key_hash = 0;
        bool applied = false;  // the tree has seen this entry
        // Application is deferred to commit: the entry is
        // spill-staged, or an earlier entry for the same key is
        // unapplied and the contagion rule (07 section 4)
        // defers this one too.
        bool deferred = false;
        // RAII charges (07 section 3.2): the entry's descriptor
        // (a fixed bookkeeping amount), its resident key bytes,
        // and its resident value bytes. Releasing happens by
        // reset()/destruction — value_charge is reset when the
        // entry applies, the rest when the staged set is cleared
        // at the terminal transition.
        MemoryCharge descriptor_charge;
        MemoryCharge key_charge;
        MemoryCharge value_charge;
    };
    std::vector<StagedWrite> staged_writes;
    // The overlay index of 07 section 7.2: key hash -> the
    // staged_writes indices with that hash, in operation order.
    // The latest entry for a key is the last index in its bucket
    // whose key actually equals the query (hash collisions are
    // verified by comparison, against the staged copy or the
    // spill record). Reads never walk a key's earlier entries.
    std::unordered_map<std::uint64_t, std::vector<std::size_t>>
        staged_index;
    // This transaction's spill file, created lazily at its first
    // spill (07 section 6.1). Unlinked at the terminal
    // transition; a commit that fails midway leaves it for the
    // open-time cleanup (07 section 7.3).
    std::optional<SpillFile> spill_file;
    // The fixed per-transaction bookkeeping charge (07 section
    // 2): taken at Begin, released at the terminal transition
    // (or by destruction for a transaction that never began
    // cleanly).
    MemoryCharge bookkeeping_charge;

    // ---- The one-stream slot (design-mvcc/08 section 1.2)
    // --------------------------------------------------------
    // At most one stream is open on a transaction at any
    // moment — any kind, any key. The slot records the open
    // stream's kind and what the transaction layer's own checks
    // need without the stream object: a put stream's key (the
    // same-key exclusion for put/delete_) and a scan stream's
    // range bounds (the in-range write refusal of 08 section
    // 5.1). `owner` points at the stream's state object (a
    // PutStreamState / GetStreamState / ScanStreamState of
    // core/stream_state.hpp): the terminal transitions use it
    // to discard the stream (abort, rollback) or close it
    // (commit with a read stream open) without the stream
    // object's cooperation. Claimed only when an open succeeds;
    // released by finish()/close()/destruction, or by the
    // discard at the terminal transition.
    struct StreamSlot {
        enum class Kind { kNone, kPut, kGet, kScan };
        Kind kind = Kind::kNone;
        std::string key;         // kPut: the stream's key
        std::string scan_start;  // kScan: the bounds as given
        std::string scan_end;    // (empty = unbounded, as in scan_range)
        void* owner = nullptr;   // the stream state object
    };
    StreamSlot stream_slot;
};

// The abort procedure (06 section 3, in ARIES form): append the
// Abort record, undo the write set in reverse order — each
// entry's version-level inverse applied through the tree with
// CLR logging, split closures written as dummy CLRs — append the
// End record, publish the aborted outcome (design-mvcc/01
// section 4.3 rule 2: only after the undo has run), release all
// locks, and mark the state aborted. Used by explicit rollback,
// by every forced abort, by ~Tx, and by DbInner's
// force-roll-back / shutdown abort pass. Returns the first error
// encountered (rollback itself is best-effort: the transaction
// is released regardless, and recovery finishes any incomplete
// undo from the WAL — 06 section 4).
std::expected<void, ErrorState> abort_transaction(TxState& state);

}  // namespace jomodb
