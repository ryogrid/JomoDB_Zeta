#pragma once

// The stream states behind the public stream handles
// (design-mvcc/08): one per open stream, owned by the stream
// object through std::unique_ptr (mirroring Tx's ownership of
// TxState), borrowing the transaction's TxState — the tie of
// 08 section 1.2: the transaction must outlive its streams,
// and every stream method checks the transaction's phase
// before touching the borrowed state. The transaction layer
// (tx.cpp) implements the stream operations over these
// structs; TxState's one-stream slot points back at the live
// state through its `owner` so the terminal transitions can
// discard or close a stream without the stream object.

#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <vector>

#include "core/db_inner.hpp"
#include "core/tx_state.hpp"
#include "tree/overflow_chain.hpp"

namespace jomodb {

// A put stream's state (08 section 2): the assembly is the
// inline prefix buffer while the value might still land
// inline, and a ChainWriter once the total crosses
// kValueInlineMax — the two bounded buffers and the running
// total are all the transaction retains, never the value
// (08 section 6.1).
struct PutStreamState {
    TxState* tx = nullptr;  // borrowed; see the file comment
    std::string key;
    // True while the stream holds the transaction's stream
    // slot and has not finished. The terminal transitions
    // clear it (through the slot's owner) when they discard
    // the stream; every method consults it first.
    bool open = true;
    // The first kValueInlineMax bytes, accumulated while the
    // value can still be stored inline; they become the
    // chain's first payload bytes when the writer is created.
    std::vector<std::byte> prefix;
    // The incremental chain writer, created by the write that
    // takes the total past kValueInlineMax.
    std::unique_ptr<ChainWriter> writer;
    // The writer's head is in the transaction's
    // created_chains (registered at its first page, 08
    // section 3.3).
    bool chain_registered = false;
    std::uint64_t total = 0;  // bytes accepted by write()
    // The capture sink the stream publishes through is built
    // per call over this scratch entry: the publications are
    // the transaction's records (chained through TxState's
    // last_lsn by the sink), but they belong to no write-set
    // entry — installation at finish() pushes the real one.
    TxState::WriteEntry sink_entry;
    // The fixed stream-state charge of 07 section 2 (the
    // prefix and assembly buffers, as bookkeeping).
    MemoryCharge charge;
};

// A get stream's state (08 section 4): the binding made at
// open — one of the visible value's four homes — plus the
// forward cursor. Nothing is pinned and no latch is held
// between calls; the transaction's own liveness is the pin
// (08 section 4.3).
struct GetStreamState {
    TxState* tx = nullptr;  // borrowed; see the file comment
    bool open = true;
    std::uint64_t size = 0;    // the bound value's total length
    std::uint64_t served = 0;  // bytes served so far

    enum class Source { kBytes, kStagedBytes, kSpill, kChain };
    Source source = Source::kBytes;
    // kBytes: the value's bytes, copied out at open (an inline
    // value — a cell's or a batch record's stored bytes).
    std::vector<std::byte> bytes;
    // kStagedBytes: the unapplied staged entry whose memory
    // copy is served in place (08 section 4.1). The index is
    // stable for the stream's life: staged entries are never
    // erased except a just-staged delete discarding itself
    // (always the last entry), and the bound entry applies
    // only on the commit path, which closes read streams
    // before its apply phase.
    std::size_t staged_index = 0;
    // kSpill: the staged entry's spill record, served by
    // sequential pread at increasing offsets.
    SpillReference spill_ref;
    // kChain: the value's overflow chain, served through the
    // streaming strict reader (a committed version's chain,
    // or a chain-resident staged entry's).
    std::optional<ChainReader> reader;
    // The fixed stream-state charge of 07 section 2.
    MemoryCharge charge;
};

// One byte-string source of a scan entry — its key or its
// value (08 section 5.2) — served sequentially from wherever
// the string lives, never assembled whole: held head bytes
// (the whole string when short, or a chained key's stored
// prefix), an optional remainder chain behind them, a spill
// record read by pread, or a staged entry's memory copy.
struct ScanByteSource {
    std::uint64_t total = 0;
    std::uint64_t served = 0;
    std::vector<std::byte> head;
    std::optional<ChainReader> rest;  // remainder after `head`
    std::optional<SpillReference> spill;
    bool spill_is_key = false;  // the record's key, not its value
    // A staged entry whose memory-resident value is served in
    // place (values only; a staged key is copied into `head`
    // or served through its spill record).
    std::optional<std::size_t> staged_value;
};

// A scan stream's state (08 section 5): the bounds, the
// operation ticket held for the stream's whole life, the
// frozen overlay set, the cursor (a key, never a page), and
// the current entry's two byte sources.
struct ScanStreamState {
    TxState* tx = nullptr;  // borrowed; see the file comment
    bool open = true;
    bool finished = false;  // next() has returned false
    std::string start;      // the bounds as given (empty =
    std::string end;        // unbounded, as in scan_range)
    // The operation ticket of 01 section 5.1, held from open
    // until close: the stream's per-entry resolution enters
    // the version-batch walk across its whole life, and batch
    // pages are epoch-protected, not snapshot-protected.
    DbInner::OpTicket ticket;
    // The frozen overlay (08 section 5.1): the latest
    // unapplied entry per in-range key, as of open. In-range
    // writes are refused while the stream lives, and an
    // unapplied entry applies only on the commit path — which
    // closes the stream first — so the set and its payloads
    // are stable for the stream's life. The entries are held
    // in key order with each key materialised exactly once,
    // at open (a spill-resident key is read whole that once,
    // never again), and the cursor below advances
    // monotonically through them: next() never re-scans or
    // re-materialises the set (08 sections 5.1 and 5.2).
    struct OverlayEntry {
        std::string key;
        std::size_t index = 0;  // into TxState::staged_writes
    };
    std::vector<OverlayEntry> overlay;  // sorted by key
    std::size_t overlay_cursor = 0;     // first unconsumed entry

    // The cursor: the last returned entry's key, in whichever
    // form that key already has (08 section 5.1) — its bytes
    // when they are memory-resident, a key descriptor when
    // the key is chained, or the staged entry's spill
    // reference when the key is spill-resident. Exactly one
    // form is engaged when `has` is true: `spill` set, else
    // `chain_head != 0` (descriptor), else `bytes`.
    struct Locator {
        bool has = false;
        std::vector<std::byte> bytes;
        std::vector<std::byte> prefix;  // descriptor form
        std::uint64_t total_length = 0;
        PageId chain_head = 0;
        std::optional<SpillReference> spill;
    };
    Locator cursor;

    bool has_current = false;
    ScanByteSource key_source;
    ScanByteSource value_source;
    // The fixed stream-state charge of 07 section 2.
    MemoryCharge charge;
};

}  // namespace jomodb
