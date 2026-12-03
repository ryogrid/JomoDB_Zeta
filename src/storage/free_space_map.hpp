#pragma once

// Free space map (design-mvcc/05-vacuum-and-fsm.md): one entry
// per page of the DB file, tracking the page's kind, its state,
// and — for tree pages — the exact free and garbage byte counts
// vacuum targets by. The FSM is a hint structure (05 section 1):
// no correctness-critical path follows it to find data, and its
// free list is the only part a wrong entry could make unsafe, so
// allocation claims a page out of the free set atomically with
// handing it out (section 5.5), and open re-derives every state
// by a reachability walk before the map is trusted (section 7).
//
// Persistence is the checkpoint's business (05 section 7, 03
// section 2.6): the checkpoint serialises this map's entry array
// as chunked FsmSnapshot records, and the meta page names the
// chunk set's first LSN. This file owns the in-memory map, the
// entry computation from a page image, the chunk splitting and
// the chunk-set completeness validation; the thin LogReader
// driver at the bottom is the one place the map touches the log.
//
// The map lives in DbInner next to the buffer pool (05 section
// 2). One mutex guards it; every operation is a short in-memory
// update or lookup, and no method here does I/O or takes another
// component's lock while holding it — figures are computed from
// a page image the caller already holds, then published.

#include <cstddef>
#include <cstdint>
#include <functional>
#include <mutex>
#include <optional>
#include <set>
#include <vector>

#include "jomodb/jomodb.hpp"
#include "storage/page.hpp"

namespace jomodb {

class LogReader;

// A page's role, read from its header whenever the entry is
// recomputed (05 section 2). The numeric values are the page
// type bytes of the page layer (storage/page.hpp), which is
// also what the FsmSnapshot wire form carries (03 section 2.6:
// the codec carries kind/state as bytes whose values the FSM
// owns — this enum is that ownership).
enum class FsmKind : std::uint8_t {
    kNone = 0,         // no information (slots 0/1, untouched pages)
    kTreeLeaf = 1,     // PageType::kLeaf
    kTreeInternal = 2, // PageType::kInternal
    kOverflow = 3,     // PageType::kOverflow
};

// A page's lifecycle state (05 section 2). The numeric values
// are this map's own and are what the FsmSnapshot wire form
// carries for the state byte.
enum class FsmState : std::uint8_t {
    kNone = 0,        // no information
    kInTree = 1,      // tree page, linked, has live entries
    kEmpty = 2,       // tree leaf, linked, zero live entries
    kInUse = 3,       // overflow page, member of a retained chain
    kFree = 4,        // unlinked / detached, reusable
    kQuarantined = 5, // unlinked tree page, not yet reusable (05 5.3)
};

// One page's FSM entry (05 section 2): the two byte figures are
// exact for tree pages (a uint16_t holds any figure of a 4 KiB
// page); an overflow page's figures are page-granular — free
// bytes always 0 (a chain's tail bytes are private to the
// chain), garbage bytes 0 while the chain is retained and the
// full page size once the whole chain is collectable.
struct FsmEntry {
    std::uint16_t free_bytes = 0;
    std::uint16_t garbage_bytes = 0;
    FsmKind kind = FsmKind::kNone;
    FsmState state = FsmState::kNone;

    bool operator==(const FsmEntry&) const = default;
};

// How one transaction ID resolves for the garbage computation:
// the same answers DbInner's status table gives (01 section
// 4.3), restated here so this storage-layer component does not
// depend on the core layer. kUnknown is the recovered-page
// case: no entry, read as committed at sequence 0.
struct FsmTxResolution {
    enum class Outcome { kActive, kCommitted, kAborted, kUnknown };
    Outcome outcome = Outcome::kUnknown;
    std::uint64_t commit_sequence = 0;  // valid when kCommitted
};
using FsmStatusResolver = std::function<FsmTxResolution(TxId)>;

// Computes a tree page's FSM entry from its image (05 section
// 3's recompute-don't-delta rule): kind from the header, state
// InTree — or Empty for a leaf with no live entry — and the
// exact figures of section 2:
//
//   freeBytes    = free_space() + holes, where holes are the
//                  content span's non-live bytes (the bytes an
//                  insert could use after compaction);
//   garbageBytes = holes + the byte cost (content + slot) of
//                  every collectable cell: dead versions whose
//                  surviving successor committed at or below
//                  `horizon`, collectable tombstones, and
//                  aborted versions (05 section 4's rules, with
//                  creators/deleters resolved through
//                  `resolver`). A version created by a still
//                  active transaction is never garbage, and it
//                  shields every older version of its key: its
//                  fate is not final, so theirs cannot be
//                  judged either.
//
// Precondition: `image` is a tree page (leaf or internal). For
// an internal page the garbage figure is the holes alone —
// separators are not versioned (05 section 2).
FsmEntry compute_tree_page_entry(const PageImage& image,
                                 const FsmStatusResolver& resolver,
                                 std::uint64_t horizon);

// The in-memory free space map: a vector of entries indexed by
// PageID (slots 0 and 1 are the meta copies and stay kNone),
// plus ordered sets of the Free and Quarantined page IDs as
// accelerators (05 section 2 — the vector's state field is
// authoritative; the sets are rebuilt from it on install).
class FreeSpaceMap {
  public:
    // Sizes the entry array to `page_count` blank entries.
    void reset(std::uint64_t page_count);
    // Replaces the whole array (a loaded snapshot, or the
    // open-time correction's rebuilt array) and rebuilds the
    // accelerator sets from it.
    void install(std::vector<FsmEntry> entries);

    std::uint64_t page_count() const;
    std::optional<FsmEntry> entry(PageId id) const;
    // A copy of the whole array, index = PageID: the
    // checkpoint's snapshot source.
    std::vector<FsmEntry> entries() const;

    // Stores a full entry, growing the array if `id` is past
    // its current end (allocation grows the map with the file).
    void set_entry(PageId id, const FsmEntry& entry);
    // Sets only kind and state, preserving the figures of an
    // existing entry (a fresh entry starts at 0/0): the update
    // for events that change a page's role without touching its
    // content accounting — chain registration, recovery's
    // publication bookkeeping.
    void note_kind_state(PageId id, FsmKind kind, FsmState state);
    // Sets only the garbage figure of an existing entry,
    // preserving kind, state and free bytes: the overflow
    // refresh of 05 section 3 — an overflow page's garbageBytes
    // (0 while its chain is retained, the full page size once
    // the chain is collectable) is the one figure that is not
    // image-derived, and vacuum, evaluating the referencing
    // version, is its only writer. A page with no entry is
    // left alone (a chain page is registered at creation, so
    // a missing entry is not a state this refresh creates).
    void set_garbage_bytes(PageId id, std::uint16_t garbage_bytes);
    // Marks a page Free (05 sections 5.3/5.5): figures zeroed,
    // kind preserved — an unrecorded page is taken to be an
    // overflow page, matching the page-kind bookkeeping's
    // long-standing convention (chain freeing is the caller).
    // Idempotent.
    void mark_free(PageId id);
    // Restores a claimed page to Free (the allocator's rollback
    // when the extension half of a batch allocation fails after
    // pages were claimed — in practice the allocator extends
    // first and claims second, so this is the belt to that
    // brace).
    void release_claim(PageId id);

    bool has_free() const;
    std::size_t free_page_count() const;
    // Claims the lowest Free PageID for reuse (05 section 5.5):
    // the page leaves the free set and its entry takes
    // `claim_state` with zeroed figures in the same critical
    // section, so no second allocation can hand it out. The
    // kind stays whatever it was — the publication that follows
    // the allocation recomputes the full entry from the image.
    std::optional<PageId> take_free(FsmState claim_state);

    // The fragmentation trigger's numerator (05 section 6):
    // the sum of garbageBytes over all entries. Overflow pages
    // count at their full page size once collectable, per
    // section 2, so one dead multi-gigabyte version can trip
    // the trigger on its own.
    std::uint64_t total_garbage_bytes() const;

  private:
    void rebuild_sets_locked();
    void note_state_locked(PageId id, FsmState state);

    mutable std::mutex mutex_;
    std::vector<FsmEntry> entries_;       // index = PageID
    std::set<PageId> free_;               // state == kFree
    std::set<PageId> quarantined_;        // state == kQuarantined
};

// ------------------------------------------------------------------
// Snapshot chunking (03 section 2.6, 05 section 7)
// ------------------------------------------------------------------

// How many entries one FsmSnapshot chunk carries for a WAL of
// the given segment size: the chunk record (envelope + chunk
// header + 6 bytes per entry) must stay well inside one
// segment — a record larger than the segment is rejected by
// the log manager — so a chunk targets half a segment, capped
// at 4096 entries (24 KiB of entries) to keep records modest
// at the default 16 MiB segment size.
std::size_t fsm_snapshot_entries_per_chunk(std::uint64_t segment_size);

// One chunk of a snapshot as plain data: the entries for the
// contiguous PageID range starting at first_page_id.
struct FsmChunkData {
    PageId first_page_id = 0;
    std::vector<FsmEntry> entries;
};

// Splits the entry array's range [first_page, entries.size())
// into chunks of at most `entries_per_chunk` entries. An empty
// range still yields exactly one (empty) chunk, so a snapshot
// set always has chunk_count >= 1 as the codec requires.
std::vector<FsmChunkData> split_fsm_snapshot(
    const std::vector<FsmEntry>& entries, PageId first_page,
    std::size_t entries_per_chunk);

// One chunk as decoded from the log, in the completeness
// rule's terms (03 section 2.6).
struct FsmChunkView {
    std::uint32_t chunk_index = 0;
    std::uint32_t chunk_count = 0;
    bool final_chunk = false;
    PageId first_page_id = 0;
    std::vector<FsmEntry> entries;
};

// Validates a decoded chunk set against the completeness rule
// of 03 section 2.6 and assembles the entry array it carries
// (index = PageID, sized to the covered range's end): chunk
// indices must run 0..count-1 in order with a consistent
// count, the final marker must sit exactly on the last chunk,
// ranges must be contiguous starting at kFirstTreePageId, and
// no chunk but a sole chunk may be empty. Any shortfall returns
// std::nullopt — the snapshot is unusable and the caller falls
// back to the rebuild (05 section 7). Coverage is anchored at
// the set's own extent: the array ends where the chunks end,
// and pages allocated after the snapshot was taken simply have
// no entry (the open-time correction derives them).
std::optional<std::vector<FsmEntry>> assemble_fsm_snapshot(
    const std::vector<FsmChunkView>& chunks);

// Reads the chunk set whose first chunk sits at
// `first_chunk_lsn` from `reader` and assembles it. Returns
// std::nullopt on ANY shortfall — torn or truncated chunks, a
// first record that is not a chunk, a set that ends early, a
// coverage beyond `page_count` (the meta page's, which the set
// must not exceed) — because a snapshot is an optimisation and
// every failure of it is a performance event, never a
// correctness one (03 section 2.6). The records are expected
// to be consecutive in the stream; the scan stops at the
// first record that is not an FsmSnapshot chunk (in a
// well-formed log, the checkpoint's EndCheckpoint).
std::optional<std::vector<FsmEntry>> load_fsm_snapshot(
    const LogReader& reader, Lsn first_chunk_lsn,
    std::uint64_t page_count);

}  // namespace jomodb
