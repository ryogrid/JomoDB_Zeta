/-
Free space map — port of `src/storage/free_space_map.hpp` /
`src/storage/free_space_map.cpp` (design-mvcc/05-vacuum-and-fsm.md):
one entry per page of the DB file, tracking the page's kind, its
state, and — for tree pages — the exact free and garbage byte
counts vacuum targets by. The FSM is a hint structure (05 section
1): no correctness-critical path follows it to find data, and its
free list is the only part a wrong entry could make unsafe, so
allocation claims a page out of the free set atomically with
handing it out (section 5.5), and open re-derives every state by a
reachability walk before the map is trusted (section 7 — the walk
itself is DbInner's `rebuild_fsm`, Phase 9; this module owns the
map it installs into).

Persistence is the checkpoint's business (05 section 7, 03
section 2.6): the checkpoint serialises this map's entry array as
chunked FsmSnapshot records, and the meta page names the chunk
set's first LSN. This module owns the in-memory map, the entry
computation from a page image, the chunk splitting and the
chunk-set completeness validation. The one piece of the C++ file
not ported here is `load_fsm_snapshot`, the thin LogReader driver
that reads a chunk set back out of the log: the log layer
(`LogRecord` / `LogManager`) lands in Phase 4 and the loader with
it (see PORTING.md). The byte-to-enum validation the loader
applies to wire entries is ported here as `FsmKind.ofByte?` /
`FsmState.ofByte?`.

Lean notes: the C++ map is a class behind one mutex, every
operation a short in-memory update; here the state sits in an
`IO.Ref` behind a `Std.BaseMutex`, as in the buffer pool, and
every operation is a short locked IO action — no method does
I/O while holding the mutex, exactly as in the C++. The entry
array is authoritative; the Free / Quarantined `Std.TreeSet`s
are accelerators rebuilt from it on install, as in the C++.
-/
import Std.Sync
import Std.Data.TreeSet
import JomoDB.Page
import JomoDB.MetaPage

namespace JomoDB

/-- A page's role, read from its header whenever the entry is
recomputed (05 section 2). The numeric values are the page type
bytes of the page layer (`Page.lean`), which is also what the
FsmSnapshot wire form carries (03 section 2.6: the codec carries
kind/state as bytes whose values the FSM owns — this enum is
that ownership). C++ `FsmKind`. -/
inductive FsmKind where
  | none        -- no information (slots 0/1, untouched pages)
  | treeLeaf    -- PageType.leaf
  | treeInternal -- PageType.internal
  | overflow    -- PageType.overflow
  deriving DecidableEq, Repr, Inhabited

namespace FsmKind

def toByte : FsmKind → UInt8
  | .none => 0
  | .treeLeaf => 1
  | .treeInternal => 2
  | .overflow => 3

/-- The loader's wire validation (03 section 2.6): a kind byte
outside this enum is not a snapshot this build wrote, and the
set is unusable. (The fallthrough is spelled `Option.none`:
inside this namespace a bare `none` would resolve to the
constructor above.) -/
def ofByte? : UInt8 → Option FsmKind
  | 0 => some .none
  | 1 => some .treeLeaf
  | 2 => some .treeInternal
  | 3 => some .overflow
  | _ => Option.none

end FsmKind

/-- A page's lifecycle state (05 section 2). The numeric values
are this map's own and are what the FsmSnapshot wire form
carries for the state byte. C++ `FsmState`. -/
inductive FsmState where
  | none        -- no information
  | inTree      -- tree page, linked, has live entries
  | empty       -- tree leaf, linked, zero live entries
  | inUse       -- overflow page, member of a retained chain
  | free        -- unlinked / detached, reusable
  | quarantined -- unlinked tree page, not yet reusable (05 5.3)
  deriving DecidableEq, Repr, Inhabited

namespace FsmState

def toByte : FsmState → UInt8
  | .none => 0
  | .inTree => 1
  | .empty => 2
  | .inUse => 3
  | .free => 4
  | .quarantined => 5

/-- The loader's wire validation, as `FsmKind.ofByte?`. -/
def ofByte? : UInt8 → Option FsmState
  | 0 => some .none
  | 1 => some .inTree
  | 2 => some .empty
  | 3 => some .inUse
  | 4 => some .free
  | 5 => some .quarantined
  | _ => Option.none

end FsmState

/-- One page's FSM entry (05 section 2): the two byte figures
are exact for tree pages (a `UInt16` holds any figure of a
4 KiB page); an overflow page's figures are page-granular —
free bytes always 0 (a chain's tail bytes are private to the
chain), garbage bytes 0 while the chain is retained and the
full page size once the whole chain is collectable. C++
`FsmEntry`. -/
structure FsmEntry where
  freeBytes : UInt16 := 0
  garbageBytes : UInt16 := 0
  kind : FsmKind := .none
  state : FsmState := .none
  deriving DecidableEq, Repr, Inhabited

/-- How one transaction ID resolves (the C++
`FsmTxResolution::Outcome`): the same answers DbInner's status
table gives (01 section 4.3). `unknown` is the recovered-page
case: no entry, read as committed at sequence 0. -/
inductive FsmTxOutcome where
  | active
  | committed
  | aborted
  | unknown
  deriving DecidableEq, Repr, Inhabited

/-- C++ `FsmTxResolution`. -/
structure FsmTxResolution where
  outcome : FsmTxOutcome := .unknown
  /-- Valid when the outcome is `committed`. -/
  commitSequence : UInt64 := 0
  deriving DecidableEq, Repr, Inhabited

/-- C++ `FsmStatusResolver`: restated here so this storage-layer
component does not depend on the core layer. -/
abbrev FsmStatusResolver := TxId → FsmTxResolution

/-- The commit sequence a resolution contributes: a committed
transaction's own, and 0 for the unknown case (01 section 4.3's
committed-at-0 reading). Callers handle active and aborted
before consulting this. -/
private def resolutionCsn (r : FsmTxResolution) : UInt64 :=
  if r.outcome == .committed then r.commitSequence else 0

private def resolutionCommitted (r : FsmTxResolution) : Bool :=
  r.outcome == .committed || r.outcome == .unknown

/-- Two leaf cells carry the same key when their key descriptors
agree in full: total length, chain head, and the stored bytes
(the whole key when there is no chain, the shared prefix when
there is — and a chain head is unique to its key, so the triple
is exact in both cases, 06 section 3.1). -/
private def sameKey (a b : TreePage.LeafCell) : Bool :=
  a.keyLength == b.keyLength && a.keyChainHead == b.keyChainHead &&
    a.key == b.key

/-- Computes a tree page's FSM entry from its image (05 section
3's recompute-don't-delta rule): kind from the header, state
`inTree` — or `empty` for a leaf with no live entry — and the
exact figures of section 2:

  freeBytes    = free_space + holes, where holes are the
                 content span's non-live bytes (the bytes an
                 insert could use after compaction);
  garbageBytes = holes + the byte cost (content + slot) of
                 every collectable cell: dead versions whose
                 surviving successor committed at or below
                 `horizon`, collectable tombstones, and aborted
                 versions (05 section 4's rules, with creators /
                 deleters resolved through `resolver`). A
                 version created by a still active transaction
                 is never garbage, and it shields every older
                 version of its key: its fate is not final, so
                 theirs cannot be judged either.

Precondition: `image` is a tree page (leaf or internal). For an
internal page the garbage figure is 0 — separators are not
versioned (05 section 2), and hole bytes in an internal page
could never be reclaimed by vacuum, so they are not counted as
garbage (they still count toward freeBytes). C++
`compute_tree_page_entry`. -/
def computeTreePageEntry (image : PageImage)
    (resolver : FsmStatusResolver) (horizon : UInt64) : FsmEntry :=
  Id.run do
    -- The bytes an insert could use after compaction (05
    -- section 2): the free gap plus the holes — the content
    -- span's non-live bytes. The two sum to (page size - slots
    -- end - live bytes), the post-compaction gap exactly.
    let contentSpan := kPageSize - TreePage.contentStart image
    let live := TreePage.liveContentBytes image
    let holes := contentSpan - live
    let freeBytes := TreePage.freeSpace image + holes
    if TreePage.type image == .internal then
      return { freeBytes := freeBytes.toUInt16, garbageBytes := 0,
               kind := .treeInternal, state := .inTree }
    -- Leaf garbage beyond the holes: the collectable cells of
    -- 05 section 4, judged group by group. A key's version
    -- cells are consecutive slots, newest first (01 section
    -- 3.1); within a group the walk tracks the newest SURVIVING
    -- version's commit sequence — a version survives unless its
    -- creator aborted — because a non-newest version is dead
    -- exactly when its surviving successor committed at or
    -- below the horizon (rule 1).
    let mut garbage := holes
    let mut anyLiveEntry := false
    let cells := TreePage.cellCount image
    let mut slot := 0
    while slot < cells do
      -- One key's group: slots [slot, groupEnd).
      let first := TreePage.leafCell image slot
      let mut groupEnd := slot + 1
      while groupEnd < cells &&
          sameKey (TreePage.leafCell image groupEnd) first do
        groupEnd := groupEnd + 1
      let mut haveSuccessor := false
      let mut successorCsn : UInt64 := 0
      for i in [slot:groupEnd] do
        let cell := TreePage.leafCell image i
        let cost := (TreePage.cellContent image i).size + kSlotSize
        let creator := resolver cell.creator
        match creator.outcome with
        | .aborted =>
          -- Rule 3: never visible to anyone, collectable as
          -- soon as the outcome is published. It does not
          -- survive, so it is no version's successor.
          garbage := garbage + cost
        | .active =>
          -- Never collectable itself (its fate is not final),
          -- and it shields every older version of the key
          -- behind an unbounded successor sequence.
          haveSuccessor := true
          successorCsn := ~~~0
          anyLiveEntry := true
        | _ =>
          let csn := resolutionCsn creator
          if !haveSuccessor then
            -- The newest surviving version: garbage only as a
            -- collectable tombstone (rule 2) — a deleter that
            -- resolved committed at or below the horizon. An
            -- active or aborted deleter leaves the version
            -- standing.
            let mut tombstone := false
            if cell.deleter != 0 then
              let deleter := resolver cell.deleter
              if resolutionCommitted deleter &&
                  resolutionCsn deleter <= horizon then
                tombstone := true
            if tombstone then
              garbage := garbage + cost
            else
              anyLiveEntry := true
          else if successorCsn <= horizon then
            garbage := garbage + cost  -- rule 1: a dead version
          haveSuccessor := true
          successorCsn := csn
      slot := groupEnd
    return { freeBytes := freeBytes.toUInt16,
             garbageBytes := garbage.toUInt16,
             kind := .treeLeaf,
             state := if anyLiveEntry then .inTree else .empty }

/-- The map's mutex-held state: the entry array (index =
PageID; slots 0 and 1 are the meta copies and stay `none`), plus
ordered sets of the Free and Quarantined page IDs as
accelerators (05 section 2 — the array's state field is
authoritative; the sets are rebuilt from it on install). -/
structure FsmMapState where
  entries : Array FsmEntry := #[]
  free : Std.TreeSet PageId := ∅
  quarantined : Std.TreeSet PageId := ∅
  deriving Inhabited

/-- The in-memory free space map (C++ `FreeSpaceMap`). -/
structure FreeSpaceMap where
  mutex : Std.BaseMutex
  state : IO.Ref FsmMapState

namespace FreeSpaceMap

/-- An empty map (no pages). The C++ class is default-constructed
empty and sized by `reset` / `install`. -/
def new : IO FreeSpaceMap := do
  return { mutex := ← Std.BaseMutex.new, state := ← IO.mkRef {} }

/-- Runs `k` under the map mutex (the C++ `std::lock_guard`
scopes). -/
def withLock (fsm : FreeSpaceMap) (k : IO α) : IO α := do
  fsm.mutex.lock
  try k finally fsm.mutex.unlock

/-- Rebuilds the accelerator sets from the entry array (C++
`rebuild_sets_locked`). -/
private def rebuildSets (entries : Array FsmEntry) : FsmMapState :=
  Id.run do
    let mut free : Std.TreeSet PageId := ∅
    let mut quarantined : Std.TreeSet PageId := ∅
    for i in [0:entries.size] do
      let id : PageId := i.toUInt64
      if entries[i]!.state == .free then free := free.insert id
      if entries[i]!.state == .quarantined then
        quarantined := quarantined.insert id
    return { entries, free, quarantined }

/-- Moves `id` between the accelerator sets to match `state`
(C++ `note_state_locked`). -/
private def noteState (st : FsmMapState) (id : PageId)
    (state : FsmState) : FsmMapState :=
  let st := { st with free := st.free.erase id,
                      quarantined := st.quarantined.erase id }
  match state with
  | .free => { st with free := st.free.insert id }
  | .quarantined => { st with quarantined := st.quarantined.insert id }
  | _ => st

/-- Grows the entry array with blank entries so that `id` is a
valid index (allocation grows the map with the file). -/
private def growTo (entries : Array FsmEntry) (id : PageId) :
    Array FsmEntry :=
  if id.toNat < entries.size then entries
  else entries ++
    Array.replicate (id.toNat + 1 - entries.size) default

/-- Sizes the entry array to `pageCount` blank entries. -/
def reset (fsm : FreeSpaceMap) (pageCount : UInt64) : IO Unit :=
  fsm.withLock do
    fsm.state.set (rebuildSets (Array.replicate pageCount.toNat {}))

/-- Replaces the whole array (a loaded snapshot, or the
open-time correction's rebuilt array) and rebuilds the
accelerator sets from it. -/
def install (fsm : FreeSpaceMap) (entries : Array FsmEntry) :
    IO Unit :=
  fsm.withLock do
    fsm.state.set (rebuildSets entries)

def pageCount (fsm : FreeSpaceMap) : IO UInt64 :=
  fsm.withLock do
    return (← fsm.state.get).entries.size.toUInt64

/-- The entry for `id`, or `none` when `id` is past the array's
end. -/
def entry (fsm : FreeSpaceMap) (id : PageId) :
    IO (Option FsmEntry) :=
  fsm.withLock do
    let st ← fsm.state.get
    return st.entries[id.toNat]?

/-- A copy of the whole array, index = PageID: the checkpoint's
snapshot source. -/
def entries (fsm : FreeSpaceMap) : IO (Array FsmEntry) :=
  fsm.withLock do
    return (← fsm.state.get).entries

/-- Stores a full entry, growing the array if `id` is past its
current end. -/
def setEntry (fsm : FreeSpaceMap) (id : PageId) (e : FsmEntry) :
    IO Unit :=
  fsm.withLock do
    let st ← fsm.state.get
    let entries := growTo st.entries id
    let entries := entries.set! id.toNat e
    fsm.state.set (noteState { st with entries } id e.state)

/-- Sets only kind and state, preserving the figures of an
existing entry (a fresh entry starts at 0/0): the update for
events that change a page's role without touching its content
accounting — chain registration, recovery's publication
bookkeeping. -/
def noteKindState (fsm : FreeSpaceMap) (id : PageId)
    (kind : FsmKind) (state : FsmState) : IO Unit :=
  fsm.withLock do
    let st ← fsm.state.get
    let entries := growTo st.entries id
    let e := entries[id.toNat]!
    let entries := entries.set! id.toNat { e with kind, state }
    fsm.state.set (noteState { st with entries } id state)

/-- Sets only the garbage figure of an existing entry,
preserving kind, state and free bytes: the overflow refresh of
05 section 3 — an overflow page's garbageBytes (0 while its
chain is retained, the full page size once the chain is
collectable) is the one figure that is not image-derived, and
vacuum, evaluating the referencing version, is its only writer.
A page with no entry is left alone (a chain page is registered
at creation, so a missing entry is not a state this refresh
creates). -/
def setGarbageBytes (fsm : FreeSpaceMap) (id : PageId)
    (garbageBytes : UInt16) : IO Unit :=
  fsm.withLock do
    let st ← fsm.state.get
    if id.toNat < st.entries.size then
      let e := st.entries[id.toNat]!
      fsm.state.set
        { st with entries :=
            st.entries.set! id.toNat { e with garbageBytes } }

/-- Marks a page Free (05 sections 5.3/5.5): figures zeroed,
kind preserved — an unrecorded page is taken to be an overflow
page, matching the page-kind bookkeeping's long-standing
convention (chain freeing is the caller's). Idempotent. -/
def markFree (fsm : FreeSpaceMap) (id : PageId) : IO Unit :=
  fsm.withLock do
    let st ← fsm.state.get
    let entries := growTo st.entries id
    let e := entries[id.toNat]!
    let kind := if e.kind == .none then .overflow else e.kind
    let entries := entries.set! id.toNat
      { freeBytes := 0, garbageBytes := 0, kind, state := .free }
    fsm.state.set (noteState { st with entries } id .free)

/-- Restores a claimed page to Free (the allocator's rollback
when the extension half of a batch allocation fails after pages
were claimed — in practice the allocator extends first and
claims second, so this is the belt to that brace). -/
def releaseClaim (fsm : FreeSpaceMap) (id : PageId) : IO Unit :=
  fsm.markFree id

def hasFree (fsm : FreeSpaceMap) : IO Bool :=
  fsm.withLock do
    return !(← fsm.state.get).free.isEmpty

def freePageCount (fsm : FreeSpaceMap) : IO Nat :=
  fsm.withLock do
    return (← fsm.state.get).free.size

/-- Claims the lowest Free PageID for reuse (05 section 5.5):
the page leaves the free set and its entry takes `claimState`
with zeroed figures in the same critical section, so no second
allocation can hand it out. The kind stays whatever it was —
the publication that follows the allocation recomputes the
full entry from the image. -/
def takeFree (fsm : FreeSpaceMap) (claimState : FsmState) :
    IO (Option PageId) :=
  fsm.withLock do
    let st ← fsm.state.get
    match st.free.min? with
    | none => return none
    | some id =>
      let e := st.entries[id.toNat]!
      let entries := st.entries.set! id.toNat
        { e with
          freeBytes := 0
          garbageBytes := 0
          state := claimState }
      fsm.state.set (noteState { st with entries } id claimState)
      return some id

/-- The fragmentation trigger's numerator (05 section 6): the
sum of garbageBytes over all entries. Overflow pages count at
their full page size once collectable, per section 2, so one
dead multi-gigabyte version can trip the trigger on its own. -/
def totalGarbageBytes (fsm : FreeSpaceMap) : IO UInt64 :=
  fsm.withLock do
    let st ← fsm.state.get
    return st.entries.foldl
      (fun acc e => acc + e.garbageBytes.toUInt64) 0

end FreeSpaceMap

-- ------------------------------------------------------------------
-- Snapshot chunking (03 section 2.6, 05 section 7)
-- ------------------------------------------------------------------

/-- The wire size of one snapshot entry (C++
`kFsmSnapshotEntrySize` in `src/wal/log_record.hpp`: two
`UInt16` figures plus the kind and state bytes). -/
def kFsmSnapshotEntrySize : Nat := 6

/-- How many entries one FsmSnapshot chunk carries for a WAL of
the given segment size: the chunk record (envelope + chunk
header + 6 bytes per entry) must stay well inside one segment —
a record larger than the segment is rejected by the log
manager — so a chunk targets half a segment, capped at 4096
entries (24 KiB of entries) to keep records modest at the
default 16 MiB segment size. -/
def fsmSnapshotEntriesPerChunk (segmentSize : UInt64) : Nat :=
  -- Envelope + chunk header + CRC stay under 64 bytes; the
  -- entries get the rest of the half-segment budget.
  let budget : UInt64 :=
    if segmentSize / 2 > 64 then segmentSize / 2 - 64 else 0
  let bySize := (budget / kFsmSnapshotEntrySize.toUInt64).toNat
  min (max bySize 1) 4096

/-- One chunk of a snapshot as plain data: the entries for the
contiguous PageID range starting at `firstPageId`. C++
`FsmChunkData`. -/
structure FsmChunkData where
  firstPageId : PageId := 0
  entries : Array FsmEntry := #[]
  deriving DecidableEq, Repr, Inhabited

/-- Splits the entry array's range [firstPage, entries.size)
into chunks of at most `entriesPerChunk` entries. An empty
range still yields exactly one (empty) chunk, so a snapshot set
always has chunk_count >= 1 as the codec requires. C++
`split_fsm_snapshot`. -/
def splitFsmSnapshot (entries : Array FsmEntry) (firstPage : PageId)
    (entriesPerChunk : Nat) : Array FsmChunkData := Id.run do
  let per := if entriesPerChunk == 0 then 1 else entriesPerChunk
  let total :=
    if entries.size > firstPage.toNat then
      entries.size - firstPage.toNat
    else 0
  if total == 0 then
    return #[{ firstPageId := firstPage, entries := #[] }]
  let mut chunks : Array FsmChunkData := #[]
  let mut offset := 0
  while offset < total do
    let count := min per (total - offset)
    chunks := chunks.push
      { firstPageId := (firstPage.toNat + offset).toUInt64,
        entries := entries.extract (firstPage.toNat + offset)
          (firstPage.toNat + offset + count) }
    offset := offset + per
  return chunks

/-- One chunk as decoded from the log, in the completeness
rule's terms (03 section 2.6). C++ `FsmChunkView`. -/
structure FsmChunkView where
  chunkIndex : UInt32 := 0
  chunkCount : UInt32 := 0
  finalChunk : Bool := false
  firstPageId : PageId := 0
  entries : Array FsmEntry := #[]
  deriving DecidableEq, Repr, Inhabited

/-- Validates a decoded chunk set against the completeness rule
of 03 section 2.6 and assembles the entry array it carries
(index = PageID, sized to the covered range's end): chunk
indices must run 0..count-1 in order with a consistent count,
the final marker must sit exactly on the last chunk, ranges
must be contiguous starting at `kFirstTreePageId`, and no chunk
but a sole chunk may be empty. Any shortfall returns `none` —
the snapshot is unusable and the caller falls back to the
rebuild (05 section 7). Coverage is anchored at the set's own
extent: the array ends where the chunks end, and pages
allocated after the snapshot was taken simply have no entry
(the open-time correction derives them). C++
`assemble_fsm_snapshot`. -/
def assembleFsmSnapshot (chunks : Array FsmChunkView) :
    Option (Array FsmEntry) := Id.run do
  if chunks.isEmpty then return none
  let count := chunks[0]!.chunkCount
  if count == 0 || count.toNat != chunks.size then return none
  let mut entries : Array FsmEntry := #[]
  let mut expectedFirst : PageId := kFirstTreePageId
  for i in [0:chunks.size] do
    let chunk := chunks[i]!
    if chunk.chunkIndex != i.toUInt32 then return none
    if chunk.chunkCount != count then return none
    if chunk.finalChunk != (i + 1 == chunks.size) then return none
    if chunk.firstPageId != expectedFirst then return none
    if chunk.entries.isEmpty && chunks.size != 1 then return none
    if entries.size < expectedFirst.toNat then
      entries := entries ++
        Array.replicate (expectedFirst.toNat - entries.size) default
    entries := entries ++ chunk.entries
    expectedFirst := expectedFirst + chunk.entries.size.toUInt64
  return some entries

end JomoDB
