/-
Buffer pool — port of `src/storage/buffer_pool.hpp` /
`src/storage/buffer_pool.cpp` (04-buffer-pool.md): the only path
between the B-link tree and the DB file. Frames are split in two
per section 2 — bookkeeping (`FrameMeta`) under the pool mutex,
page images behind one shared mutex latch per frame — because the
latch must be acquirable after the pool mutex is released.

The algorithm reproduces `buffer_pool.cpp` step for step,
including the Phase 4 audit fixes: F1 (the new page is claimed in
the page table at victim-reservation time, before the victim
write-back, so a concurrent miss for the same page waits instead
of loading a duplicate copy) and F3 (a write-back clears the
dirty flag under the pool mutex while still holding the frame's
read latch). It also carries the Zeta dirty page table: each
frame's `recLsn` (design-mvcc/03 section 4.1), maintained by
`notePageRecord`, the `unpin` backstop and write-back, and read
out through `snapshotDirtyPages` / `flushPages` for the fuzzy
checkpoint protocol.

Lean notes: there is no RAII, so `PageGuard.release` is explicit
and idempotent (a released guard is inert, like a moved-from C++
guard). Latch acquisition cannot throw here the way
`std::shared_lock` can, so the C++ try/catch pin-leak guards
around `guard.acquire()` have no counterpart; the pin protocol
itself is unchanged. Thread interleaving is not modelled at this
layer beyond what the mutex / latch / condvar structure expresses:
the pool state sits behind the same mutex, the images behind the
same per-frame latches, and a fetch that finds its page loading
or evicting waits on the same condition variable (see PORTING.md;
the general concurrency decision is OD-I1 in TODO-impl.md).
-/
import Std.Sync
import Std.Data.HashMap
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.DiskManager

namespace JomoDB

/-- Latch mode for a fetch (C++ `LatchMode`). -/
inductive LatchMode where
  | read
  | write
  deriving DecidableEq, Repr, Inhabited

/-- Sentinel recLSN for a frame that carries no dirty-page-table
information: the page is clean, or it is dirty but no WAL record
for it has been appended yet (a freshly created page in the
window between the pool marking the frame dirty and the
transaction layer publishing it — see `notePageRecord`). A
checkpoint's DPT snapshot skips such frames: the page's first
record, when it lands, is after the checkpoint's Begin record, so
analysis picks the page up from the scan instead
(design-mvcc/03 section 4.1). C++ `kNoRecLsn` (`~Lsn{0}`). -/
def kNoRecLsn : Lsn := ~~~0

/-- Bookkeeping for one frame; only ever touched under the pool
mutex (04 section 2). -/
structure FrameMeta where
  pageId : Option PageId := none
  pinCount : Nat := 0
  dirty : Bool := false
  /-- The page's recLSN for the dirty page table
  (design-mvcc/03 section 4.1): the LSN of the first WAL record
  for this page since it was last known clean. Set by
  `notePageRecord` on the clean-to-dirty transition; `kNoRecLsn`
  while the page is clean or still awaiting its first record. -/
  recLsn : Lsn := kNoRecLsn
  refBit : Bool := false
  loading : Bool := false
  evicting : Bool := false
  deriving Inhabited

/-- One frame: a stable latch plus the page image behind it. The
image is accessed only under the latch, as in the C++; the
reference keeps the pair at a stable identity for the pool's life
(the role of the C++ `unique_ptr<Frame>`). -/
structure BufferFrame where
  latch : Std.BaseSharedMutex
  image : IO.Ref ByteArray

-- Frame lookup note: indices come from the page table or from
-- Clock, so they are always in range. Frames cannot have an
-- `Inhabited` default — a latch and a reference can only be
-- created in `IO` — so indexing goes through
-- `BufferPool.frameAt` (in the BufferPool namespace below)
-- instead of the `[]!` notation.

/-- The pool-mutex state: per-frame metas, the page table and the
Clock hand (04 section 2). -/
structure PoolState where
  metas : Array FrameMeta
  pageTable : Std.HashMap PageId Nat
  clockHand : Nat := 0
  /-- The epoch FPI memory (Stage 8, the (α) countermeasure):
  per page, the LSN of the PageImage the current checkpoint
  epoch has emitted for it — a trigger-1 FPI (03 section 3.1)
  or a trigger-2 first-publication image — recorded by the
  logging sinks through `noteEpochFpi` as they append. It
  lives here, beside the frames whose recLSNs it corrects,
  rather than in a frame, because it must survive the page's
  write-backs and frame evictions within the epoch: a page
  written back and re-dirtied by a span record keeps its
  epoch FPI, and the checkpoint snapshot (`snapshotDirtyPages`)
  seeds the page's DPT entry at that FPI's position instead of
  the span's, so a torn page's repair always finds a PageImage
  at its seeded recLSN. Entries are dropped only when a newer
  PageImage for the page supersedes them (the insert in
  `noteEpochFpi`) or when the page is clean at a checkpoint
  completion (`pruneEpochFpi`, driven by
  `DbInner.noteCheckpointEnd`): a clean page's next first
  modification fires the trigger again and records a fresh
  entry, while a page still dirty at the completion keeps
  its entry into the next epoch. -/
  epochFpi : Std.TreeMap PageId Lsn := ∅
  deriving Inhabited

/-- The buffer pool (C++ `BufferPool`). The WAL flush hook is the
WAL-rule hook of 04 section 5: invoked with a dirty page's LSN
before the page itself is written back (the C++
`WalFlushHook`). -/
structure BufferPool where
  disk : DiskManager
  walFlushHook : Lsn → IO (Result Unit)
  frames : Array BufferFrame
  mutex : Std.BaseMutex
  condvar : Std.Condvar
  state : IO.Ref PoolState

namespace BufferPool

/-- Creates a pool with `frameCount` empty frames over `disk`.
`walFlushHook` is the WAL-rule hook of 04 section 5; DbInner
injects a no-op until the log manager exists to wire it to. The
C++ constructor asserts `frame_count >= 1`; with zero frames
every miss simply finds no victim and reports `BufferFull`. -/
def new (disk : DiskManager) (frameCount : Nat)
    (walFlushHook : Lsn → IO (Result Unit)) : IO BufferPool := do
  let mut frames : Array BufferFrame := #[]
  for _ in [0:frameCount] do
    frames := frames.push
      { latch := ← Std.BaseSharedMutex.new, image := ← IO.mkRef zeroPage }
  return {
    disk, walFlushHook, frames
    mutex := ← Std.BaseMutex.new
    condvar := ← Std.Condvar.new
    state := ← IO.mkRef
      { metas := Array.replicate frameCount {}, pageTable := ∅,
        clockHand := 0 }
  }

/-- Runs `k` under the pool mutex (the C++ `std::lock_guard` /
`std::unique_lock` scopes). Never held across disk I/O or latch
acquisition in the callers, exactly as in the C++. -/
def withLock (pool : BufferPool) (k : IO α) : IO α := do
  pool.mutex.lock
  try k finally pool.mutex.unlock

/-- The frame at `frame` (see the note on `BufferFrame`). -/
def frameAt (pool : BufferPool) (frame : Nat) : IO BufferFrame := do
  match pool.frames[frame]? with
  | some f => return f
  | none => throw (IO.userError "buffer pool frame index out of range")

private def getMeta (st : PoolState) (frame : Nat) : FrameMeta :=
  st.metas[frame]!

private def setMeta (st : PoolState) (frame : Nat) (m : FrameMeta) :
    PoolState :=
  { st with metas := st.metas.set! frame m }

/-- Clock sweep (04 section 4), pure on the pool state.
Precondition: pool mutex held. At most two revolutions: the first
clears every ref bit it passes, so the second finds any unpinned
frame. Skips pinned frames leaving `refBit` untouched; clears
`refBit` for a second chance; selects the first unpinned frame
with `refBit = false`. No victim means every frame is pinned —
the one and only `BufferFull` condition. -/
def pickVictim (st : PoolState) : Option (Nat × PoolState) := Id.run do
  let fc := st.metas.size
  if fc == 0 then return none
  let mut s := st
  for _ in [0:2 * fc] do
    let idx := s.clockHand
    s := { s with clockHand := (idx + 1) % fc }
    let m := getMeta s idx
    if m.pinCount > 0 then
      continue  -- in use; ref_bit untouched
    if m.refBit then
      s := setMeta s idx { m with refBit := false }  -- second chance
      continue
    return some (idx, s)
  return none

/-- Unpin a frame, applying a requested dirty flag under the pool
mutex together with the unpin (04 section 3). On the
clean-to-dirty transition a frame whose recLSN is still the
sentinel takes the backstop value: the logging sink normally
reports the page's first record through `notePageRecord` before
the guard is released, which is the transition that sets the
recLSN; a dirty mark that arrives without one falls back to the
page's current stamp — the newest record the page carries —
rather than leaving a dirty page outside the DPT entirely. The
C++ reads the image for the stamp without a latch (the guard has
already unlatched), as here. -/
def unpin (pool : BufferPool) (frame : Nat) (markDirty : Bool) :
    IO Unit :=
  pool.withLock do
    let st ← pool.state.get
    let m := getMeta st frame
    let mut m' := m
    if markDirty && !m.dirty then
      m' := { m' with dirty := true }
      if m.recLsn == kNoRecLsn then
        -- The C++ reads the stamp from the frame's image here,
        -- under the pool mutex and without the frame latch (the
        -- guard has already unlatched); the image reference read
        -- is the same access.
        let img ← (← pool.frameAt frame).image.get
        m' := { m' with recLsn := TreePage.pageLsn img }
    -- The C++ asserts pin_count > 0; Nat subtraction saturates
    -- at 0.
    m' := { m' with pinCount := m.pinCount - 1 }
    pool.state.set (setMeta st frame m')

/-- Writes the frame's current page back: WAL hook, seal checksum,
positioned write, clear dirty. Precondition: the frame is pinned
by the caller and its FrameMeta still names the page. -/
def writeBackFrame (pool : BufferPool) (frame : Nat) :
    IO (Result Unit) := do
  let pageIdOpt ← pool.withLock do
    let st ← pool.state.get
    return (getMeta st frame).pageId
  match pageIdOpt with
  | none => return .ok ()
  | some pageId =>
    let fr ← pool.frameAt frame
    -- The frame is read-latched during the write (04 section 5):
    -- the copy, the WAL hook, the checksum seal and the disk
    -- write all happen under the read latch, so no writer can
    -- change the image mid-write.
    fr.latch.read
    let result ← try
      let copy ← fr.image.get
      -- WAL rule (04 section 5): flush the WAL up to the page's
      -- LSN before the page itself is written. The hook is
      -- always present here (DbInner injects a no-op until the
      -- log manager is wired to it); the C++ additionally skips
      -- an empty `std::function`.
      match ← pool.walFlushHook (TreePage.pageLsn copy) with
      | .error e => pure (.error e)
      | .ok () =>
        -- The seal dispatches on the page's format (tree or
        -- overflow, design-mvcc/06 section 2.1): the two layouts
        -- keep their checksums at different offsets.
        match ← pool.disk.writePage pageId (sealPageChecksum copy) with
        | .error e => pure (.error e)
        | .ok () => do
          -- Finding F3: the dirty flag is cleared under the pool
          -- mutex while the read latch is still held, so a later
          -- writer's mark-dirty (applied at unpin, after it can
          -- acquire the write latch) always lands after the
          -- clear. The recLSN is reset with it — the page is
          -- clean again. Taking the pool mutex under the latch
          -- is safe: no path holds the pool mutex while
          -- acquiring a latch, so the order latch -> pool mutex
          -- has no cycle.
          pool.withLock do
            let st ← pool.state.get
            let m := getMeta st frame
            if m.pageId == some pageId then
              pool.state.set (setMeta st frame
                { m with dirty := false, recLsn := kNoRecLsn })
          pure (.ok ())
    finally
      fr.latch.unlockRead
    return result

/-- Records that a WAL record at `lsn` now exists for `pageId`
(design-mvcc/03 section 4.1's dirty page table). The logging sink
calls this immediately after appending each record for a page it
is modifying, while the page's guard is still held: if the frame
was clean, this append is the page's first record since it was
last known clean, so the frame becomes dirty with recLSN =
`lsn`; if the frame was already dirty, the recLSN stands (only
the FIRST record since clean counts — that is what makes the
checkpoint's DPT snapshot agree with the recLSN analysis derives
from its scan, 04 section 4.2). A page that is not resident
cannot have a record appended for it (the sink holds its guard),
so a lookup miss is a no-op. -/
def notePageRecord (pool : BufferPool) (pageId : PageId)
    (lsn : Lsn) : IO Unit :=
  pool.withLock do
    let st ← pool.state.get
    match st.pageTable.get? pageId with
    | none => return  -- not resident: see the doc comment
    | some frame =>
      let m := getMeta st frame
      if !m.dirty then
        -- First record since the page was last known clean: the
        -- frame enters the dirty page table with this recLSN.
        pool.state.set (setMeta st frame
          { m with dirty := true, recLsn := lsn })
      else if m.recLsn == kNoRecLsn then
        -- The frame was marked dirty before its first record
        -- existed (a newly created page filled by `newPage`):
        -- this append — the page's publication — is that record.
        pool.state.set (setMeta st frame { m with recLsn := lsn })
      -- Already dirty with a recLSN: the first record stands.

/-- Records that the current checkpoint epoch has emitted a
PageImage for `pageId` at `lsn` — a trigger-1 FPI (03 section
3.1) or a trigger-2 first-publication image. The logging sinks
call this immediately after appending the image record, beside
their `notePageRecord` call: the insert supersedes any older
entry for the page, so the memory always names the epoch's
newest image for it. The entry survives the page's write-backs
and frame evictions (it is keyed by page, not by frame) and is
dropped only by `pruneEpochFpi` at a checkpoint completion. -/
def noteEpochFpi (pool : BufferPool) (pageId : PageId)
    (lsn : Lsn) : IO Unit :=
  pool.withLock do
    let st ← pool.state.get
    pool.state.set { st with epochFpi := st.epochFpi.insert pageId lsn }

/-- Drops the epoch FPI memory's entries for pages that are
clean at a checkpoint completion (Stage 8 pruning rule),
called from `DbInner.noteCheckpointEnd` — the one point every
completed checkpoint (fuzzy, sharp, the recovery-end and
creation checkpoints alike) passes through, right after the
End record is durable. A page counts as clean unless it is
resident and dirty at this instant: a non-resident page has
no unlogged state (any modification requires residency, and a
dirty eviction writes the page back first), and a resident
clean page's durable image already carries every record the
epoch wrote for it. A dropped page's next first modification
sees a stamp older than the new `lastCheckpointEndLsn`, so
the FPI trigger fires again and `noteEpochFpi` records a
fresh entry; a page still dirty at the completion keeps its
entry, because its current episode may still seed from the
FPI the ending epoch emitted for it. -/
def pruneEpochFpi (pool : BufferPool) : IO Unit :=
  pool.withLock do
    let st ← pool.state.get
    let mut dirtyPages : Std.TreeSet PageId := ∅
    for m in st.metas do
      match m.pageId with
      | some pageId =>
        if m.dirty then dirtyPages := dirtyPages.insert pageId
      | none => pure ()
    let kept := st.epochFpi.filter
      (fun pageId _ => dirtyPages.contains pageId)
    pool.state.set { st with epochFpi := kept }

/-- The dirty page table snapshot of design-mvcc/03 section 4.1,
step 2: `(pageId, recLSN)` for every resident dirty page that has
a recLSN, sorted by page ID so checkpoint records are
deterministic. Taken under the pool mutex, as the design
prescribes ("under the transaction / buffer-pool bookkeeping
mutex").

The recLSN a page is seeded with is the epoch FPI position
when the epoch has emitted a PageImage for the page (Stage 8,
the (α) countermeasure — the C++ `snapshot_dirty_pages` rule),
and the frame's recLSN otherwise. Seeding at the entry is
correct on both sides of the comparison with the frame recLSN.
When the entry is older — a page written back and re-dirtied
by a span record, whose frame recLSN is the span's position —
the entry is exactly the FPI that repair of a torn copy needs,
and the truncation bound that follows from the seeded values
retains its segment with no further accounting. When the entry
is newer — an FPI emitted after the frame recLSN, as when the
trigger fires again mid-episode after a checkpoint completed —
the entry's before-image already reflects every earlier record
of the episode, including that span, and PageImage
installation in repeat-history redo is a stamp-gated
overwrite, so replay from the entry reconstructs the page for
torn and intact durable images alike. Seeding at the minimum
of the two instead would leave the seed on the earlier span in
the second case, and a span is not an image: it cannot repair
a torn page. Seeding earlier than the frame recLSN (the first
case) costs only replay: redo is repeat-history behind the
page-stamp gate, so the records between the FPI and the frame
recLSN re-apply onto the installed image exactly as an
analysis rebuild from an older snapshot would replay them. -/
def snapshotDirtyPages (pool : BufferPool) :
    IO (Array (PageId × Lsn)) :=
  pool.withLock do
    let st ← pool.state.get
    let mut out : Array (PageId × Lsn) := #[]
    for m in st.metas do
      match m.pageId with
      | some pageId =>
        if m.dirty && m.recLsn != kNoRecLsn then
          let seed := match st.epochFpi.get? pageId with
            | some fpiLsn => fpiLsn
            | none => m.recLsn
          out := out.push (pageId, seed)
      | none => pure ()
    -- The C++ `std::sort` on the pairs is lexicographic; page
    -- IDs are unique in the table, so this is a sort by page ID.
    return out.qsort fun a b =>
      a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- Writes back every dirty frame (Db::close path, 04 section 5).
Attempts all frames; returns the first error encountered. -/
def flushAll (pool : BufferPool) : IO (Result Unit) := do
  let mut firstError : Option ErrorState := none
  for frame in [0:pool.frames.size] do
    -- writeBackFrame requires the frame pinned by the caller, so
    -- pin it here. Frames being loaded or evicted are skipped:
    -- their write-back (if any) is owned by the fetch in
    -- progress, and pinning them could deadlock against it.
    let pinned ← pool.withLock do
      let st ← pool.state.get
      let m := getMeta st frame
      if m.pageId.isSome && m.dirty && !m.loading &&
          !m.evicting then
        let m' := { m with pinCount := m.pinCount + 1 }
        pool.state.set (setMeta st frame m')
        return true
      return false
    if pinned then
      match ← writeBackFrame pool frame with
      | .error e =>
        if firstError.isNone then firstError := some e
      | .ok () => pure ()
      pool.withLock do
        let st ← pool.state.get
        let m := getMeta st frame
        let m' := { m with pinCount := m.pinCount - 1 }
        pool.state.set (setMeta st frame m')
  return match firstError with
    | some e => .error e
    | none => .ok ()

/-- Writes back the listed pages that are still resident and
dirty (the checkpoint protocol's step 3: exactly the DPT
snapshot's pages). A listed page that is no longer resident was
written back by its eviction; one that is resident but clean was
written back since the snapshot; one being loaded or evicted has
its write-back owned by the fetch in progress — all three are
already durable or on their way, and the snapshot's recLSN keeps
their records reachable for redo regardless, so skipping them
cannot lose data. Attempts every listed page; returns the first
error. -/
def flushPages (pool : BufferPool) (pageIds : Array PageId) :
    IO (Result Unit) := do
  let wanted : Std.HashSet PageId :=
    pageIds.foldl (fun s p => s.insert p) ∅
  let mut firstError : Option ErrorState := none
  for frame in [0:pool.frames.size] do
    -- Same pinning discipline as `flushAll`: writeBackFrame
    -- needs the frame pinned by the caller, and loading /
    -- evicting frames are skipped — their write-back is owned by
    -- the fetch in progress.
    let pinned ← pool.withLock do
      let st ← pool.state.get
      let m := getMeta st frame
      if m.pageId.isSome && m.dirty && !m.loading &&
          !m.evicting &&
          (match m.pageId with
           | some pageId => wanted.contains pageId
           | none => false) then
        let m' := { m with pinCount := m.pinCount + 1 }
        pool.state.set (setMeta st frame m')
        return true
      return false
    if pinned then
      match ← writeBackFrame pool frame with
      | .error e =>
        if firstError.isNone then firstError := some e
      | .ok () => pure ()
      pool.withLock do
        let st ← pool.state.get
        let m := getMeta st frame
        let m' := { m with pinCount := m.pinCount - 1 }
        pool.state.set (setMeta st frame m')
  return match firstError with
    | some e => .error e
    | none => .ok ()

end BufferPool

-- ------------------------------------------------------------------
-- PageGuard
-- ------------------------------------------------------------------

/-- Mutable guard bookkeeping behind a reference: whether the
guard has been released, and whether dirty was requested. -/
structure PageGuardState where
  released : Bool := false
  dirtyRequested : Bool := false
  deriving Inhabited

/-- RAII-style handle for a latched, pinned page (04 section 3).
Lean has no destructor, so `release` is explicit; it unlatches,
then unpins, and is idempotent — a released guard is inert, like
a moved-from C++ guard. -/
structure PageGuard where
  pool : BufferPool
  frame : Nat
  pageId : PageId
  mode : LatchMode
  guardState : IO.Ref PageGuardState

namespace PageGuard

/-- The frame's current page image (accessed under the latch the
guard holds). -/
def bytes (g : PageGuard) : IO ByteArray := do
  let fr ← g.pool.frameAt g.frame
  let img ← fr.image.get
  return img

/-- Replaces the frame's page image (write guards; under the
latch). Page operations are pure functions on `ByteArray`, so
callers compute the new image from `bytes` and store it back with
this — the analogue of mutating the C++ guard's byte span in
place. -/
def setBytes (g : PageGuard) (img : ByteArray) : IO Unit := do
  (← g.pool.frameAt g.frame).image.set img

/-- Write guards only: asks for the frame's dirty flag to be set
under the pool mutex when the guard is released. -/
def markDirty (g : PageGuard) : IO Unit := do
  let s ← g.guardState.get
  if !s.released then
    g.guardState.set { s with dirtyRequested := true }

/-- Whether the guard still holds its latch and pin. -/
def active (g : PageGuard) : IO Bool := do
  return !(← g.guardState.get).released

/-- Unlatch, then unpin (04 section 3); the dirty flag is applied
under the pool mutex together with the unpin. Idempotent. -/
def release (g : PageGuard) : IO Unit := do
  let s ← g.guardState.get
  if s.released then return
  g.guardState.set { s with released := true }
  let fr ← g.pool.frameAt g.frame
  match g.mode with
  | .read => fr.latch.unlockRead
  | .write => fr.latch.unlockWrite
  g.pool.unpin g.frame s.dirtyRequested

end PageGuard

namespace BufferPool

private def acquireLatch (pool : BufferPool) (frame : Nat)
    (mode : LatchMode) : IO Unit := do
  let fr ← pool.frameAt frame
  match mode with
  | .read => fr.latch.read
  | .write => fr.latch.write

private def mkGuard (pool : BufferPool) (frame : Nat)
    (pageId : PageId) (mode : LatchMode) : IO PageGuard :=
  return { pool, frame, pageId, mode, guardState := ← IO.mkRef {} }

/-- How a miss fills the frame: from disk (`fetch`), with zeros
(`newPage`), or from a caller-supplied image (`loadImage`). The
C++ `FillSource`; a fill other than `disk` is the C++'s `create`
case. -/
private inductive FillSource where
  | disk
  | zeros
  | image (img : PageImage)

/-- The outcome of one lookup pass under the pool mutex. -/
private inductive Lookup where
  | hit (frame : Nat)
  | restart
  | miss (frame : Nat) (oldPage : Option PageId) (oldDirty : Bool)
  | full

/-- One lookup pass; the pool mutex must be held on entry and is
still held on return (a condvar wait releases and reacquires it,
as in the C++). On a hit whose frame is loading or evicting,
waits for the load/eviction to finish and reports `restart`,
mirroring the C++ `continue` that restarts the lookup from
scratch — the frame may have been remapped meanwhile. -/
private def lookupLocked (pool : BufferPool) (pageId : PageId) :
    IO Lookup := do
  let st ← pool.state.get
  match st.pageTable.get? pageId with
  | some frame =>
    let m := getMeta st frame
    if m.loading || m.evicting then
      -- Another fetch is loading this page (or evicting its
      -- frame's old page): wait, then start over.
      pool.condvar.waitUntil pool.mutex do
        let s ← pool.state.get
        let m := getMeta s frame
        return !(m.loading || m.evicting)
      return .restart
    let m' := { m with pinCount := m.pinCount + 1, refBit := true }
    pool.state.set (setMeta st frame m')
    return .hit frame
  | none =>
    match pickVictim st with
    | none => return .full
    | some (frame, st1) =>
      let m := getMeta st1 frame
      let oldPage := m.pageId
      let oldDirty := m.dirty
      -- Reserve the victim: evicting, pinned by us, and —
      -- finding F1 — claim the new page in the page table
      -- immediately, before the write-back. The victim's old
      -- page stays mapped while eviction is in progress, so a
      -- concurrent fetch of that page waits on the evicting flag
      -- instead of loading a second, stale copy; a fetch of the
      -- new page finds the claim and waits on the same flags.
      let m' := { m with evicting := true, pinCount := 1 }
      let st2 := setMeta st1 frame m'
      pool.state.set
        { st2 with pageTable := st2.pageTable.insert pageId frame }
      return .miss frame oldPage oldDirty

/-- The shared fetch / newPage / loadImage path
(`BufferPool::get_frame`). -/
partial def getFrame (pool : BufferPool) (pageId : PageId)
    (mode : LatchMode) (fill : FillSource) :
    IO (Result PageGuard) := do
  let create := match fill with | .disk => false | _ => true
  let lookup ← pool.withLock (lookupLocked pool pageId)
  match lookup with
  | .restart => getFrame pool pageId mode fill
  | .full => return .error { error := .bufferFull }
  | .hit frame =>
    -- Pin taken under the mutex; latch only after releasing it.
    -- (The C++ wraps latch acquisition in a try/catch so a
    -- throwing lock cannot leak the pin; latch acquisition
    -- cannot throw here, so there is no counterpart.)
    let guard ← mkGuard pool frame pageId mode
    acquireLatch pool frame mode
    if create then
      -- Defensive: newPage on an already-cached page (callers
      -- always pass a fresh PageId). Zero it under the write
      -- latch; the dirty flag goes through the guard, like any
      -- other write. For loadImage the supplied image replaces
      -- the cached content the same way.
      match fill with
      | .image img => guard.setBytes img
      | _ => guard.setBytes zeroPage
      guard.markDirty
    return .ok guard
  | .miss frame oldPage oldDirty =>
    -- Eviction (no pool mutex held): write back the victim's old
    -- page first if it was dirty.
    if oldPage.isSome && oldDirty then
      match ← writeBackFrame pool frame with
      | .error e =>
        -- Release the claim and the reservation, and wake
        -- waiters.
        pool.withLock do
          let st ← pool.state.get
          let m := getMeta st frame
          let m' := { m with evicting := false, pinCount := 0 }
          let st1 := setMeta st frame m'
          pool.state.set
            { st1 with pageTable := st1.pageTable.erase pageId }
          pool.condvar.notifyAll
        return .error e
      | .ok () => pure ()
    -- Remap under the mutex: erase the old page's mapping, name
    -- the new page, mark the frame loading.
    pool.withLock do
      let st ← pool.state.get
      let st1 := match oldPage with
        | some old => { st with pageTable := st.pageTable.erase old }
        | none => st
      let st2 :=
        { st1 with pageTable := st1.pageTable.insert pageId frame }
      let m := getMeta st2 frame
      let m' := { m with pageId := some pageId, loading := true,
                         evicting := false, dirty := false,
                         recLsn := kNoRecLsn, refBit := false }
      pool.state.set (setMeta st2 frame m')
    -- Fill the frame (no pool mutex held).
    let mut loaded : Result Unit := .ok ()
    match fill with
    | .zeros =>
      (← pool.frameAt frame).image.set zeroPage
    | .image img =>
      (← pool.frameAt frame).image.set img
    | .disk =>
      match ← pool.disk.readPage pageId with
      | .error e => loaded := .error e
      | .ok img =>
        (← pool.frameAt frame).image.set img
        if !verifyPageChecksum img then
          loaded := .error { error := .corrupt }
    -- Finish under the mutex; notify waiters either way.
    pool.withLock do
      let st ← pool.state.get
      let m := getMeta st frame
      match loaded with
      | .ok () =>
        let m' := { m with loading := false, refBit := true,
                           dirty := m.dirty || create }
        pool.state.set (setMeta st frame m')
      | .error _ =>
        let st1 := { st with pageTable := st.pageTable.erase pageId }
        let m' := { m with loading := false, pageId := none,
                           pinCount := 0 }
        pool.state.set (setMeta st1 frame m')
      pool.condvar.notifyAll
    match loaded with
    | .error e => return .error e
    | .ok () =>
      let guard ← mkGuard pool frame pageId mode
      acquireLatch pool frame mode
      return .ok guard

/-- The single entry point used by the tree (04 section 3). -/
def fetch (pool : BufferPool) (pageId : PageId) (mode : LatchMode) :
    IO (Result PageGuard) :=
  getFrame pool pageId mode .disk

/-- Like `fetch`, but skips the disk read: the frame is
zero-filled and marked dirty; the caller is about to overwrite
the page. Write latch only — any other mode returns
`Error.invalidArgument`. -/
def newPage (pool : BufferPool) (pageId : PageId)
    (mode : LatchMode) : IO (Result PageGuard) := do
  if mode != .write then
    return .error { error := .invalidArgument }
  getFrame pool pageId mode .zeros

/-- Like `fetch`, but the frame is filled from `image` instead of
the disk: recovery's way of installing a PageImage record's
content over a torn (checksum-failing) or missing page, the one
case where fetch itself must fail (design-mvcc/03 section 3.2).
The frame is marked dirty; the caller stamps it. Write latch
only, like `newPage`. -/
def loadImage (pool : BufferPool) (pageId : PageId)
    (image : PageImage) : IO (Result PageGuard) :=
  getFrame pool pageId .write (.image image)

end BufferPool

end JomoDB
