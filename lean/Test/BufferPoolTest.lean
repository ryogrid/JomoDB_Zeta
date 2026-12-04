/-
Port of `tests/buffer_pool_test.cpp`: buffer pool fetch/new_page,
Clock victim selection under a scripted access pattern, dirty
write-back, BufferFull, and checksum rejection on load
(09 Phase 1 acceptance). Check-for-check correspondence with the
C++ file.

Adaptations:
- The C++ guard is RAII; the port's `PageGuard.release` is
  explicit, at exactly the points where the C++ guard's scope
  ends or it is reset.
- The C++ passes a null WAL hook where a scenario needs none;
  the port's pool takes the hook as a function, so those
  scenarios pass the no-op hook DbInner itself injects before
  the log manager exists.
- The blocking-hook choreography of the claim scenario uses
  IO.Ref flags plus `IO.sleep` polling where the C++ uses a
  mutex + condition variable (the same substitution the
  scenario's own comment anticipates); the 300 ms beat is kept.
-/
import Std.Sync
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.DiskManager
import JomoDB.BufferPool
import Test.Harness

namespace Test.BufferPoolTest

open JomoDB

private def scratchPath (name : String) : IO String :=
  Test.scratchPath "pool" name

private def cleanup (base : String) : IO Unit := removeDbFiles base

private def noHook : Lsn → IO (Result Unit) := fun _ => return .ok ()

/-- A fresh disk manager over fresh files, with the given pages
pre-written as sealed empty leaves carrying page LSN = id * 10,
so tests can tell pages (and versions of pages) apart. Returns
the scratch base and the disk manager. -/
private def makeFixture (h : Harness) (name : String)
    (pages : List PageId) : IO (String × DiskManager) := do
  let base ← scratchPath name
  cleanup base
  match ← File.open base (oRdWr ||| oCreat ||| oTrunc) with
  | .error e =>
    check h false s!"pool-{name}: file open ({e.error})"
    return (base, ⟨{ fd := -1 }⟩)
  | .ok file =>
    let disk : DiskManager := ⟨file⟩
    for id in pages do
      let image := TreePage.sealChecksum
        (TreePage.setPageLsn (TreePage.init .leaf 0
          { stored := ByteArray.empty }) (id * 10))
      match ← disk.writePage id image with
      | .ok () => check h true s!"pool-{name}: prewrite page {id}"
      | .error _ => check h false s!"pool-{name}: prewrite page {id}"
    return (base, disk)

/-- The on-disk page LSN of `id` (one check for the read, as in
the C++ helper). -/
private def diskPageLsn (h : Harness) (disk : DiskManager)
    (id : PageId) : IO Lsn := do
  match ← disk.readPage id with
  | .ok img =>
    check h true s!"pool: disk read page {id}"
    return TreePage.pageLsn img
  | .error _ =>
    check h false s!"pool: disk read page {id}"
    return 0

private def guardPageLsn (g : PageGuard) : IO Lsn :=
  return TreePage.pageLsn (← g.bytes)

private def guardSetLsn (g : PageGuard) (lsn : Lsn) : IO Unit := do
  g.setBytes (TreePage.setPageLsn (← g.bytes) lsn)

/-- Fetch, check the fetch and the guard's page LSN (the C++
scoped-guard block), and release. -/
private def fetchCheck (h : Harness) (pool : BufferPool)
    (id : PageId) (mode : LatchMode) (want : Lsn) (msg : String) :
    IO Unit := do
  match ← pool.fetch id mode with
  | .error _ =>
    check h false s!"{msg}: fetch"
    check h false s!"{msg}: lsn"
  | .ok g =>
    check h true s!"{msg}: fetch"
    checkEq h (← guardPageLsn g) want s!"{msg}: lsn"
    g.release

/-- Fetch for write, set the page LSN, mark dirty, release (the
C++ dirtying block). -/
private def dirtyWith (h : Harness) (pool : BufferPool)
    (id : PageId) (lsn : Lsn) (msg : String) : IO Unit := do
  match ← pool.fetch id .write with
  | .error _ => check h false s!"{msg}: fetch"
  | .ok g =>
    check h true s!"{msg}: fetch"
    guardSetLsn g lsn
    g.markDirty
    g.release

private def checkFlush (h : Harness) (pool : BufferPool)
    (msg : String) : IO Unit := do
  match ← pool.flushAll with
  | .ok () => check h true msg
  | .error _ => check h false msg

-- Scripted Clock scenario on 3 frames (04 section 4). Load order
-- fills frames 0,1,2 with pages 1,2,3 (hand back at 0, all ref
-- bits set by the loads). The next miss sweeps a full revolution
-- clearing ref bits, then evicts frame 0 (page 1). The miss after
-- that starts at hand 1 and evicts page 2 — observable because
-- page 2 is dirty: its new content reaches the disk exactly at
-- that eviction. A recording WAL hook verifies it is called with
-- page 2's LSN before the write lands. A final beat makes Clock's
-- second chance decisive: the sweep reaches a just-touched page
-- first, clears its ref bit, and evicts the next frame instead.
private def clockEvictionOrder (h : Harness) : IO Unit := do
  let (base, disk) ← makeFixture h "clock" [1, 2, 3, 4, 5]
  -- Recording WAL hook: remembers every LSN it was called with,
  -- plus the on-disk LSN of page 2 at the moment it was called
  -- for page 2's write-back (LSN 222).
  let hookLsns ← IO.mkRef ([] : List Lsn)
  let diskLsnAtHook222 ← IO.mkRef (0 : Lsn)
  let recordingHook : Lsn → IO (Result Unit) := fun lsn => do
    hookLsns.modify (· ++ [lsn])
    if lsn == 222 then
      match ← disk.readPage 2 with
      | .ok img => diskLsnAtHook222.set (TreePage.pageLsn img)
      | .error _ => pure ()
    return .ok ()
  let pool ← BufferPool.new disk 3 recordingHook
  fetchCheck h pool 1 .read 10 "clock: fetch 1"
  fetchCheck h pool 2 .read 20 "clock: fetch 2"
  fetchCheck h pool 3 .read 30 "clock: fetch 3"
  -- Make page 2 dirty with a new LSN; the cached copy shows the
  -- new content, the disk copy stays at the old one.
  dirtyWith h pool 2 222 "clock: dirty page 2"
  fetchCheck h pool 2 .read 222 "clock: cached page 2"
  checkEq h (← diskPageLsn h disk 2) 20 "clock: disk page 2 still 20"
  -- Miss on page 4: the sweep clears all three ref bits on its
  -- first revolution, then evicts frame 0 (page 1, clean —
  -- nothing is written back).
  fetchCheck h pool 4 .read 40 "clock: fetch 4"
  checkEq h (← diskPageLsn h disk 2) 20 "clock: disk page 2 still 20 (2)"
  -- A probe hit on page 3 (still cached; sets its ref bit). The
  -- hand is at frame 1, whose ref bit was cleared by the sweep.
  fetchCheck h pool 3 .read 30 "clock: probe page 3"
  -- Miss on page 1 (it was evicted above): the hand reaches
  -- frame 1 first and evicts page 2 — dirty, so it is written
  -- back now.
  fetchCheck h pool 1 .read 10 "clock: refetch 1"
  checkEq h (← diskPageLsn h disk 2) 222 "clock: disk page 2 now 222"
  -- The WAL hook ran exactly once so far — for page 2's
  -- write-back, with the page's LSN — and at hook time the
  -- on-disk page still carried the old LSN 20: the hook runs
  -- before the write (04 section 5).
  let lsns ← hookLsns.get
  checkEq h lsns.length 1 "clock: hook ran once"
  if !lsns.isEmpty then
    checkEq h lsns[0]! 222 "clock: hook lsn 222"
  checkEq h (← diskLsnAtHook222.get) 20 "clock: disk lsn at hook time"
  -- Pages 3 and 4 were never evicted.
  fetchCheck h pool 3 .read 30 "clock: page 3 cached"
  fetchCheck h pool 4 .read 40 "clock: page 4 cached"
  -- Second chance, decisively. Make page 1 dirty, then force a
  -- sweep (miss on page 5) that passes page 1's frame and clears
  -- its ref bit while evicting page 3. Then touch page 4, setting
  -- its ref bit. The next miss starts the sweep at page 4's
  -- frame: Clock clears the ref bit the touch just set and
  -- evicts the NEXT frame — page 1, observable by its
  -- write-back — while page 4 stays cached. A FIFO pool would
  -- evict page 4 (the oldest load) at that miss and fail the
  -- write-back check.
  dirtyWith h pool 1 1111 "clock: dirty page 1"
  fetchCheck h pool 5 .read 50 "clock: fetch 5"
  checkEq h (← diskPageLsn h disk 1) 10 "clock: disk page 1 still 10"
  fetchCheck h pool 4 .read 40 "clock: touch page 4"
  fetchCheck h pool 3 .read 30 "clock: refetch 3"
  checkEq h (← diskPageLsn h disk 1) 1111 "clock: disk page 1 now 1111"
  fetchCheck h pool 4 .read 40 "clock: page 4 still cached"
  disk.closeFiles
  cleanup base

private def bufferFullWhenAllPinned (h : Harness) : IO Unit := do
  let (base, disk) ← makeFixture h "full" [1, 2, 3]
  let pool ← BufferPool.new disk 2 noHook
  let r1 ← pool.fetch 1 .write
  let r2 ← pool.fetch 2 .write
  match r1, r2 with
  | .ok g1, .ok g2 =>
    check h true "full: both fetches ok"
    check h ((← g1.active) && (← g2.active)) "full: guards active"
    match ← pool.fetch 3 .read with
    | .ok _ =>
      check h false "full: third fetch refused"
      check h false "full: third fetch is BufferFull"
    | .error e =>
      check h true "full: third fetch refused"
      checkEq h e.error Error.bufferFull "full: third fetch is BufferFull"
    -- Releasing a pin makes room again.
    g1.release
    match ← pool.fetch 3 .read with
    | .ok g4 =>
      check h true "full: fetch after release ok"
      g4.release
    | .error _ => check h false "full: fetch after release ok"
    g2.release
  | _, _ =>
    check h false "full: both fetches ok"
    check h false "full: guards active"
  disk.closeFiles
  cleanup base

private def newPageAndFlushAll (h : Harness) : IO Unit := do
  let (base, disk) ← makeFixture h "newpage" [1, 2]
  let pool ← BufferPool.new disk 2 noHook
  -- new_page: zero-filled, marked dirty by the pool itself.
  match ← pool.newPage 9 .write with
  | .error _ => check h false "newpage: new_page ok"
  | .ok g =>
    check h true "newpage: new_page ok"
    let bytes ← g.bytes
    check h (bytes.data.all (· == 0)) "newpage: zero-filled"
    guardSetLsn g 99
    g.release
  checkFlush h pool "newpage: flush_all"
  checkEq h (← diskPageLsn h disk 9) 99 "newpage: disk page 9 lsn 99"
  match ← disk.readPage 9 with
  | .error _ => check h false "newpage: read page 9"
  | .ok img =>
    check h true "newpage: read page 9"
    check h (TreePage.verifyChecksum img) "newpage: page 9 checksum"
  -- A fetch-made dirty page reaches disk only at flush_all.
  dirtyWith h pool 1 111 "newpage: dirty page 1"
  checkEq h (← diskPageLsn h disk 1) 10 "newpage: disk page 1 still 10"
  checkFlush h pool "newpage: flush_all (2)"
  checkEq h (← diskPageLsn h disk 1) 111 "newpage: disk page 1 now 111"
  disk.closeFiles
  cleanup base

-- F1 regression, deterministic form (Phase 4 audit): two
-- concurrent misses for the same page must load ONE copy. The
-- WAL hook blocks the victim write-back of the first fetch's
-- eviction — the exact window in which the page used to be
-- missing from the page table — while a second fetch of the same
-- page is issued. With the claim in the page table (inserted at
-- victim-reservation time, before the write-back), the second
-- fetch waits for the load and then shares the frame; without
-- it, it loaded a second copy and one of the two increments
-- below was silently lost.
private def concurrentMissSamePageClaim (h : Harness) : IO Unit := do
  let (base, disk) ← makeFixture h "claim" [1, 2, 3]
  -- Blocking hook: the first write-back invocation waits until
  -- the test releases it; later invocations pass through.
  let hookEntered ← IO.mkRef false
  let hookReleased ← IO.mkRef false
  let hookCalls ← IO.mkRef (0 : Nat)
  let blockingHook : Lsn → IO (Result Unit) := fun _ => do
    let n ← hookCalls.get
    hookCalls.set (n + 1)
    if n == 0 then
      hookEntered.set true
      while !(← hookReleased.get) do
        IO.sleep 5
    return .ok ()
  let pool ← BufferPool.new disk 2 blockingHook
  -- Fill both frames with dirty pages.
  dirtyWith h pool 1 101 "claim: dirty page 1"
  dirtyWith h pool 2 102 "claim: dirty page 2"
  -- Each fetcher increments page 3's counter (its page LSN)
  -- under the write latch.
  let fetchAndIncrement : IO.Ref Bool → IO Unit := fun okRef => do
    match ← pool.fetch 3 .write with
    | .error _ => okRef.set false
    | .ok g =>
      okRef.set true
      let lsn ← guardPageLsn g
      guardSetLsn g (lsn + 1)
      g.markDirty
      g.release
  let okA ← IO.mkRef false
  let okB ← IO.mkRef false
  let taskA ← IO.asTask (fetchAndIncrement okA) Task.Priority.dedicated
  -- Wait until A is inside the victim write-back.
  let mut waited : Nat := 0
  while !(← hookEntered.get) && waited < 2000 do
    IO.sleep 5
    waited := waited + 1
  -- A is now inside the victim write-back, with page 3 claimed
  -- (fixed code) or not yet mapped (pre-fix code). Issue the
  -- racing fetch and give it time to reach the claim wait.
  let taskB ← IO.asTask (fetchAndIncrement okB) Task.Priority.dedicated
  IO.sleep 300
  hookReleased.set true
  match ← IO.wait taskA with
  | .ok () => pure ()
  | .error e => check h false s!"claim: task A finished ({e})"
  match ← IO.wait taskB with
  | .ok () => pure ()
  | .error e => check h false s!"claim: task B finished ({e})"
  check h ((← okA.get) && (← okB.get)) "claim: both increments ok"
  check h ((← hookCalls.get) >= 1) "claim: hook called"
  checkFlush h pool "claim: flush_all"
  -- Page 3 started at LSN 30; both increments must have landed
  -- on the one loaded copy.
  checkEq h (← diskPageLsn h disk 3) 32 "claim: disk page 3 lsn 32"
  disk.closeFiles
  cleanup base

-- F1 regression, counter form (Phase 4 audit): many threads
-- increment per-page counters (the page LSN) through the pool
-- with fewer frames than pages, so misses, claims and evictions
-- interleave constantly. A duplicate load loses increments: the
-- totals are exact, so any loss fails the test.
private def concurrentPerPageCounters (h : Harness) : IO Unit := do
  let pages : List PageId := (List.range 16).map fun i => (i + 1).toUInt64
  let (base, disk) ← makeFixture h "counters" pages
  let pool ← BufferPool.new disk 4 noHook
  let ticket ← IO.mkRef (0 : Nat)
  let ticketMutex ← Std.BaseMutex.new
  let failed ← IO.mkRef false
  let badError ← IO.mkRef (none : Option Error)
  let nextPage : IO PageId := do
    ticketMutex.lock
    let n ← ticket.get
    ticket.set (n + 1)
    ticketMutex.unlock
    return (1 + (n % 16)).toUInt64
  let worker : IO Unit := do
    for _ in [0:500] do
      if ← failed.get then break
      let page ← nextPage
      -- BufferFull is transient (all frames pinned by other
      -- increments); retry for it. (Workers record failures in
      -- refs; only the main thread CHECKs.)
      let mut done := false
      let mut spin : Nat := 0
      while !done do
        match ← pool.fetch page .write with
        | .ok g =>
          let lsn ← guardPageLsn g
          guardSetLsn g (lsn + 1)
          g.markDirty
          g.release
          done := true
        | .error e =>
          if e.error != .bufferFull then
            badError.set (some e.error)
            failed.set true
            done := true
          else if spin > 1000000 then
            failed.set true
            done := true
          else
            if spin % 128 == 0 then IO.sleep 1
            spin := spin + 1
  let mut tasks : Array (Task (Except IO.Error Unit)) := #[]
  for _ in [0:8] do
    tasks := tasks.push (← IO.asTask worker Task.Priority.dedicated)
  for t in tasks do
    match ← IO.wait t with
    | .ok () => pure ()
    | .error e => check h false s!"counters: worker finished ({e})"
  check h (!(← failed.get)) "counters: no worker failed"
  check h ((← badError.get).isNone) "counters: no non-BufferFull error"
  checkFlush h pool "counters: flush_all"
  -- Every page received exactly 8*500/16 increments on top of
  -- its initial LSN (id * 10).
  for i in [1:17] do
    let id : PageId := i.toUInt64
    checkEq h (← diskPageLsn h disk id) (id * 10 + 250)
      s!"counters: page {id} total"
  disk.closeFiles
  cleanup base

private def corruptPageRejectedOnLoad (h : Harness) : IO Unit := do
  let (base, disk) ← makeFixture h "corrupt" [1, 6]
  -- Flip a byte in page 6's on-disk copy.
  match ← File.open base oRdWr with
  | .error _ => check h false "corrupt: raw file opens"
  | .ok raw =>
    check h true "corrupt: raw file opens"
    match ← raw.writeAt (6 * kPageSize + 100).toUInt64 ⟨#[0xAB]⟩ with
    | .ok () => check h true "corrupt: flip written"
    | .error _ => check h false "corrupt: flip written"
    raw.close
  let pool ← BufferPool.new disk 2 noHook
  match ← pool.fetch 6 .read with
  | .ok _ =>
    check h false "corrupt: fetch refused"
    check h false "corrupt: fetch is Corrupt"
  | .error e =>
    check h true "corrupt: fetch refused"
    checkEq h e.error Error.corrupt "corrupt: fetch is Corrupt"
  -- The pool is still usable for good pages.
  match ← pool.fetch 1 .read with
  | .ok g =>
    check h true "corrupt: good page fetches"
    g.release
  | .error _ => check h false "corrupt: good page fetches"
  disk.closeFiles
  cleanup base

def run (h : Harness) : IO Unit := do
  clockEvictionOrder h
  bufferFullWhenAllPinned h
  newPageAndFlushAll h
  concurrentMissSamePageClaim h
  concurrentPerPageCounters h
  corruptPageRejectedOnLoad h

end Test.BufferPoolTest
