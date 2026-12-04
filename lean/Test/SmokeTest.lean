/-
Port of `tests/smoke.cpp`: Phase 0 smoke tests — verify that the
platform interface provides everything the design needs:
positioned file I/O, durability sync, synchronization primitives,
threads, collections/bytes and CRC-32C, with no third-party
libraries. Check-for-check correspondence with the C++ file.

Adaptations: the C++ items exercise raw POSIX / C++ stdlib
facilities; here they exercise the port's own equivalents — the
`JomoDB.File` layer (the positioned I/O the whole port stands on)
for items 1–2, and Lean's `Std` synchronization primitives and
tasks for items 3–4. Item 3's two simultaneous shared locks are
taken by two tasks (one read lock each), where the C++ holds two
`std::shared_lock`s in one thread.
-/
import Std.Sync
import JomoDB.Api
import JomoDB.Crc32c
import JomoDB.File
import Test.Harness

namespace Test.SmokeTest

open JomoDB

private def scratchPath (name : String) : IO String :=
  Test.scratchPath "smoke" name

-- Item 1: positioned I/O (the port's pread / pwrite layer).
private def positionedIo (h : Harness) : IO Unit := do
  let path ← scratchPath "positioned"
  removeQuiet path
  match ← File.open path (oRdWr ||| oCreat ||| oTrunc) with
  | .error e => check h false s!"smoke: positioned open ({e.error})"
  | .ok f => do
    check h true "smoke: positioned open"
    match ← f.writeAt 0 (bytesOf "ABCD") with
    | .ok () => check h true "smoke: write ABCD at 0"
    | .error _ => check h false "smoke: write ABCD at 0"
    match ← f.writeAt 1 (bytesOf "Z") with
    | .ok () => check h true "smoke: write Z at 1"
    | .error _ => check h false "smoke: write Z at 1"
    match ← f.size with
    | .ok sz =>
      check h true "smoke: stat"
      checkEq h sz 4 "smoke: size is 4"
    | .error _ =>
      check h false "smoke: stat"
      check h false "smoke: size is 4"
    match ← f.readAt 0 4 with
    | .ok out => checkBytes h out (bytesOf "AZCD") "smoke: read back AZCD"
    | .error _ => check h false "smoke: read back AZCD"
    f.close
    removeQuiet path

-- Item 2: durability syncs succeed — fsync plus the platform's
-- data barrier (fdatasync on Linux; F_FULLFSYNC on macOS —
-- decision D16; the port's shim takes the Linux branch).
private def fileSync (h : Harness) : IO Unit := do
  let path ← scratchPath "sync"
  removeQuiet path
  match ← File.open path (oWrOnly ||| oCreat ||| oTrunc) with
  | .error e => check h false s!"smoke: sync open ({e.error})"
  | .ok f => do
    check h true "smoke: sync open"
    match ← f.writeAt 0 (bytesOf "jomodb") with
    | .ok () => check h true "smoke: write jomodb"
    | .error _ => check h false "smoke: write jomodb"
    match ← f.sync with
    | .ok () => check h true "smoke: fsync"
    | .error _ => check h false "smoke: fsync"
    match ← f.syncData with
    | .ok () => check h true "smoke: fdatasync"
    | .error _ => check h false "smoke: fdatasync"
    f.close
    removeQuiet path

-- Item 3: mutex, shared mutex, condition variable.
private def syncPrimitives (h : Harness) : IO Unit := do
  -- Plain mutex around a counter.
  let m ← Std.BaseMutex.new
  let v ← IO.mkRef 1
  m.lock
  v.set 2
  m.unlock
  checkEq h (← v.get) 2 "smoke: mutex counter"
  -- Shared mutex: a write lock sets the value; two readers hold
  -- read locks at the same time and both observe it.
  let rw ← Std.BaseSharedMutex.new
  let shared ← IO.mkRef 0
  rw.write
  shared.set 7
  rw.unlockWrite
  let seen ← IO.mkRef ([] : List Int)
  let reader : IO Unit := do
    rw.read
    let n ← shared.get
    rw.unlockRead
    seen.modify (n :: ·)
  let t1 ← IO.asTask reader Task.Priority.dedicated
  let t2 ← IO.asTask reader Task.Priority.dedicated
  match ← IO.wait t1 with
  | .ok () => pure ()
  | .error e => check h false s!"smoke: reader task 1 ({e})"
  match ← IO.wait t2 with
  | .ok () => pure ()
  | .error e => check h false s!"smoke: reader task 2 ({e})"
  let seenList ← seen.get
  check h (seenList.length == 2 && seenList.all (· == 7))
    "smoke: shared readers see 7"
  -- Condition variable: the waiter blocks until the flag is set
  -- and it is notified, then reads the payload.
  let cm ← Std.BaseMutex.new
  let cv ← Std.Condvar.new
  let ready ← IO.mkRef false
  let got ← IO.mkRef 0
  let waiter : IO Unit := do
    cm.lock
    cv.waitUntil cm do
      return (← ready.get)
    got.set 42
    cm.unlock
  let task ← IO.asTask waiter Task.Priority.dedicated
  cm.lock
  ready.set true
  cm.unlock
  cv.notifyOne
  match ← IO.wait task with
  | .ok () => pure ()
  | .error e => check h false s!"smoke: condvar waiter ({e})"
  checkEq h (← got.get) 42 "smoke: condvar payload"

-- Item 4: 8 worker tasks on a mutex-guarded counter; exact total.
private def eightThreadMutexCounter (h : Harness) : IO Unit := do
  let m ← Std.BaseMutex.new
  let counter ← IO.mkRef (0 : Int)
  let worker : IO Unit := do
    for _ in [0:25000] do
      m.lock
      counter.modify (· + 1)
      m.unlock
  let mut tasks : Array (Task (Except IO.Error Unit)) := #[]
  for _ in [0:8] do
    tasks := tasks.push (← IO.asTask worker Task.Priority.dedicated)
  for t in tasks do
    match ← IO.wait t with
    | .ok () => pure ()
    | .error e => check h false s!"smoke: counter worker ({e})"
  checkEq h (← counter.get) 200000 "smoke: counter total"

def run (h : Harness) : IO Unit := do
  positionedIo h
  fileSync h
  syncPrimitives h
  eightThreadMutexCounter h
  -- Item 5: collections/bytes and the CRC-32C test vector.
  let mut map : Std.HashMap String ByteArray := ∅
  map := map.insert "key" ⟨#[1, 2, 3]⟩
  check h (map.get? "key" == some ⟨#[1, 2, 3]⟩) "smoke: map value"
  check h (map.get? "absent" == none) "smoke: map absent"
  let mut bytes : ByteArray := ByteArray.empty
  bytes := bytes ++ ⟨#[106, 111, 109, 111]⟩  -- 'j' 'o' 'm' 'o'
  bytes := bytes ++ ⟨#[100, 98]⟩             -- 'd' 'b'
  checkEq h bytes.size 6 "smoke: bytes size"
  check h (bytes[2]! == 109 && bytes[3]! == 111) "smoke: bytes content"
  checkEq h (crc32c (bytesOf "123456789")) 0xE3069283
    "smoke: crc32c test vector"

end Test.SmokeTest
