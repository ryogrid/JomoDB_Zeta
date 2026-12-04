/-
  JomoDB — Test/SchedulerTest.lean

  Port of tests/scheduler_test.cpp (Phase 10, batch 4): the
  background scheduler — interval checkpoints, the deadlock
  sweep as a custom task (via run_task_now and via its
  interval), the no-thread configuration, prompt shutdown
  during a long interval, failing tasks with backoff, overrun
  coalescing, and WAL-poison suspension.

  Conventions, mirroring the C++ suite:
  - `openDb` opens a database through a written config file
    (the C++ `open_db`); `createInner` builds a `DbInner`
    directly from config text, as the C++ suite does for the
    no-thread scenarios.
  - Blocked lock acquisitions run on dedicated tasks with
    result slots — the established LockTest pattern (the C++
    suite's futures); worker tasks never check directly.
  - Polls use the C++ suite's deadlines (10 s for scheduler
    effects, 5 s for log lines); a failed poll records one
    failed check and the scenario continues.

  Adaptation: the C++ suite measures the prompt-shutdown
  scenarios with a wall clock around handle scope exit; here
  `DbInner.close` — the internal close `Db.destroy` runs —
  stands in for the destructor, timed the same way.
-/

import JomoDB
import Test.Harness

namespace Test.SchedulerTest

open JomoDB

/-- This suite's scratch directory. -/
private def scratchPath (name : String) : IO String :=
  Test.scratchPath "scheduler" name

private def cleanup (base : String) : IO Unit := do
  Test.removeDbFiles base
  Test.removeQuiet (base ++ ".conf")
  Test.removeQuiet (base ++ ".log")
  Test.removeQuiet (base ++ ".test.conf")

private def writeTextFile (path text : String) : IO Unit := do
  match ← File.open path
      (oRdWr ||| oCreat ||| oTrunc) with
  | .error e => throw (IO.userError s!"write {path}: {repr e.error}")
  | .ok file =>
    match ← file.writeAt 0 (Test.bytesOf text) with
    | .error e =>
      file.close
      throw (IO.userError s!"write {path}: {repr e.error}")
    | .ok () => file.close

private def readTextFile (path : String) : IO String := do
  if ← Test.pathExists path then
    match ← File.open path oRdOnly with
    | .error _ => return ""
    | .ok file =>
      let size ← match ← file.size with
        | .ok n => pure n
        | .error _ => pure 0
      let result ← file.readAt 0 size.toNat
      file.close
      match result with
      | .ok bytes => return Test.stringOf bytes
      | .error _ => return ""
  return ""

/-- Opens a database through a written config file (the C++
`open_db`). -/
private def openDb (h : Test.Harness) (base confText : String) :
    IO (Option Db) := do
  cleanup base
  let conf := base ++ ".test.conf"
  writeTextFile conf confText
  match ← Db.openWithOptions base { config_path := conf } with
  | .error e =>
    Test.check h false s!"open failed: {repr e.error}"
    return none
  | .ok db => return some db

/-- Interval checkpoint configuration with a text log (the
C++ `interval_config`). -/
private def intervalConfig (base : String) (seconds : Nat) : String :=
  "checkpoint.interval_seconds = " ++ toString seconds ++ "\n" ++
  "checkpoint.wal_threshold_bytes = 0\n" ++
  "vacuum.interval_seconds = 0\n" ++
  "vacuum.dead_percent_threshold = 0\n" ++
  "vacuum.delete_threshold = 0\n" ++
  "log.file = " ++ base ++ ".log\n"

private def segmentPath (base : String) (i : UInt64) : String :=
  base ++ ".wal." ++ (toString (10000000000 + i)).drop 1

/-- Occurrences of `needle` in `text`. -/
private def countOccurrences (text needle : String) : Nat :=
  (text.splitOn needle).length - 1

/-- Polls `probe` every 10 ms until it holds or the deadline
passes (the C++ suite's poll loops). -/
private def pollUntil (probe : IO Bool) (deadlineMs : Nat) : IO Bool := do
  let start ← IO.monoMsNow
  let mut ok ← probe
  while !ok && (← IO.monoMsNow) - start < deadlineMs do
    IO.sleep 10
    ok ← probe
  return ok

private def commitKv (h : Test.Harness) (db : Db) (key value : String) :
    IO Unit := do
  match ← db.begin with
  | .error e => Test.check h false s!"begin failed: {repr e.error}"
  | .ok parts =>
    let tx := Tx.ofParts db.txDb parts
    match ← tx.put (Test.bytesOf key) (Test.bytesOf value) with
    | .error e =>
      Test.check h false s!"put({key}) failed: {repr e.error}"
      tx.destroy
    | .ok () =>
      match ← tx.commit with
      | .error e => Test.check h false s!"commit failed: {repr e.error}"
      | .ok () => pure ()
      tx.destroy

/-! ## The deadlock-sweep rig (the C++ SweepRig) -/

private structure SweepRig where
  log : TextLog
  locks : LockManager
  scheduler : Scheduler

private def sweepRigNew (sweepIntervalMs : Nat) : IO SweepRig := do
  let log ← TextLog.open {}
  let locks ← LockManager.new
  locks.setLockWaitTimeoutMs 30000
  locks.setOnWaitCheckEnabled false
  let scheduler ← Scheduler.new log 3600000
  scheduler.registerTask
    { name := "deadlock"
      intervalMs := sweepIntervalMs
      priority := 2
      walDependent := false
      run := fun _ => do
        let victims ← locks.detectDeadlocks
        return .ok (if victims > 0 then .didWork else .idle) }
  scheduler.start
  return { log, locks, scheduler }

private abbrev Slot := IO.Ref (Option LockResult)

private def acquireAsync (lm : LockManager) (tx : TxId)
    (key : ByteArray) (mode : LockMode) : IO Slot := do
  let slot ← IO.mkRef none
  let _ ← IO.asTask (prio := .dedicated) do
    let r ← lm.acquire tx key mode
    slot.set (some r)
  return slot

private def finishedWithin (slot : Slot) (ms : UInt32) : IO Bool := do
  let mut waited : UInt32 := 0
  while waited < ms do
    if (← slot.get).isSome then return true
    IO.sleep 5
    waited := waited + 5
  return (← slot.get).isSome

/-- Both sweep scenarios' shared staging: tx1 holds "a",
tx2 holds "b", then each blocks on the other's key. -/
private def stageCycle (h : Test.Harness) (rig : SweepRig) :
    IO (Slot × Slot) := do
  let lm := rig.locks
  Test.check h ((← lm.acquire 1 (Test.bytesOf "a") .exclusive) == .granted)
    "stage: 1 X a"
  Test.check h ((← lm.acquire 2 (Test.bytesOf "b") .exclusive) == .granted)
    "stage: 2 X b"
  let f1 ← acquireAsync lm 1 (Test.bytesOf "b") .exclusive
  Test.check h (!(← finishedWithin f1 200)) "stage: f1 should block"
  let f2 ← acquireAsync lm 2 (Test.bytesOf "a") .exclusive
  return (f1, f2)

private def expectSlot (h : Test.Harness) (slot : Slot)
    (want : LockResult) (ms : UInt32) (what : String) : IO Unit := do
  if ← finishedWithin slot ms then
    match ← slot.get with
    | some got => Test.check h (got == want) s!"{what}: got {repr got}"
    | none => Test.check h false s!"{what}: no result"
  else
    Test.check h false s!"{what}: not finished within {ms} ms"

/-- The shared resolution assertions: the sweep flagged tx2
(youngest on the tie), and releasing tx2 lets tx1 in. -/
private def checkCycleResolved (h : Test.Harness) (rig : SweepRig)
    (f1 f2 : Slot) (f2Deadline : UInt32) : IO Unit := do
  expectSlot h f2 .deadlockVictim f2Deadline "cycle: f2 is the victim"
  rig.locks.releaseAll 2 #[Test.bytesOf "b"]
  expectSlot h f1 .granted 5000 "cycle: f1 granted after release"

/-! ## DbInner helpers -/

/-- Creates or reopens a DbInner from config text (the C++
`create_inner`). -/
private def createInner (h : Test.Harness) (base confText : String) :
    IO (Option DbInner) := do
  match Config.parseText confText "scheduler-test" with
  | .error e =>
    Test.check h false s!"config parse failed: {repr e}"
    return none
  | .ok config =>
    let loaded : LoadedConfig := { config, source := "scheduler-test" }
    let result ← if ← Test.pathExists base then
      DbInner.openExisting base loaded
    else
      DbInner.create base loaded
    match result with
    | .error e =>
      Test.check h false s!"inner open failed: {repr e.error}"
      return none
    | .ok inner => return some inner

private def noThreadConfig : String :=
  "checkpoint.interval_seconds = 0\n" ++
  "checkpoint.wal_threshold_bytes = 0\n" ++
  "vacuum.interval_seconds = 0\n" ++
  "vacuum.dead_percent_threshold = 0\n" ++
  "vacuum.delete_threshold = 0\n" ++
  "deadlock.detection_interval_ms = 0\n"

/-! ## Scenarios -/

private def intervalCheckpoint (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "interval"
  if let some db ← openDb h base (intervalConfig base 1) then
    commitKv h db "a" "1"
    -- Within the deadline the log must show an interval
    -- checkpoint starting and then completing.
    let logPath := base ++ ".log"
    let sawStart ← pollUntil
      (do return Test.strContains (← readTextFile logPath) "trigger=interval")
      10000
    Test.check h sawStart "no interval checkpoint start in the log"
    let sawDone ← pollUntil (do
      let text ← readTextFile logPath
      let parts := text.splitOn "trigger=interval"
      return parts.length > 1 &&
        Test.strContains (String.intercalate "trigger=interval" (parts.drop 1))
          "[checkpoint] done") 10000
    Test.check h sawDone "no [checkpoint] done after the interval start"
    let _ ← db.shutdown
    db.destroy
  cleanup base

private def sweepViaRunTaskNow (h : Test.Harness) : IO Unit := do
  let rig ← sweepRigNew 3600000
  Test.check h (← rig.scheduler.threadRunning) "sweep thread not running"
  let (f1, f2) ← stageCycle h rig
  -- With a one-hour interval nothing resolves the cycle on
  -- its own...
  Test.check h (!(← finishedWithin f2 300))
    "cycle resolved without a sweep"
  -- ...until the task is run by hand.
  match ← rig.scheduler.runTaskNow "deadlock" with
  | .error e => Test.check h false s!"run_task_now failed: {repr e.error}"
  | .ok outcome =>
    Test.check h (outcome == .didWork) "sweep run did no work"
  checkCycleResolved h rig f1 f2 5000
  rig.scheduler.stop

private def sweepViaInterval (h : Test.Harness) : IO Unit := do
  let rig ← sweepRigNew 50
  let (f1, f2) ← stageCycle h rig
  checkCycleResolved h rig f1 f2 10000
  rig.scheduler.stop

private def disabledNoThread (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "disabled"
  cleanup base
  if let some inner ← createInner h base noThreadConfig then
    Test.check h (!(← inner.scheduler.threadRunning))
      "scheduler thread runs with every trigger disabled"
    let atOpen := (← inner.metaSnapshot).lastCheckpointLsn
    Test.check h (atOpen != 0) "open published no checkpoint"
    IO.sleep 300
    Test.checkEq h (← inner.metaSnapshot).lastCheckpointLsn atOpen
      "a checkpoint ran with the thread disabled"
    Test.check h (!(← inner.scheduler.threadRunning))
      "scheduler thread started on its own"
    -- run_task_now still works with no thread behind it.
    match ← inner.scheduler.runTaskNow "checkpoint" with
    | .error e =>
      Test.check h false s!"run_task_now checkpoint failed: {repr e.error}"
    | .ok _ => pure ()
    Test.check h ((← inner.metaSnapshot).lastCheckpointLsn != atOpen)
      "run_task_now checkpoint published nothing"
    match ← inner.scheduler.runTaskNow "vacuum" with
    | .error e =>
      Test.check h false s!"run_task_now vacuum failed: {repr e.error}"
    | .ok outcome =>
      Test.check h (outcome == .idle) "vacuum on an empty db did work"
    match ← inner.scheduler.runTaskNow "nonexistent" with
    | .ok _ => Test.check h false "run_task_now on a ghost task succeeded"
    | .error e =>
      Test.check h (e.error == .invalidArgument) "ghost task error kind"
    let _ ← inner.shutdown
  cleanup base

private def runTaskNowCheckpoint (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "run-task-now"
  cleanup base
  let conf := noThreadConfig.replace "deadlock.detection_interval_ms = 0"
    "deadlock.detection_interval_ms = 100"
  if let some inner ← createInner h base conf then
    Test.check h (← inner.scheduler.threadRunning)
      "scheduler thread not running with the sweep enabled"
    let atOpen := (← inner.metaSnapshot).lastCheckpointLsn
    match ← inner.scheduler.runTaskNow "checkpoint" with
    | .error e =>
      Test.check h false s!"run_task_now checkpoint failed: {repr e.error}"
    | .ok _ => pure ()
    Test.check h ((← inner.metaSnapshot).lastCheckpointLsn != atOpen)
      "run_task_now checkpoint published nothing"
    let _ ← inner.shutdown
  cleanup base

private def shutdownDuringLongIntervalIsPrompt
    (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "prompt-shutdown"
  cleanup base
  if let some inner ← createInner h base (intervalConfig base 3600) then
    Test.check h (← inner.scheduler.threadRunning)
      "scheduler thread not running"
    let start ← IO.monoMsNow
    match ← inner.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    let elapsed := (← IO.monoMsNow) - start
    Test.check h (elapsed < 2000)
      s!"shutdown during a 3600 s interval took {elapsed} ms"
  -- Destruction without shutdown is just as prompt (the
  -- scheduler is stopped by the internal close).
  let base2 := ← scratchPath "prompt-destroy"
  cleanup base2
  let start ← IO.monoMsNow
  if let some inner ← createInner h base2 (intervalConfig base2 3600) then
    Test.check h (← inner.scheduler.threadRunning)
      "scheduler thread not running (destroy case)"
    let _ ← inner.close
  let elapsed := (← IO.monoMsNow) - start
  Test.check h (elapsed < 2000)
    s!"destroy during a 3600 s interval took {elapsed} ms"
  cleanup base
  cleanup base2

private def failingTaskKeepsSchedulerAlive (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "failing"
  cleanup base
  let logPath := base ++ ".log"
  let log ← TextLog.open { file := logPath, min_level := .debug }
  let scheduler ← Scheduler.new log 3600000
  let flakyAttempts ← IO.mkRef 0
  let healthyRuns ← IO.mkRef 0
  scheduler.registerTask
    { name := "flaky"
      intervalMs := 100
      run := fun _ => do
        flakyAttempts.modify (· + 1)
        return .error { error := .io } }
  scheduler.registerTask
    { name := "healthy"
      intervalMs := 100
      priority := 1
      run := fun _ => do
        healthyRuns.modify (· + 1)
        return .ok .didWork }
  scheduler.start
  Test.check h (← scheduler.threadRunning) "scheduler thread not running"
  let progressed ← pollUntil
    (do return (← healthyRuns.get) >= 2 && (← flakyAttempts.get) >= 1) 5000
  Test.check h progressed "healthy/flaky tasks did not run"
  Test.check h (← scheduler.threadRunning)
    "a failing task killed the scheduler"
  let logged ← pollUntil
    (do return Test.strContains (← readTextFile logPath) "task flaky failed")
    5000
  Test.check h logged "the failure was not logged"
  -- The failing task backs off: over the next second it is
  -- attempted strictly less often than the healthy one runs.
  let flakyBefore ← flakyAttempts.get
  let healthyBefore ← healthyRuns.get
  IO.sleep 1000
  let flakyDelta := (← flakyAttempts.get) - flakyBefore
  let healthyDelta := (← healthyRuns.get) - healthyBefore
  Test.check h (flakyDelta < healthyDelta)
    s!"no backoff: flaky {flakyDelta} vs healthy {healthyDelta} in 1 s"
  let start ← IO.monoMsNow
  scheduler.stop
  let elapsed := (← IO.monoMsNow) - start
  Test.check h (elapsed < 2000) s!"stop took {elapsed} ms"
  cleanup base

private def overrunCoalescing (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "overrun"
  cleanup base
  let log ← TextLog.open {}
  let scheduler ← Scheduler.new log 3600000
  let inFlight ← IO.mkRef 0
  let maxInFlight ← IO.mkRef 0
  let runs ← IO.mkRef 0
  scheduler.registerTask
    { name := "slow"
      intervalMs := 100
      run := fun _ => do
        let now ← inFlight.modifyGet (fun n => (n + 1, n + 1))
        maxInFlight.modify (fun m => max m now)
        IO.sleep 350
        inFlight.modify (· - 1)
        runs.modify (· + 1)
        return .ok .didWork }
  scheduler.start
  IO.sleep 1200
  scheduler.stop
  Test.checkEq h (← maxInFlight.get) 1 "task bodies overlapped"
  let runCount ← runs.get
  Test.check h (runCount >= 2) s!"too few runs: {runCount}"
  Test.check h (runCount <= 5) s!"overruns were not coalesced: {runCount} runs"
  cleanup base

private def walPoisonSuspendsWalTasks (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "wal-poison"
  if let some db ← openDb h base (intervalConfig base 1) then
    commitKv h db "stable" "1"
    let walSize ← Test.fileSizeOrZero (segmentPath base 1)
    Test.check h (walSize > 0) "WAL segment is empty"
    match ← db.begin with
    | .error e => Test.check h false s!"begin failed: {repr e.error}"
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.put (Test.bytesOf "phantom") (Test.bytesOf "x") with
      | .error e => Test.check h false s!"put failed: {repr e.error}"
      | .ok () => pure ()
      let _ ← capFileSize walSize
      match ← tx.commit with
      | .ok () => Test.check h false "commit over a capped WAL succeeded"
      | .error e =>
        Test.check h (e.error == .io) "commit over a capped WAL error kind"
      let _ ← restoreFileSize
      tx.destroy
    -- The scheduler notices the poisoned WAL and suspends
    -- the WAL-dependent tasks — once, not on every tick.
    let logPath := base ++ ".log"
    let suspended ← pollUntil
      (do return Test.strContains (← readTextFile logPath) "suspended") 10000
    Test.check h suspended "no suspension line in the log"
    IO.sleep 1500
    let text ← readTextFile logPath
    Test.checkEq h (countOccurrences text "suspended") 1
      "suspension logged more than once"
    match ← db.shutdown with
    | .ok () => Test.check h false "shutdown over a poisoned WAL succeeded"
    | .error e =>
      Test.check h (e.error == .io) "shutdown over a poisoned WAL error kind"
    db.destroy
  cleanup base

/-- The suite entry point. -/
def run (h : Test.Harness) : IO Unit := do
  intervalCheckpoint h
  sweepViaRunTaskNow h
  sweepViaInterval h
  disabledNoThread h
  runTaskNowCheckpoint h
  shutdownDuringLongIntervalIsPrompt h
  failingTaskKeepsSchedulerAlive h
  overrunCoalescing h
  walPoisonSuspendsWalTasks h

end Test.SchedulerTest
