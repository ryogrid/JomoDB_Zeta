/-
The `jomodb-test` runner (Phase 10 harness): runs every
registered suite against one shared counted-check harness and
prints a per-suite line plus the total summary
("{checks} checks, {failures} failures"), exiting non-zero if
any check failed — the discipline of the C++ suites in tests/.

Suites register in `suites` below in dependency order. A suite
that throws (an IO error escaping its own checks) is recorded
as one failed check and the run continues with the next suite,
so one broken suite cannot hide the state of the others.
-/
import Test.Harness
import Test.SmokeTest
import Test.ConfigTest
import Test.PageTest
import Test.DiskTest
import Test.BufferPoolTest
import Test.TextLogTest
import Test.LogTest
import Test.FsmTest
import Test.OverflowTest
import Test.TreeTest
import Test.CheckpointTest
import Test.DbTest
import Test.BoundaryTest
import Test.TxTest
import Test.MvccTest
import Test.LockTest
import Test.MemoryTest
import Test.SpillTest
import Test.RecoveryTest
import Test.RestartTest
import Test.CrashTest
import Test.ShutdownTest
import Test.SchedulerTest
import Test.VacuumTest
import Test.ConcurrencyTest
import Test.StreamTest
import Test.ReplTest
import Test.WalFuzzTest
import Test.FuzzBytesTest
import Test.FuzzOpsTest

open Test

/-- The suite registry: (name, entry point) pairs. -/
def suites : List (String × (Harness → IO Unit)) :=
  [ ("smoke", SmokeTest.run),
    ("config", ConfigTest.run),
    ("page", PageTest.run),
    ("disk", DiskTest.run),
    ("buffer_pool", BufferPoolTest.run),
    ("text_log", TextLogTest.run),
    ("log", LogTest.run),
    ("fsm", FsmTest.run),
    ("overflow", OverflowTest.run),
    ("tree", TreeTest.run),
    ("checkpoint", CheckpointTest.run),
    ("db", DbTest.run),
    ("boundary", BoundaryTest.run),
    ("tx", TxTest.run),
    ("mvcc", MvccTest.run),
    ("lock", LockTest.run),
    ("memory", MemoryTest.run),
    ("spill", SpillTest.run),
    ("recovery", RecoveryTest.run),
    ("restart", RestartTest.run),
    ("crash", CrashTest.run),
    ("shutdown", ShutdownTest.run),
    ("scheduler", SchedulerTest.run),
    ("vacuum", VacuumTest.run),
    ("concurrency", ConcurrencyTest.run),
    ("stream", StreamTest.runStreamTest),
    ("repl", ReplTest.runReplTest),
    ("wal_fuzz", WalFuzzTest.runWalFuzzTest),
    ("fuzz_bytes", FuzzBytesTest.runFuzzBytesTest),
    ("fuzz_ops", FuzzOpsTest.runFuzzOpsTest) ]

/-- Runs every registered suite (the no-argument path). -/
def runSuites : IO UInt32 := do
  let h ← Harness.new
  for (name, run) in suites do
    let checksBefore ← h.checks.get
    let failuresBefore ← h.failures.get
    try
      run h
    catch e =>
      check h false s!"{name}: suite threw an exception: {e}"
    let checks ← h.checks.get
    let failures ← h.failures.get
    IO.println s!"{name}: {checks - checksBefore} checks, \
      {failures - failuresBefore} failures"
  let checks ← h.checks.get
  let failures ← h.failures.get
  IO.println s!"{checks} checks, {failures} failures"
  return if failures == 0 then 0 else 1

/-- Entry point. With `crash-helper` as the first argument
the binary acts as the crash suite's helper process (the
port's replacement for the C++ `jomodb-crash-helper`
binary; see Test/CrashTest.lean). -/
def main (args : List String) : IO UInt32 := do
  match args with
  | "crash-helper" :: rest => CrashTest.helperMain rest
  | "fuzz-bytes-exercise" :: base :: mode :: _ =>
    FuzzBytesTest.exerciseMain base mode.toNat!
  | _ => runSuites
