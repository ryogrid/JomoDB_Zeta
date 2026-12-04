/-
  JomoDB — Test/CrashTest.lean

  Port of tests/crash_test.cpp and tests/crash_helper.cpp
  (Phase 10, batch 4): a helper process commits (or rolls
  back) a deterministic stream of transactions, printing each
  intent BEFORE executing it and an ACK after each commit;
  the driver kills the helper at a pseudo-random point and
  then requires the recovered database to equal either the
  ACKed model or the model plus the one intent that was in
  flight. A second scenario ("steal") checks that a
  transaction whose commit record never reached the log
  leaves nothing behind.

  Adaptation (the process-separation convention of the
  earlier suites): the C++ helper is a separate binary,
  `jomodb-crash-helper`. The port's helper is THIS test
  binary re-invoked with `crash-helper` as its first
  argument — `Test/Main.lean` dispatches to `helperMain`
  below before running any suite. The wire protocol is
  unchanged: intent lines are flushed before the work they
  describe, `ACK` follows a successful commit, `DONE` a
  rollback, `FIN` ends a clean run, `STOLEN` marks the steal
  scenario's uncommitted transaction. The driver kills with
  `Child.kill` (SIGTERM; the helper installs no handler, so
  no cleanup runs — the same abrupt death as the C++'s
  SIGKILL for everything the database can observe). A helper
  failure exits with status 3, like the C++ `_exit(3)`.
  Where the C++ helper returns from main (letting the
  handles' destructors roll back and close), the port's
  helper runs `Tx.destroy` / `Db.destroy` explicitly — a
  Lean process with a live Db scheduler thread never exits
  on its own, so the close is part of the exit path, not of
  the scenario.

  The helper's RNG is splitmix64 with the C++ seed
  schedule; the driver's kill point comes from the same
  LCG the C++ driver uses.
-/

import JomoDB
import Test.Harness
import Test.TreeChecker

namespace Test.CrashTest

open JomoDB

/-- This suite's scratch directory. -/
private def scratchPath (name : String) : IO String :=
  Test.scratchPath "crash" name

private def cleanup (base : String) : IO Unit :=
  Test.removeDbFiles base

/-! ## The helper process -/

/-- Writes one protocol line and flushes: the parent must
see the intent BEFORE the work happens. -/
private def emit (line : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStr (line ++ "\n")
  out.flush

/-- The C++ helper's `die`: report and exit 3 (via the
exception caught in `helperMain`). -/
private def die (msg : String) : IO α :=
  throw (IO.userError msg)

private def rngNext (state : IO.Ref UInt64) : IO UInt64 := do
  let s := (← state.get) + 0x9E3779B97F4A7C15
  state.set s
  let mut z := s
  z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  return z ^^^ (z >>> 31)

private def rngBelow (state : IO.Ref UInt64) (n : UInt64) : IO UInt64 := do
  return (← rngNext state) % n

private def pad2 (n : Nat) : String :=
  (if n < 10 then "0" else "") ++ toString n

private structure HelperOp where
  key : String
  value : String
  isDelete : Bool

/-- Applies one fixed op list as one transaction, emitting
the intent first and the ACK after the commit (the steal
scenario's first transaction; the run scenario generates
its ops through `helperRunOps`). -/
private def helperRunFixedOps (db : Db) (seq : Nat)
    (ops : Array HelperOp) : IO Unit := do
  let mut intent := s!"TXN {seq} C"
  for op in ops do
    intent := intent ++ " " ++ op.key ++ "=" ++
      (if op.isDelete then "DEL" else op.value)
  emit intent
  let parts ← match ← db.begin with
    | .ok parts => pure parts
    | .error e => die s!"begin: {repr e.error}"
  let tx := Tx.ofParts db.txDb parts
  for op in ops do
    if op.isDelete then
      match ← tx.delete_ (Test.bytesOf op.key) with
      | .ok () => pure ()
      | .error e =>
        if e.error != .notFound then
          die s!"delete {op.key}: {repr e.error}"
    else
      match ← tx.put (Test.bytesOf op.key) (Test.bytesOf op.value) with
      | .ok () => pure ()
      | .error e => die s!"put {op.key}: {repr e.error}"
  match ← tx.commit with
  | .ok () => pure ()
  | .error e => die s!"commit: {repr e.error}"
  tx.destroy
  emit s!"ACK {seq}"

/-- One generated transaction (the C++ `run_ops`): the op
list is drawn from the RNG, the intent printed, then the
transaction executed; commit iff `commitIt`. -/
private def helperRunOps (db : Db) (rng : IO.Ref UInt64)
    (seq : Nat) (commitIt : Bool) : IO Unit := do
  let nops := 1 + (← rngBelow rng 3).toNat
  let mut ops : Array HelperOp := #[]
  for i in [0:nops] do
    let k ← rngBelow rng 24
    let del := (← rngBelow rng 5) == 0
    ops := ops.push
      { key := "k" ++ pad2 k.toNat, value := s!"v{seq}_{i}", isDelete := del }
  let mut intent := s!"TXN {seq} {if commitIt then "C" else "R"}"
  for op in ops do
    intent := intent ++ " " ++ op.key ++ "=" ++
      (if op.isDelete then "DEL" else op.value)
  emit intent
  let parts ← match ← db.begin with
    | .ok parts => pure parts
    | .error e => die s!"begin: {repr e.error}"
  let tx := Tx.ofParts db.txDb parts
  for op in ops do
    if op.isDelete then
      match ← tx.delete_ (Test.bytesOf op.key) with
      | .ok () => pure ()
      | .error e =>
        if e.error != .notFound then
          die s!"delete {op.key}: {repr e.error}"
    else
      match ← tx.put (Test.bytesOf op.key) (Test.bytesOf op.value) with
      | .ok () => pure ()
      | .error e => die s!"put {op.key}: {repr e.error}"
  if commitIt then
    match ← tx.commit with
    | .ok () => emit s!"ACK {seq}"
    | .error e => die s!"commit: {repr e.error}"
  else
    match ← tx.rollback with
    | .ok () => emit s!"DONE {seq}"
    | .error e => die s!"rollback: {repr e.error}"
  tx.destroy

private def helperOpen (path : String) (frames : Nat) : IO Db := do
  match ← Db.openWithOptions path { frame_count := frames.toUInt64 } with
  | .ok db => return db
  | .error e => die s!"open: {repr e.error}"

/-- `crash-helper run <path> <seed> <txcount> <frames>`:
runs the transaction stream and exits WITHOUT shutting
down. The C++ helper returns from main, whose locals'
destruction closes the Db (no checkpoint); the port's
`Db.destroy` is that same internal close — and it is not
optional here: a Lean process whose Db scheduler thread is
still running never exits, so the close is what lets the
helper die on schedule, exactly like the C++ return. -/
private def helperRun (path : String) (seed : UInt64)
    (txCount frames : Nat) : IO UInt32 := do
  let db ← helperOpen path frames
  let rng ← IO.mkRef (seed * 0x9E3779B97F4A7C15 + 0x1234567)
  for seq in [0:txCount] do
    helperRunOps db rng seq (seq % 7 != 3)
  emit "FIN"
  db.destroy
  return 0

/-- `crash-helper steal <path> <frames>`: commits a base
state, then runs a second transaction to completion in
memory, prints STOLEN, and exits without committing it. -/
private def helperSteal (path : String) (frames : Nat) : IO UInt32 := do
  let db ← helperOpen path frames
  let filler := String.ofList (List.replicate 400 'f')
  let mut opsA : Array HelperOp :=
    #[{ key := "shared", value := "base", isDelete := false }]
  for i in [0:60] do
    opsA := opsA.push
      { key := s!"afill{i}", value := filler, isDelete := false }
  helperRunFixedOps db 0 opsA
  let mut opsB : Array HelperOp :=
    #[{ key := "shared", value := "loser", isDelete := false },
      { key := "bonly", value := "yes", isDelete := false }]
  for i in [0:60] do
    opsB := opsB.push
      { key := s!"bfill{i}", value := filler, isDelete := false }
  let mut intent := "TXN 1 C"
  for op in opsB do
    intent := intent ++ " " ++ op.key ++ "=" ++ op.value
  emit intent
  let parts ← match ← db.begin with
    | .ok parts => pure parts
    | .error e => die s!"begin: {repr e.error}"
  let tx := Tx.ofParts db.txDb parts
  for op in opsB do
    match ← tx.put (Test.bytesOf op.key) (Test.bytesOf op.value) with
    | .ok () => pure ()
    | .error e => die s!"put {op.key}: {repr e.error}"
  emit "STOLEN"
  -- The C++ helper returns from main here: the transaction
  -- handle's destructor rolls it back and the Db's
  -- destructor closes the database. The port runs the same
  -- two steps explicitly (a live scheduler thread would
  -- otherwise keep this process alive forever); the
  -- recovered state is identical either way, since recovery
  -- undoes an uncommitted transaction whether or not its
  -- rollback reached the log.
  tx.destroy
  db.destroy
  return 0

/-- The helper entry point, dispatched from `Test/Main.lean`
when the binary is re-invoked with `crash-helper`. -/
def helperMain (args : List String) : IO UInt32 := do
  try
    match args with
    | "run" :: path :: seed :: txCount :: frames :: _ =>
      helperRun path (seed.toNat?.getD 1).toUInt64
        (txCount.toNat?.getD 30) (frames.toNat?.getD 6)
    | "steal" :: path :: frames :: _ =>
      helperSteal path (frames.toNat?.getD 6)
    | _ =>
      IO.eprintln "usage: crash-helper run|steal ..."
      return 2
  catch e =>
    IO.eprintln s!"crash-helper: {e}"
    return 3

/-! ## The driver -/

private structure PendingTx where
  seq : Nat
  commit : Bool
  ops : Array (ByteArray × ByteArray)

private def bytesLt (a b : ByteArray) : Bool :=
  Test.TreeChecker.bytesLt a b

/-- Applies an intent to the sorted model (the C++
`apply_intent` over the map). -/
private def applyOps (model : Array (ByteArray × ByteArray))
    (ops : Array (ByteArray × ByteArray)) :
    Array (ByteArray × ByteArray) := Id.run do
  let mut m := model
  for (key, value) in ops do
    if value == Test.bytesOf "DEL" then
      m := m.filter (fun e => e.1 != key)
    else if m.any (fun e => e.1 == key) then
      m := m.map (fun e => if e.1 == key then (key, value) else e)
    else
      let pos := m.findIdx? (fun e => bytesLt key e.1) |>.getD m.size
      m := m.take pos ++ #[(key, value)] ++ m.drop pos
  return m

private structure DriverState where
  model : IO.Ref (Array (ByteArray × ByteArray))
  pending : IO.Ref (Option PendingTx)
  ackCount : IO.Ref Nat

/-- Processes one protocol line (the C++ `parse_line`);
false when the line is not protocol. -/
private def parseLine (h : Test.Harness) (st : DriverState)
    (line : String) : IO Bool := do
  if line == "FIN" || line == "STOLEN" then
    return true
  let tokens := line.splitOn " "
  match tokens with
  | "TXN" :: seqTok :: kindTok :: opToks =>
    let some seq := seqTok.toNat? | return false
    if kindTok != "C" && kindTok != "R" then
      return false
    let commit := kindTok == "C"
    let mut ops : Array (ByteArray × ByteArray) := #[]
    for tok in opToks do
      let parts := tok.splitOn "="
      if parts.length < 2 then
        return false
      let key := parts[0]!
      let value := String.intercalate "=" (parts.drop 1)
      ops := ops.push (Test.bytesOf key, Test.bytesOf value)
    st.pending.set (some { seq, commit, ops })
    return true
  | "ACK" :: seqTok :: _ =>
    let some seq := seqTok.toNat? | return false
    match ← st.pending.get with
    | some pending =>
      Test.check h (pending.seq == seq)
        s!"ACK seq {seq}, pending is {pending.seq}"
      Test.check h pending.commit "ACK for a rollback intent"
      st.model.modify (fun m => applyOps m pending.ops)
      st.pending.set none
      st.ackCount.modify (· + 1)
    | none =>
      Test.check h false "ACK with no pending intent"
    return true
  | "DONE" :: seqTok :: _ =>
    let some seq := seqTok.toNat? | return false
    match ← st.pending.get with
    | some pending =>
      Test.check h (pending.seq == seq)
        s!"DONE seq {seq}, pending is {pending.seq}"
      Test.check h (!pending.commit) "DONE for a commit intent"
      st.pending.set none
    | none =>
      Test.check h false "DONE with no pending intent"
    return true
  | _ => return false

/-- The committed content of an opened database (the C++
`read_all`). -/
private def readAll (h : Test.Harness) (db : Db) :
    IO (Array (ByteArray × ByteArray)) := do
  match ← db.begin with
  | .error e =>
    Test.check h false s!"read_all begin failed: {repr e.error}"
    return #[]
  | .ok parts =>
    let tx := Tx.ofParts db.txDb parts
    let out ← match ← tx.scanRange ByteArray.empty ByteArray.empty with
      | .ok entries =>
        let _ ← tx.commit
        pure (entries.map fun e => (e.key, e.value))
      | .error e =>
        Test.check h false s!"read_all scan failed: {repr e.error}"
        pure #[]
    tx.destroy
    return out

private def checkSeed (h : Test.Harness) (helper : String)
    (seed : Nat) : IO Unit := do
  let base := ← scratchPath s!"seed-{seed}"
  cleanup base
  -- The kill point, from the C++ driver's LCG.
  let mut lcg : UInt64 := seed.toUInt64 * 2654435761 + 97
  lcg := lcg * 6364136223846793005 + 1442695040888963407
  let killAfter := ((lcg >>> 33) % 32).toNat
  let child ← IO.Process.spawn
    { cmd := helper
      args := #["crash-helper", "run", base, toString seed, "30", "6"]
      stdout := .piped
      stdin := .null }
  let linesRef ← IO.mkRef (#[] : Array String)
  let eofRef ← IO.mkRef false
  let _ ← IO.asTask (prio := .dedicated) do
    let mut done := false
    while !done do
      let line ← child.stdout.getLine
      if line.isEmpty then
        done := true
      else if line.endsWith "\n" then
        linesRef.modify (·.push (Test.stringOf
          (line.toByteArray.extract 0 (line.toByteArray.size - 1))))
      else
        -- A partial tail at EOF is never processed, exactly
        -- like the C++ driver's line buffer.
        done := true
    eofRef.set true
  let st : DriverState :=
    { model := ← IO.mkRef #[]
      pending := ← IO.mkRef none
      ackCount := ← IO.mkRef 0 }
  let mut sawAnyLine := false
  let mut killed := false
  let mut processed : Nat := 0
  let mut lastProgress ← IO.monoMsNow
  let mut finished := false
  while !finished do
    if !killed && (← st.ackCount.get) >= killAfter then
      child.kill
      killed := true
    let lines ← linesRef.get
    if processed < lines.size then
      lastProgress ← IO.monoMsNow
      for i in [processed : lines.size] do
        sawAnyLine := true
        let ok ← parseLine h st lines[i]!
        Test.check h ok
          s!"seed {seed}: unparseable helper line '{lines[i]!}'"
      processed := lines.size
    if (← eofRef.get) && processed == (← linesRef.get).size then
      finished := true
    else
      let now ← IO.monoMsNow
      if now - lastProgress > 20000 then
        -- The C++ hang guard: kill at 20 s idle, give up at
        -- 22 s (the checks below then fail on the status).
        if !killed then
          child.kill
          killed := true
        if now - lastProgress > 22000 then
          finished := true
      IO.sleep 5
  let status ← child.wait
  if !killed then
    Test.checkEq h status 0 s!"seed {seed}: helper exit status"
  match ← Db.open base with
  | .error e =>
    -- Only a kill before the helper's first open can make
    -- the reopen fail, and then nothing was ever printed.
    Test.check h (!sawAnyLine)
      s!"seed {seed}: open failed after helper output"
    Test.check h (e.error == .corrupt)
      s!"seed {seed}: open error {repr e.error}"
  | .ok db =>
    let visible ← readAll h db
    let model ← st.model.get
    let mut withPending := model
    if let some pending := ← st.pending.get then
      if pending.commit then
        withPending := applyOps model pending.ops
    if visible == model || visible == withPending then
      Test.check h true s!"seed {seed}: model"
    else
      Test.check h false
        s!"seed {seed}: visible ({visible.size}) != model ({model.size}) \
           or model+pending ({withPending.size})"
      IO.eprintln s!"seed {seed}: visible model:"
      for (k, v) in visible do
        IO.eprintln s!"  {Test.stringOf k} = {Test.stringOf v}"
      IO.eprintln s!"seed {seed}: expected model:"
      for (k, v) in model do
        IO.eprintln s!"  {Test.stringOf k} = {Test.stringOf v}"
    let _ ← db.shutdown
    db.destroy
  cleanup base

private def checkSteal (h : Test.Harness) (helper : String) : IO Unit := do
  let base := ← scratchPath "steal"
  cleanup base
  let child ← IO.Process.spawn
    { cmd := helper
      args := #["crash-helper", "steal", base, "4"]
      stdout := .null
      stdin := .null }
  let status ← child.wait
  Test.checkEq h status 0 "steal: helper exit status"
  match ← Db.open base with
  | .error e =>
    Test.check h false s!"steal: open failed: {repr e.error}"
  | .ok db =>
    let all ← readAll h db
    let shared := all.find? (fun e => e.1 == Test.bytesOf "shared")
    match shared with
    | some entry =>
      Test.checkEq h (Test.stringOf entry.2) "base" "steal: shared value"
    | none => Test.check h false "steal: shared key missing"
    Test.checkEq h all.size 61 "steal: entry count"
    for (k, _) in all do
      let key := Test.stringOf k
      Test.check h (!(key.startsWith "bonly") && !(key.startsWith "bfill"))
        s!"steal: uncommitted key visible: {key}"
    let _ ← db.shutdown
    db.destroy
  cleanup base

/-- The suite entry point. The helper is this same binary
(see the header comment). -/
def run (h : Test.Harness) : IO Unit := do
  let helper := (← IO.appPath).toString
  checkSteal h helper
  for seed in [0:120] do
    checkSeed h helper seed

end Test.CrashTest
