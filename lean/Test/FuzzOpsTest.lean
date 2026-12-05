/-
  JomoDB_Zeta Lean port — test suite: operation-sequence
  model fuzzing (tests/fuzz_ops_test.cpp).

  A deterministic PRNG drives interleaved transactions
  against the public API; every result is checked against
  an in-memory model implementing the snapshot-isolation
  semantics of design-mvcc/01 directly (snapshot reads
  overlaid with own staged writes; delete_ decided against
  the writer's view; commit publishes in real order). The
  streaming API is driven by the same oracle, and phase
  events inject task rounds (DbInner vacuum + checkpoint +
  invariant checker), frozen-copy crash phases, and clean
  reopen phases between operations. Lock waits are avoided
  by construction (the driver tracks key ownership), so the
  only legitimate errors are NotFound, InvalidArgument, and
  TxAborted — which the model mirrors as a rollback. A
  BufferFull fails the run. All draws use the harness's
  exact std::mt19937_64 port, so every seed replays
  bit-for-bit.

  Adaptations:
  - Tx and stream handles are Type 1 in the port: they
    cannot be stored in structures, refs, or loop state.
    The driver therefore threads the three slots' handles
    explicitly through the campaign recursion, and every
    driver operation is written in continuation style,
    receiving the handle array and passing its successor
    to its continuation. The model state proper (snapshots,
    staged writes, ownership, stream models, counters) is
    all Type 0 and travels as a plain value alongside.
  - The C++ driver's globals (phase, op description, op
    history, coverage counters) live in the driver state;
    the history is kept so the first failure can dump the
    last 200 operations, as the C++ does.
  - The JOMODB_FUZZ_OPS_SEED / JOMODB_FUZZ_OPS_OPS / argv
    overrides and the JOMODB_FUZZ_OPS_TRACE echo are manual
    aids and are not ported; the default campaign (12 seeds
    x 900 ops from seed 1, then the pinned seed 14) runs in
    full.
-/
import JomoDB
import JomoDB.Stream
import Test.Harness
import Test.TreeChecker

namespace Test
namespace FuzzOpsTest

open JomoDB Test

/-- The committed state (live keys only); a snapshot has
the same shape. -/
abbrev Model := Std.TreeMap ByteArray ByteArray

/-- Staged writes: a value is a staged put, none a staged
delete. -/
abbrev Writes := Std.TreeMap ByteArray (Option ByteArray)

/-- The model of one open stream on a slot (kind 0 = put,
1 = get, 2 = scan), mirroring the C++ `OpenStream`'s
oracle state. -/
private structure StreamM where
  kind : Nat := 0
  key : ByteArray := ByteArray.empty
  assembled : ByteArray := ByteArray.empty
  written : Nat := 0
  expected : ByteArray := ByteArray.empty
  served : Nat := 0
  startB : ByteArray := ByteArray.empty
  endB : ByteArray := ByteArray.empty
  want : Array (ByteArray × ByteArray) := #[]
  cursor : Nat := 0
  positioned : Bool := false
  exhausted : Bool := false
  keyServed : Nat := 0
  valueServed : Nat := 0
deriving Inhabited

/-- One slot's model state (the C++ `Slot` minus its
handles, which travel separately). -/
private structure SlotM where
  active : Bool := false
  snapshot : Model := ∅
  writes : Writes := ∅
  lockOnly : Std.TreeMap ByteArray Unit := ∅
  stagedBytes : Nat := 0
  keyDeferred : Std.TreeMap ByteArray Bool := ∅
  stagedSource : Std.TreeMap ByteArray Int := ∅
  stream : Option StreamM := none
deriving Inhabited

/-- One slot's handles. At most one stream handle is
present, matching the model stream's kind. -/
private structure SlotH where
  tx : Option Tx := none
  put : Option PutStream := none
  get : Option GetStream := none
  scan : Option ScanStream := none

/-- The campaign's coverage counters (the C++ globals). -/
private structure Stats where
  commits : Nat := 0
  mirroredAborts : Nat := 0
  bufferFullFailures : Nat := 0
  putOpened : Nat := 0
  putFinished : Nat := 0
  deferredFinish : Nat := 0
  putAbandoned : Nat := 0
  putMultipage : Nat := 0
  getOpened : Nat := 0
  getStaged : Nat := 0
  getSpill : Nat := 0
  getChainResident : Nat := 0
  getChained : Nat := 0
  scanOpened : Nat := 0
  secondOpenRejected : Nat := 0
  exclusionRejected : Nat := 0
  commitWithOpen : Nat := 0
  crashWithStream : Nat := 0
deriving Inhabited

private structure Cfg where
  frameCount : UInt64
  segmentSize : UInt64
  vacuumMaxPages : UInt64
  vacuumMaxMs : UInt64

/-- The driver state: everything Type 0, passed by value
through the campaign's continuations. -/
private structure St where
  rng : MtRng
  stats : IO.Ref Stats
  cfg : Cfg
  seed : UInt64
  live : String
  copy : String
  db : Option Db
  committed : Model
  slots : Array SlotM
  owner : Std.TreeMap ByteArray Nat
  keys : Array ByteArray
  valueCounter : UInt64
  opsUntilEvent : Int
  opIndex : Nat
  phase : String
  opDesc : String
  history : Array String
  historyDumped : Bool

instance : Inhabited SlotH := ⟨⟨none, none, none, none⟩⟩

private def slotM (st : St) (idx : Nat) : SlotM := st.slots[idx]!
private def setSlotM (st : St) (idx : Nat) (s : SlotM) : St :=
  { st with slots := st.slots.set! idx s }
private def slotH (hs : Array SlotH) (idx : Nat) : SlotH := hs[idx]!
private def setSlotH (hs : Array SlotH) (idx : Nat)
    (s : SlotH) : Array SlotH := hs.set! idx s

private def configDesc (cfg : Cfg) : String :=
  s!"frames={cfg.frameCount} segment={cfg.segmentSize} vacuum_pages={cfg.vacuumMaxPages} vacuum_ms={cfg.vacuumMaxMs}"

/-- Records an operation outcome in the history (the C++
`note_op`). -/
private def noteOp (st : St) (note : String) : St :=
  { st with history := st.history.push s!"{st.opIndex} [{st.phase}] {st.opDesc} -> {note}" }

/-- The C++ `fail_here`: a failure line naming the seed,
phase, op and config; the first failure also dumps the
last 200 history entries. -/
private def failHere (h : Harness) (st : St) (what : String) :
    IO St := do
  IO.eprintln s!"FAIL fuzz_ops seed {st.seed} phase {st.phase} op {st.opIndex} ({st.opDesc}) config [{configDesc st.cfg}]: {what}"
  h.failures.modify (· + 1)
  if st.historyDumped then
    return st
  IO.eprintln "--- op history (last 200) ---"
  let startAt := if st.history.size > 200 then
    st.history.size - 200 else 0
  for i in [startAt:st.history.size] do
    IO.eprintln s!"  {st.history[i]!}"
  return { st with historyDumped := true }

/-- One FCHECK: a counted check, failing through
`failHere`. -/
private def fcheck (h : Harness) (st : St) (cond : Bool)
    (what : String) : IO St := do
  h.checks.modify (· + 1)
  if cond then return st
  failHere h st what

private def cleanup (base : String) : IO Unit := do
  removeDbFiles base
  removeQuiet (base ++ ".conf")
  removeQuiet (base ++ ".test.conf")

private def writeTextFile (path text : String) : IO Unit :=
  IO.FS.writeFile ⟨path⟩ text

private def readWholeFile (path : String) : IO ByteArray := do
  match ← File.open path oRdOnly with
  | .error _ => return ByteArray.empty
  | .ok f =>
    let size ← match ← f.size with
      | .ok n => pure n.toNat
      | .error _ => pure 0
    let data ← f.readAt 0 size
    f.close
    match data with
    | .ok bytes => return bytes
    | .error _ => return ByteArray.empty

private def writeWholeFile (path : String)
    (bytes : ByteArray) : IO Unit := do
  match ← File.open path (oWrOnly ||| oCreat ||| oTrunc) with
  | .error _ => return
  | .ok f =>
    let _ ← f.writeAt 0 bytes
    f.close

private def padNum (n width : Nat) : String :=
  String.ofList (List.replicate (width - (toString n).length)
    '0') ++ toString n

/-- Copies the database file, every WAL segment (index
preserved, found by directory scan: truncation may have
removed low indices), and the config file. -/
private def copyDbFiles (base copy : String) : IO Unit := do
  writeWholeFile copy (← readWholeFile base)
  let dbPath := System.FilePath.mk base
  let dir := match dbPath.parent with
    | some p => if p.toString.isEmpty then "." else p.toString
    | none => "."
  let pfx := (dbPath.fileName.getD "") ++ ".wal."
  let entries ← try System.FilePath.readDir ⟨dir⟩
    catch _ => pure #[]
  for entry in entries do
    let name := entry.fileName
    if name.toByteArray.size == pfx.toByteArray.size + 10 &&
        name.startsWith pfx then
      writeWholeFile (copy ++ ".wal." ++
        name.drop pfx.length) (← readWholeFile entry.path.toString)
  writeWholeFile (copy ++ ".test.conf")
    (← readWholeFile (base ++ ".test.conf"))

-- ------------------------------------------------------------------
-- Key and value generation.
-- ------------------------------------------------------------------

private def keyUniverse : Array ByteArray := Id.run do
  let mut keys : Array ByteArray := #[]
  for i in [0:48] do
    keys := keys.push (bytesOf ("k" ++ padNum i 2))
  keys := keys.push (bytesOf "p/a")
  keys := keys.push (bytesOf "p/b")
  keys := keys.push (bytesOf "p/c")
  keys := keys.push (bytesOf "hot-1")
  keys := keys.push (bytesOf "hot-2")
  keys := keys.push ((filled 1100 'x'.toNat.toUInt8).push
    'A'.toNat.toUInt8)
  keys := keys.push ((filled 1100 'x'.toNat.toUInt8).push
    'B'.toNat.toUInt8)
  keys := keys.push (filled 2500 'y'.toNat.toUInt8)
  return keys

/-- A deterministic value: the pattern bytes, with the
counter in the first 8 bytes when it fits (the C++
`make_value`; it draws nothing). Computed in Nat: the
0xFF mask makes it agree with the C++'s UInt64 wrap. -/
private def makeValue (counter : UInt64) (size : Nat) :
    ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in [0:size] do
    out := out.push
      ((counter.toNat * 131 + i * 7 + (i >>> 3)) &&& 0xFF).toUInt8
  if size >= 8 then
    for j in [0:8] do
      out := out.set! j
        ((counter.toNat >>> (8 * j)) &&& 0xFF).toUInt8
  return out

private def pickValueSize (rng : MtRng) (bigKeyOk : Bool) :
    IO Nat := do
  let roll := (← rng.below 100).toNat
  if roll < 55 then
    return (← rng.below 81).toNat
  if roll < 70 then
    let sizes : Array Nat := #[900, 1000, 1023, 1024, 1025, 1200]
    return sizes[(← rng.below 6).toNat]!
  if roll < 86 then
    let sizes : Array Nat := #[2000, 4032, 5000, 9000]
    return sizes[(← rng.below 4).toNat]!
  if roll < 96 then
    return 20000 + (← rng.below 25000).toNat
  return if bigKeyOk then 100000 else 9000

private def pickStreamTotal (rng : MtRng) : IO Nat := do
  let roll := (← rng.below 100).toNat
  if roll < 8 then return 0
  if roll < 28 then return (← rng.below 101).toNat
  if roll < 48 then
    let sizes : Array Nat := #[1000, 1023, 1024, 1025, 1050]
    return sizes[(← rng.below 5).toNat]!
  if roll < 63 then
    let sizes : Array Nat :=
      #[4030, 4031, 4032, 4033, 4034, 8064, 8065]
    return sizes[(← rng.below 7).toNat]!
  if roll < 85 then return 2000 + (← rng.below 18001).toNat
  return 20000 + (← rng.below 80001).toNat

private def pickChunk (rng : MtRng) (remaining : Nat) :
    IO Nat := do
  let chunks : Array Nat :=
    #[1, 3, 17, 100, 511, 1023, 1024, 1025, 4031, 4032,
      4033, 7000]
  return min chunks[(← rng.below 12).toNat]! remaining

-- ------------------------------------------------------------------
-- Model bookkeeping.
-- ------------------------------------------------------------------

private def releaseOwnership (st : St) (idx : Nat) : St :=
  Id.run do
    let s := slotM st idx
    let mut owner := st.owner
    for (key, _) in s.writes.toList do
      owner := owner.erase key
    for (key, _) in s.lockOnly.toList do
      owner := owner.erase key
    let s := { s with writes := ∅, lockOnly := ∅, keyDeferred := ∅, stagedSource := ∅, stagedBytes := 0 }
    return setSlotM { st with owner := owner } idx s

private def applyCommit (st : St) (idx : Nat) : IO St := do
  let s := slotM st idx
  let mut committed := st.committed
  for (key, value) in s.writes.toList do
    match value with
    | some v => committed := committed.insert key v
    | none => committed := committed.erase key
  st.stats.modify (fun t => { t with commits := t.commits + 1 })
  return releaseOwnership { st with committed := committed } idx

/-- Destroys the slot's stream handles (kind order: the
put stream first, as the C++ resets the OpenStream before
the Tx), then its transaction. Continuation style: the
handles are Type 1 and cannot be returned from an IO
computation. -/
private def destroySlotHandles (hs : Array SlotH) (idx : Nat)
    (k : Array SlotH → IO Unit) : IO Unit := do
  let sh := slotH hs idx
  match sh.put with
  | some ps => ps.destroy
  | none => pure ()
  match sh.get with
  | some gs => gs.destroy
  | none => pure ()
  match sh.scan with
  | some ss => ss.destroy
  | none => pure ()
  match sh.tx with
  | some tx => tx.destroy
  | none => pure ()
  k (setSlotH hs idx ⟨none, none, none, none⟩)

/-- The library rolled the transaction back (the
TxAborted contract); the model does the same. -/
private def mirrorAbort (st : St) (hs : Array SlotH)
    (idx : Nat) (k : St → Array SlotH → IO Unit) : IO Unit :=
  destroySlotHandles hs idx (fun hs => do
    let s := slotM st idx
    let st := setSlotM st idx
      { s with stream := none, active := false }
    st.stats.modify (fun t =>
      { t with mirroredAborts := t.mirroredAborts + 1 })
    k (releaseOwnership st idx) hs)

/-- Handles an error from a write operation or a commit:
`handled` runs when the error was dealt with (a mirrored
TxAborted, or a BufferFull, which fails the run on the
spot); `other` runs for anything else. -/
private def writeError (h : Harness) (st : St)
    (hs : Array SlotH) (idx : Nat) (es : ErrorState)
    (handled other : St → Array SlotH → IO Unit) : IO Unit := do
  if es.error == .txAborted then
    mirrorAbort st hs idx handled
  else if es.error == .bufferFull then
    st.stats.modify (fun t =>
      { t with bufferFullFailures := t.bufferFullFailures + 1 })
    let st ← failHere h st
      s!"unexpected BufferFull (buffer-pool exhaustion) at seed {st.seed}, op index {st.opIndex}, frame_count {st.cfg.frameCount}"
    destroySlotHandles hs idx (fun hs => do
      let s := slotM st idx
      let st := setSlotM st idx
        { s with stream := none, active := false }
      handled (releaseOwnership st idx) hs)
  else
    other st hs

/-- Handles an error from a stream call, mirroring
`writeError`; a mirrored TxAborted also notes the op. -/
private def streamError (h : Harness) (st : St)
    (hs : Array SlotH) (idx : Nat) (es : ErrorState)
    (handled other : St → Array SlotH → IO Unit) : IO Unit := do
  if es.error == .txAborted then
    mirrorAbort st hs idx
      (fun st hs => handled (noteOp st "aborted(mirrored)") hs)
  else if es.error == .bufferFull then
    st.stats.modify (fun t =>
      { t with bufferFullFailures := t.bufferFullFailures + 1 })
    let st ← failHere h st
      "unexpected BufferFull from a stream operation"
    destroySlotHandles hs idx (fun hs => do
      let s := slotM st idx
      let st := setSlotM st idx
        { s with stream := none, active := false }
      handled (releaseOwnership st idx) hs)
  else
    other st hs

/-- The value of `key` visible to the transaction: its
own latest staged entry, else the snapshot. -/
private def visibleValue (s : SlotM) (key : ByteArray) :
    Option ByteArray :=
  match s.writes.get? key with
  | some v => v
  | none => s.snapshot.get? key

/-- The scan result over [start, end) against the
transaction's view, ascending. -/
private def scanWant (s : SlotM) (startB endB : ByteArray) :
    Array (ByteArray × ByteArray) := Id.run do
  let mut view := s.snapshot
  for (key, value) in s.writes.toList do
    match value with
    | some v => view := view.insert key v
    | none => view := view.erase key
  return view.toList.filter (fun (key, _) =>
    (startB.isEmpty || key >= startB) &&
    (endB.isEmpty || key < endB)) |>.toArray

/-- Records a staged put in the model. -/
private def modelStagePut (st : St) (idx : Nat)
    (key value : ByteArray) (deferred : Bool) (source : Int) :
    St :=
  let s := slotM st idx
  let oldSize := match s.writes.get? key with
    | some (some v) => v.size
    | _ => 0
  let owner := if s.writes.contains key then st.owner
    else st.owner.insert key idx
  let s := { s with
    writes := s.writes.insert key (some value),
    lockOnly := s.lockOnly.erase key,
    stagedBytes := s.stagedBytes - oldSize + value.size,
    keyDeferred := s.keyDeferred.insert key deferred,
    stagedSource := s.stagedSource.insert key source }
  setSlotM { st with owner := owner } idx s

/-- Whether the slot's open stream refuses a regular
put/delete_ of `key`. -/
private def streamExcludes (s : SlotM) (key : ByteArray) :
    Bool :=
  match s.stream with
  | none => false
  | some os =>
    if os.kind == 0 then
      os.key == key
    else if os.kind == 2 then
      let emptyRange := !os.startB.isEmpty && !os.endB.isEmpty &&
        os.startB >= os.endB
      !emptyRange && (os.startB.isEmpty || key >= os.startB) &&
        (os.endB.isEmpty || key < os.endB)
    else
      false

private def pickSlot (st : St) (needActive : Bool) :
    IO (Option Nat) := do
  let candidates := (List.range 3).filter
    (fun i => (slotM st i).active == needActive)
  if candidates.isEmpty then return none
  let pick := candidates[(← st.rng.below
    candidates.length.toUInt64).toNat]!
  return some pick

private def pickKey (st : St) : IO ByteArray := do
  let roll := (← st.rng.below 100).toNat
  if roll < 55 then
    return st.keys[(← st.rng.below 48).toNat]!
  if roll < 65 then
    return st.keys[51 + (← st.rng.below 2).toNat]!
  if roll < 75 then
    return st.keys[53 + (← st.rng.below 3).toNat]!
  return st.keys[(← st.rng.below st.keys.size.toUInt64).toNat]!

/-- A key no other open transaction owns, drawn with up
to 8 tries; none when every draw was foreign-owned. -/
private def pickStreamKey (st : St) (idx : Nat) :
    IO (Option ByteArray) := do
  let mut result : Option ByteArray := none
  let mut tries := 0
  while result.isNone && tries < 8 do
    let key ← pickKey st
    match st.owner.get? key with
    | none => result := some key
    | some o => if o == idx then result := some key
    tries := tries + 1
  return result

private def pickScanBounds (st : St) :
    IO (ByteArray × ByteArray) := do
  match (← st.rng.below 6).toNat with
  | 0 => return (ByteArray.empty, ByteArray.empty)
  | 1 =>
    return (st.keys[(← st.rng.below 48).toNat]!, ByteArray.empty)
  | 2 =>
    return (ByteArray.empty, st.keys[(← st.rng.below 48).toNat]!)
  | 3 =>
    let a := (← st.rng.below 48).toNat
    let b := (← st.rng.below 48).toNat
    let (a, b) := if a > b then (b, a) else (a, b)
    return (st.keys[a]!, st.keys[b]!)
  | 4 =>
    let a := (← st.rng.below 48).toNat
    let b := (← st.rng.below 48).toNat
    let (a, b) := if a < b then (b, a) else (a, b)
    return (st.keys[a]!, st.keys[b]!)
  | _ => return (bytesOf "k07x", bytesOf "k09z")

-- ------------------------------------------------------------------
-- Verification helpers and the public open.
-- ------------------------------------------------------------------

private def optionsFor (st : St) : Options :=
  { frame_count := st.cfg.frameCount,
    config_path := st.live ++ ".test.conf" }

private def innerConfig (cfg : Cfg) : LoadedConfig :=
  { config := { Config.defaults with
      frame_count := cfg.frameCount
      checkpoint_interval_seconds := 0
      checkpoint_wal_threshold_bytes := 0
      vacuum_interval_seconds := 0
      vacuum_dead_percent_threshold := 0
      vacuum_delete_threshold := 0
      vacuum_max_pages := cfg.vacuumMaxPages
      vacuum_max_ms := cfg.vacuumMaxMs }
    source := "" }

private def writeConf (cfg : Cfg) (base : String) : IO Unit :=
  writeTextFile (base ++ ".test.conf")
    (s!"wal.segment_size_bytes = {cfg.segmentSize}\n" ++
     "checkpoint.interval_seconds = 0\n" ++
     "checkpoint.wal_threshold_bytes = 0\n" ++
     "vacuum.interval_seconds = 0\n" ++
     "vacuum.dead_percent_threshold = 0\n" ++
     "vacuum.delete_threshold = 0\n" ++
     "tx.lock_wait_timeout_ms = 2000\n" ++
     "memory.transaction_limit_bytes = 1000000\n")

private def openPublic (h : Harness) (st : St)
    (k : St → IO Unit) : IO Unit := do
  match ← Db.openWithOptions st.live (optionsFor st) with
  | .error es =>
    let st ← failHere h st s!"Db::open failed with error {es.error}"
    k st
  | .ok db => k { st with db := some db }

/-- A full scan through a fresh transaction on `db` must
equal the committed model exactly. -/
private def verifyFullScan (h : Harness) (st : St) (db : Db)
    (where_ : String) (k : St → IO Unit) : IO Unit := do
  let st := { st with opDesc := where_ }
  match ← db.begin with
  | .error _ =>
    let st ← fcheck h st false "verify: begin failed"
    k st
  | .ok parts =>
    let tx := Tx.ofParts db.txDb parts
    let mut st := st
    match ← tx.scanRange ByteArray.empty ByteArray.empty with
    | .error _ =>
      st ← fcheck h st false "verify: scan failed"
    | .ok entries =>
      let got := entries.map (fun e => (e.key, e.value))
      let want := st.committed.toList.toArray
      if got != want then
        let mut detail :=
          s!"verify: scan != model: got {got.size} want {want.size}"
        let mut i := 0
        let mut found := false
        while i < min got.size want.size && !found do
          if got[i]! != want[i]! then
            detail := detail ++
              s!"; first diff at index {i}: got key len {got[i]!.1.size} want key len {want[i]!.1.size}"
            found := true
          i := i + 1
        st ← failHere h st detail
    st ← fcheck h st (← tx.commit).isOk "verify: commit failed"
    tx.destroy
    k st

/-- Opens the database at `live` as a DbInner, runs the
invariant checker, and shuts it down. -/
private def checkTree (h : Harness) (st : St) (where_ : String)
    (k : St → IO Unit) : IO Unit := do
  let st := { st with opDesc := where_ }
  match ← DbInner.openExisting st.live (innerConfig st.cfg) with
  | .error _ =>
    let st ← fcheck h st false "checker: DbInner open failed"
    k st
  | .ok inner =>
    let checker ← TreeChecker.InvariantChecker.new inner
    let mut st := st
    if !(← checker.run) then
      st ← failHere h st
        s!"invariant checker: {← checker.why}"
    st ← fcheck h st (← inner.shutdown).isOk
      "checker: inner shutdown failed"
    k st

/-- Destroys only the slot's stream handles (the
transaction handle stays). -/
private def destroyStreamHandles (hs : Array SlotH)
    (idx : Nat) (k : Array SlotH → IO Unit) : IO Unit := do
  let sh := slotH hs idx
  match sh.put with
  | some ps => ps.destroy
  | none => pure ()
  match sh.get with
  | some gs => gs.destroy
  | none => pure ()
  match sh.scan with
  | some ss => ss.destroy
  | none => pure ()
  k (setSlotH hs idx { sh with put := none, get := none, scan := none })

-- ------------------------------------------------------------------
-- Basic operations. Every operation receives the driver
-- state and the handle array and ends by calling its
-- continuation with their successors.
-- ------------------------------------------------------------------

private def opBegin (h : Harness) (st : St) (hs : Array SlotH)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  match ← pickSlot st false with
  | none => k st hs
  | some idx =>
    let st := { st with opDesc := s!"begin slot {idx}" }
    match st.db with
    | none => k st hs
    | some db =>
      match ← db.begin with
      | .error es =>
        let st ← failHere h st
          s!"begin failed with error {es.error}"
        k st hs
      | .ok parts =>
        let tx := Tx.ofParts db.txDb parts
        let hs := setSlotH hs idx
          { slotH hs idx with tx := some tx }
        let s := { slotM st idx with active := true, snapshot := st.committed }
        k (noteOp (setSlotM st idx s) "ok") hs

/-- Draws a key no other open transaction owns (8 tries),
as op_put and op_delete do. -/
private def pickOwnedKey (st : St) (idx : Nat) :
    IO (Option ByteArray) := do
  let mut result : Option ByteArray := none
  let mut tries := 0
  while result.isNone && tries < 8 do
    let cand ← pickKey st
    match st.owner.get? cand with
    | none => result := some cand
    | some o => if o == idx then result := some cand
    tries := tries + 1
  return result

private def opPut (h : Harness) (st : St) (hs : Array SlotH)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  match ← pickSlot st true with
  | none => opBegin h st hs k
  | some idx =>
    match ← pickOwnedKey st idx with
    | none => k st hs
    | some key =>
      let s := slotM st idx
      let size ← pickValueSize st.rng true
      if s.stagedBytes + size > 512 * 1024 then
        k st hs
      else
        let counter := st.valueCounter + 1
        let value := makeValue counter size
        let st := { st with valueCounter := counter, opDesc := s!"put slot {idx} key-len {key.size} value {size}" }
        let excluded := streamExcludes s key
        match (slotH hs idx).tx with
        | none => k st hs
        | some tx =>
          match ← tx.put key value with
          | .error es =>
            if excluded && es.error == .invalidArgument then
              st.stats.modify (fun t => { t with
                exclusionRejected := t.exclusionRejected + 1 })
              k (noteOp st "refused(open stream)") hs
            else
              writeError h st hs idx es
                (fun st hs => k (noteOp st "aborted(mirrored)") hs)
                (fun st hs => do
                  let st ← failHere h st
                    s!"put failed with error {es.error}"
                  mirrorAbort st hs idx k)
          | .ok _ =>
            let st ← fcheck h st (!excluded)
              "put succeeded under an open stream that should have refused it"
            let deferred :=
              (slotM st idx).keyDeferred.get? key |>.getD false
            let st := modelStagePut st idx key value deferred
              (if deferred then 0 else -1)
            k (noteOp st "ok") hs

private def opGet (h : Harness) (st : St) (hs : Array SlotH)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  match ← pickSlot st true with
  | none => k st hs
  | some idx =>
    let key ← pickKey st
    let st := { st with
      opDesc := s!"get slot {idx} key-len {key.size}" }
    let want := visibleValue (slotM st idx) key
    match (slotH hs idx).tx with
    | none => k st hs
    | some tx =>
      match ← tx.get key with
      | .error es =>
        if es.error == .notFound then
          let st ← fcheck h st want.isNone
            "get: NotFound but model has a value"
          k (noteOp st "NotFound") hs
        else
          writeError h st hs idx es
            (fun st hs => k st hs)
            (fun st hs => do
              let st ← failHere h st
                s!"get failed with error {es.error}"
              mirrorAbort st hs idx k)
      | .ok v =>
        let st ← fcheck h st want.isSome
          "get: value but model has none"
        match want with
        | some w =>
          let st ← fcheck h st (v == w) "get: value mismatch"
          k (noteOp st "ok") hs
        | none => k (noteOp st "ok") hs

private def opDelete (h : Harness) (st : St) (hs : Array SlotH)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  match ← pickSlot st true with
  | none => k st hs
  | some idx =>
    match ← pickOwnedKey st idx with
    | none => k st hs
    | some key =>
      let s := slotM st idx
      let st := { st with opDesc := s!"delete slot {idx} key-len {key.size}" ++ (if key.size <= 8 then s!" key {stringOf key}" else "") }
      let existsFlag := match s.writes.get? key with
        | some v => v.isSome
        | none => st.committed.contains key
      let excluded := streamExcludes s key
      match (slotH hs idx).tx with
      | none => k st hs
      | some tx =>
        let result ← tx.delete_ key
        -- The C++ checks the stream refusal first, then
        -- FALLS THROUGH to the normal handling when the
        -- refusal did not happen (the fail is recorded and
        -- processing continues with the same result).
        let (st, refused) ← if excluded then
            match result with
            | .error es =>
              if es.error == .invalidArgument then
                st.stats.modify (fun t => { t with
                  exclusionRejected := t.exclusionRejected + 1 })
                pure (st, true)
              else
                let st ← failHere h st
                  "delete under an open stream was not refused with InvalidArgument"
                pure (st, false)
            | .ok _ =>
              let st ← failHere h st
                "delete under an open stream was not refused with InvalidArgument"
              pure (st, false)
          else
            pure (st, false)
        if refused then
          k (noteOp st "refused(open stream)") hs
        else
          match result with
          | .error es =>
            if es.error == .notFound then
              let st ← fcheck h st (!existsFlag)
                "delete: NotFound but model says it exists"
              let s := slotM st idx
              let st := if s.writes.contains key then st
                else setSlotM { st with owner := st.owner.insert key idx } idx { s with lockOnly := s.lockOnly.insert key () }
              k (noteOp st "NotFound") hs
            else
              writeError h st hs idx es
                (fun st hs => k st hs)
                (fun st hs => do
                  let st ← failHere h st
                    s!"delete failed with error {es.error}"
                  mirrorAbort st hs idx k)
          | .ok _ =>
            let st ← fcheck h st existsFlag
              "delete: succeeded but model says absent"
            let s := slotM st idx
            let owner := if s.writes.contains key then st.owner
              else st.owner.insert key idx
            let s := { s with writes := s.writes.insert key none, lockOnly := s.lockOnly.erase key, stagedSource := s.stagedSource.erase key }
            k (noteOp (setSlotM { st with owner := owner } idx s) "ok") hs

private def opScan (h : Harness) (st : St) (hs : Array SlotH)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  match ← pickSlot st true with
  | none => k st hs
  | some idx =>
    let (startB, endB) ← pickScanBounds st
    let st := { st with opDesc :=
      s!"scan slot {idx} [{stringOf startB}, {stringOf endB})" }
    let want := scanWant (slotM st idx) startB endB
    match (slotH hs idx).tx with
    | none => k st hs
    | some tx =>
      match ← tx.scanRange startB endB with
      | .error es =>
        writeError h st hs idx es
          (fun st hs => k st hs)
          (fun st hs => do
            let st ← failHere h st
              s!"scan failed with error {es.error}"
            mirrorAbort st hs idx k)
      | .ok entries =>
        let got := entries.map (fun e => (e.key, e.value))
        let st := noteOp st s!"ok {got.size} entries"
        if got == want then
          k st hs
        else
          let mut detail :=
            s!"scan: result != model: got {got.size} want {want.size}"
          let mut i := 0
          let mut found := false
          while i < min got.size want.size && !found do
            if got[i]! != want[i]! then
              detail := detail ++
                s!"; first diff at index {i}: got key len {got[i]!.1.size} want key len {want[i]!.1.size}"
              found := true
            i := i + 1
          let st ← failHere h st detail
          k st hs

private def opCommit (h : Harness) (st : St) (hs : Array SlotH)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  match ← pickSlot st true with
  | none => k st hs
  | some idx =>
    let st := { st with opDesc := s!"commit slot {idx}" }
    let s := slotM st idx
    let putOpen := match s.stream with
      | some os => os.kind == 0
      | none => false
    let readOpen := s.stream.isSome && !putOpen
    match (slotH hs idx).tx with
    | none => k st hs
    | some tx =>
      let result ← tx.commit
      if putOpen then
        st.stats.modify (fun t => { t with
          commitWithOpen := t.commitWithOpen + 1 })
        let ok := match result with
          | .error es => es.error == .txAborted
          | .ok _ => false
        let st ← fcheck h st ok
          "commit with an open put stream did not abort with TxAborted"
        mirrorAbort st hs idx
          (fun st hs => k (noteOp st "aborted(open put stream)") hs)
      else
        match result with
        | .error es =>
          writeError h st hs idx es
            (fun st hs => k st hs)
            (fun st hs => do
              let st ← failHere h st
                s!"commit failed with error {es.error}"
              mirrorAbort st hs idx k)
        | .ok _ =>
          if readOpen then
            st.stats.modify (fun t => { t with
              commitWithOpen := t.commitWithOpen + 1 })
          destroyStreamHandles hs idx (fun hs => do
            match (slotH hs idx).tx with
            | some tx => tx.destroy
            | none => pure ()
            let hs := setSlotH hs idx ⟨none, none, none, none⟩
            let s := { slotM st idx with stream := none, active := false }
            let st ← applyCommit (setSlotM st idx s) idx
            k (noteOp st "ok") hs)

private def opRollback (h : Harness) (st : St) (hs : Array SlotH)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  match ← pickSlot st true with
  | none => k st hs
  | some idx =>
    let st := { st with opDesc := s!"rollback slot {idx}" }
    match (slotH hs idx).tx with
    | none => k st hs
    | some tx =>
      let st ← fcheck h st (← tx.rollback).isOk
        "rollback failed"
      destroyStreamHandles hs idx (fun hs => do
        tx.destroy
        let hs := setSlotH hs idx ⟨none, none, none, none⟩
        let s := { slotM st idx with stream := none, active := false }
        k (noteOp (releaseOwnership (setSlotM st idx s) idx)
          "ok") hs)

private def opHotBurst (h : Harness) (st : St) (hs : Array SlotH)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  let key := st.keys[51 + (← st.rng.below 2).toNat]!
  if st.owner.contains key then
    k st hs
  else
    let burst := 1 + (← st.rng.below 5).toNat
    match st.db with
    | none => k st hs
    | some db =>
      let mut st := st
      let mut aborted := false
      for _ in [0:burst] do
        if aborted then break
        let st0 := { st with opDesc := s!"hot burst {stringOf key}" }
        match ← db.begin with
        | .error _ =>
          st ← fcheck h st0 false "hot burst: begin failed"
          aborted := true
        | .ok parts =>
          let tx := Tx.ofParts db.txDb parts
          let counter := st.valueCounter + 1
          let value := makeValue counter
            (16 + (← st.rng.below 49).toNat)
          st := { st0 with valueCounter := counter }
          match ← tx.put key value with
          | .error es =>
            st ← failHere h st
              s!"hot burst: put failed with error {es.error}"
            tx.destroy
            aborted := true
          | .ok _ =>
            let done ← tx.commit
            st ← fcheck h st done.isOk
              "hot burst: commit failed"
            if done.isOk then
              st := { st with committed :=
                st.committed.insert key value }
            tx.destroy
      if !aborted then
        st := noteOp st "ok"
      k st hs

private def opInvalid (h : Harness) (st : St) (hs : Array SlotH)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  match ← pickSlot st true with
  | none => k st hs
  | some idx =>
    let st := { st with opDesc := s!"invalid op slot {idx}" }
    match (slotH hs idx).tx with
    | none => k st hs
    | some tx =>
      let mut st := st
      match (← st.rng.below 3).toNat with
      | 0 =>
        let r ← tx.put ByteArray.empty (bytesOf "v")
        st ← fcheck h st (match r with
          | .error es => es.error == .invalidArgument
          | .ok _ => false)
          "put of empty key not InvalidArgument"
      | 1 =>
        let r ← tx.get ByteArray.empty
        st ← fcheck h st (match r with
          | .error es => es.error == .invalidArgument
          | .ok _ => false)
          "get of empty key not InvalidArgument"
      | _ =>
        let r ← tx.delete_ ByteArray.empty
        st ← fcheck h st (match r with
          | .error es => es.error == .invalidArgument
          | .ok _ => false)
          "delete of empty key not InvalidArgument"
      k st hs

-- ------------------------------------------------------------------
-- Streaming operations (design-mvcc/08).
-- ------------------------------------------------------------------

/-- An active slot for a stream operation, beginning a
transaction when none is active. -/
private def streamSlot (h : Harness) (st : St)
    (hs : Array SlotH)
    (k : St → Array SlotH → Option Nat → IO Unit) : IO Unit := do
  match ← pickSlot st true with
  | some idx => k st hs (some idx)
  | none =>
    opBegin h st hs (fun st hs => do
      k st hs (← pickSlot st true))

private def streamPutWriteSome (h : Harness) (st : St)
    (hs : Array SlotH) (idx : Nat) (calls : Nat)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  match (slotM st idx).stream with
  | some os => do
    if os.kind != 0 then k st hs
    else loop h st hs idx calls k
  | none => k st hs
where
  loop (h : Harness) (st : St) (hs : Array SlotH) (idx : Nat)
      (calls : Nat) (k : St → Array SlotH → IO Unit) :
      IO Unit := do
    match calls with
    | 0 =>
      let os := ((slotM st idx).stream).get!
      k (noteOp st s!"ok {os.written}/{os.assembled.size}") hs
    | calls + 1 => do
      let os := ((slotM st idx).stream).get!
      if os.written >= os.assembled.size then
        k (noteOp st s!"ok {os.written}/{os.assembled.size}") hs
      else
        let n ← pickChunk st.rng
          (os.assembled.size - os.written)
        match (slotH hs idx).put with
        | none => k st hs
        | some ps =>
          match ← ps.write
              (os.assembled.extract os.written
                (os.written + n)) with
          | .error es =>
            streamError h st hs idx es
              (fun st hs => k st hs)
              (fun st hs => do
                let st ← failHere h st
                  s!"stream write failed with error {es.error}"
                mirrorAbort st hs idx k)
          | .ok _ =>
            let st ← fcheck h st
              ((← ps.bytesWritten) == (os.written + n).toUInt64)
              "stream_put: bytes_written mismatch"
            let sc := slotM st idx
            let st := setSlotM st idx { sc with stream := some { os with written := os.written + n } }
            loop h st hs idx calls k

private def streamPutOpen (h : Harness) (st : St)
    (hs : Array SlotH) (idx : Nat) (onlyKey : Option ByteArray)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  let key ← match onlyKey with
    | some kk => pure (some kk)
    | none => pickStreamKey st idx
  match key with
  | none => k st hs
  | some key =>
    let total ← pickStreamTotal st.rng
    let s := slotM st idx
    if onlyKey.isNone && s.stagedBytes + total > 512 * 1024 then
      k st hs
    else
      let st := { st with opDesc :=
        s!"stream_put slot {idx} key-len {key.size} total {total}" }
      match (slotH hs idx).tx with
      | none => k st hs
      | some tx =>
        match ← tx.streamPut key with
        | .error es =>
          streamError h st hs idx es
            (fun st hs => k st hs)
            (fun st hs => do
              let st ← failHere h st
                s!"stream_put failed with error {es.error}"
              mirrorAbort st hs idx k)
        | .ok parts =>
          let ps := PutStream.ofParts tx parts
          let counter := st.valueCounter + 1
          let assembled := makeValue counter total
          let st := { st with valueCounter := counter }
          let hs := setSlotH hs idx
            { slotH hs idx with put := some ps }
          let s := slotM st idx
          let owner := if s.writes.contains key then st.owner
            else st.owner.insert key idx
          let osNew : StreamM :=
            { kind := 0, key := key, assembled := assembled }
          let lockOnly' := if s.writes.contains key
            then s.lockOnly else s.lockOnly.insert key ()
          let s := { s with stream := some osNew, lockOnly := lockOnly' }
          let st := setSlotM { st with owner := owner } idx s
          st.stats.modify (fun t => { t with
            putOpened := t.putOpened + 1,
            putMultipage := t.putMultipage +
              (if total > 4032 then 1 else 0) })
          let calls := 1 + (← st.rng.below 3).toNat
          streamPutWriteSome h (noteOp st "ok") hs idx calls k

private def streamPutFinish (h : Harness) (st : St)
    (hs : Array SlotH) (idx : Nat)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  let os := ((slotM st idx).stream).get!
  let st := { st with opDesc :=
    s!"stream finish slot {idx} total {os.assembled.size}" }
  streamPutWriteSome h st hs idx (1 <<< 20) (fun st hs => do
    match (slotM st idx).stream with
    | none => k st hs  -- the write failed and mirrored
    | some os =>
      let deferred :=
        (slotM st idx).keyDeferred.get? os.key |>.getD false
      match (slotH hs idx).put with
      | none => k st hs
      | some ps =>
        match ← ps.finish with
        | .error es =>
          streamError h st hs idx es
            (fun st hs => k st hs)
            (fun st hs => do
              let st ← failHere h st
                s!"stream finish failed with error {es.error}"
              mirrorAbort st hs idx k)
        | .ok _ =>
          st.stats.modify (fun t => { t with
            putFinished := t.putFinished + 1,
            deferredFinish := t.deferredFinish +
              (if deferred then 1 else 0) })
          ps.destroy
          let hs := setSlotH hs idx
            { slotH hs idx with put := none }
          let s := { slotM st idx with stream := none }
          let st := setSlotM st idx s
          let source := if deferred then
            (if os.assembled.size > 1024 then 2 else 0) else -1
          let st := modelStagePut st idx os.key os.assembled
            deferred source
          k (noteOp st
            (if deferred then "ok (deferred)" else "ok")) hs)

private def streamAbandonPut (h : Harness) (st : St)
    (hs : Array SlotH) (idx : Nat)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  let st := { st with opDesc := s!"stream abandon slot {idx}" }
  st.stats.modify (fun t => { t with
    putAbandoned := t.putAbandoned + 1 })
  match (slotH hs idx).put with
  | some ps => ps.destroy
  | none => pure ()
  let hs := setSlotH hs idx { slotH hs idx with put := none }
  let s := { slotM st idx with stream := none }
  let st := setSlotM st idx s
  match (slotH hs idx).tx with
  | none => k st hs
  | some tx =>
    let probe ← tx.get st.keys[0]!
    let st ← fcheck h st (match probe with
      | .error es => es.error == .txNotActive
      | .ok _ => false)
      "abandoned put stream did not abort the transaction"
    tx.destroy
    let hs := setSlotH hs idx ⟨none, none, none, none⟩
    let s := { slotM st idx with active := false }
    let st := releaseOwnership (setSlotM st idx s) idx
    k (noteOp st "aborted(mirrored)") hs

private def streamGetReadSome (h : Harness) (st : St)
    (hs : Array SlotH) (idx : Nat) (calls : Nat)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  match (slotM st idx).stream with
  | some os => do
    if os.kind != 1 then k st hs
    else loop h st hs idx calls k
  | none => k st hs
where
  loop (h : Harness) (st : St) (hs : Array SlotH) (idx : Nat)
      (calls : Nat) (k : St → Array SlotH → IO Unit) :
      IO Unit := do
    match calls with
    | 0 =>
      let os := ((slotM st idx).stream).get!
      k (noteOp st s!"ok {os.served}/{os.expected.size}") hs
    | calls + 1 => do
      let os := ((slotM st idx).stream).get!
      let wantN := 1 + (← st.rng.below 8192).toNat
      match (slotH hs idx).get with
      | none => k st hs
      | some gs =>
        match ← gs.read wantN with
        | .error es =>
          streamError h st hs idx es
            (fun st hs => k st hs)
            (fun st hs => do
              let st ← failHere h st
                s!"stream read failed with error {es.error}"
              mirrorAbort st hs idx k)
        | .ok chunk =>
          let n := chunk.size
          let remaining := os.expected.size - os.served
          let st ← fcheck h st (n == min wantN remaining)
            "stream_get: read size != min(request, remaining)"
          if n > remaining then
            k st hs
          else
            let st ← fcheck h st
              (chunk == os.expected.extract os.served
                (os.served + n))
              "stream_get: bytes mismatch"
            let sc := slotM st idx
            let st := setSlotM st idx { sc with stream := some { os with served := os.served + n } }
            if n == 0 then
              k (noteOp st
                s!"ok {os.served + n}/{os.expected.size}") hs
            else
              loop h st hs idx calls k

private def streamGetOpen (h : Harness) (st : St)
    (hs : Array SlotH) (idx : Nat) (onlyKey : Option ByteArray)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  let key ← match onlyKey with
    | some kk => pure kk
    | none => pickKey st
  let st := { st with opDesc :=
    s!"stream_get slot {idx} key-len {key.size}" }
  let want := visibleValue (slotM st idx) key
  match (slotH hs idx).tx with
  | none => k st hs
  | some tx =>
    match ← tx.streamGet key with
    | .error es =>
      if es.error == .notFound then
        let st ← fcheck h st want.isNone
          "stream_get: NotFound but model has a value"
        k (noteOp st "NotFound") hs
      else
        streamError h st hs idx es
          (fun st hs => k st hs)
          (fun st hs => do
            let st ← failHere h st
              s!"stream_get failed with error {es.error}"
            mirrorAbort st hs idx k)
    | .ok parts =>
      let gs := GetStream.ofParts tx parts
      let st ← fcheck h st want.isSome
        "stream_get: opened but model has no value"
      match want with
      | none =>
        gs.close
        gs.destroy
        k st hs
      | some w =>
        let st ← fcheck h st
          ((← gs.size) == w.size.toUInt64)
          "stream_get: size() != the bound value's size"
        let s := slotM st idx
        let staged := match s.writes.get? key with
          | some (some _) =>
            s.keyDeferred.get? key |>.getD false
          | _ => false
        let src := s.stagedSource.get? key |>.getD (-1)
        st.stats.modify (fun t => { t with getOpened := t.getOpened + 1, getStaged := t.getStaged + (if staged then 1 else 0), getSpill := t.getSpill + (if staged && src == 1 then 1 else 0), getChainResident := t.getChainResident + (if staged && src == 2 then 1 else 0), getChained := t.getChained + (if !staged && w.size > 1024 then 1 else 0) })
        let hs := setSlotH hs idx
          { slotH hs idx with get := some gs }
        let osNew : StreamM :=
          { kind := 1, expected := w, served := 0 }
        let s := { slotM st idx with stream := some osNew }
        let st := setSlotM st idx s
        let calls := 1 + (← st.rng.below 3).toNat
        streamGetReadSome h (noteOp st
          s!"ok size {w.size}") hs idx calls k

/-- The per-side read-call budget of
`streamScanReadCurrent`: unbounded for a full read (any
bound past the remaining bytes is equivalent — each read
serves at least one byte while any remain), else
1 + rng % 2. Drawn once per side, as the C++ draws it. -/
private def scanSideCalls (st : St) (fully : Bool)
    (entry : ByteArray × ByteArray) (sideIdx : Nat) :
    IO Nat := do
  if sideIdx >= 2 then
    return 0
  let want := if sideIdx == 0 then entry.1 else entry.2
  if fully then
    return want.size + 2
  return 1 + (← st.rng.below 2).toNat

/-- The scan-stream current-entry reader (the C++
`stream_scan_read_current`): reads the entry's key, then
its value, in random chunks, verifying every byte; a
past-the-end probe on each side must serve 0. Errors are
reported through `kf` rather than handled here. The
recursion runs on an explicit fuel bound (each read
serves at least one byte while any remain, so
key + value + slack is a strict bound). -/
private def scanReadGo (h : Harness) (st : St)
    (hs : Array SlotH) (idx : Nat) (fully : Bool)
    (entry : ByteArray × ByteArray) (sideIdx : Nat)
    (calls : Nat) (fuel : Nat)
    (kf : St → Array SlotH → Option ErrorState → IO Unit) :
    IO Unit := do
  match fuel with
  | 0 => kf st hs none
  | fuel + 1 =>
    if sideIdx >= 2 then
      kf st hs none
    else
      let os := ((slotM st idx).stream).get!
      let want := if sideIdx == 0 then entry.1 else entry.2
      let served := if sideIdx == 0 then os.keyServed
        else os.valueServed
      if served >= want.size then
        match (slotH hs idx).scan with
        | none => kf st hs none
        | some ss =>
          let probe ← if sideIdx == 0 then ss.readKey 16
            else ss.readValue 16
          match probe with
          | .error es => kf st hs (some es)
          | .ok chunk =>
            let st ← fcheck h st (chunk.size == 0)
              "scan read past the end served bytes"
            let nextCalls ← scanSideCalls st fully entry
              (sideIdx + 1)
            scanReadGo h st hs idx fully entry (sideIdx + 1)
              nextCalls fuel kf
      else if calls == 0 then
        let nextCalls ← scanSideCalls st fully entry
          (sideIdx + 1)
        scanReadGo h st hs idx fully entry (sideIdx + 1)
          nextCalls fuel kf
      else
        let wantN := 1 + (← st.rng.below 8192).toNat
        match (slotH hs idx).scan with
        | none => kf st hs none
        | some ss =>
          let read ← if sideIdx == 0 then ss.readKey wantN
            else ss.readValue wantN
          match read with
          | .error es => kf st hs (some es)
          | .ok chunk =>
            let n := chunk.size
            let remaining := want.size - served
            let st ← fcheck h st (n == min wantN remaining)
              "scan read size != min(request, remaining)"
            if n > remaining then
              kf st hs none
            else
              let st ← fcheck h st
                (chunk == want.extract served (served + n))
                "scan streamed bytes mismatch"
              let sc := slotM st idx
              let os' := if sideIdx == 0 then
                  { os with keyServed := served + n }
                else { os with valueServed := served + n }
              let st := setSlotM st idx
                { sc with stream := some os' }
              if !fully then
                let nextCalls ← scanSideCalls st fully entry
                  (sideIdx + 1)
                scanReadGo h st hs idx fully entry
                  (sideIdx + 1) nextCalls fuel kf
              else
                scanReadGo h st hs idx fully entry sideIdx
                  (calls - 1) fuel kf

private def streamScanReadCurrent (h : Harness) (st : St)
    (hs : Array SlotH) (idx : Nat) (fully : Bool)
    (kf : St → Array SlotH → Option ErrorState → IO Unit) :
    IO Unit := do
  let os := ((slotM st idx).stream).get!
  let entry := os.want[os.cursor - 1]!
  let calls ← scanSideCalls st fully entry 0
  scanReadGo h st hs idx fully entry 0 calls
    (entry.1.size + entry.2.size + 16) kf

private def streamScanAdvance (h : Harness) (st : St)
    (hs : Array SlotH) (idx : Nat)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  match (slotM st idx).stream with
  | none => k st hs
  | some os =>
    if os.kind != 2 then k st hs
    else
      let st := { st with opDesc :=
        s!"stream scan next slot {idx}" }
      match (slotH hs idx).scan with
      | none => k st hs
      | some ss =>
        if os.exhausted then
          match ← ss.next with
          | .error es =>
            streamError h st hs idx es
              (fun st hs => k st hs)
              (fun st hs => do
                let st ← failHere h st
                  s!"scan next failed with error {es.error}"
                mirrorAbort st hs idx k)
          | .ok b =>
            let st ← fcheck h st (!b)
              "scan next() past the end returned true"
            k (noteOp st "still exhausted") hs
        else
          match ← ss.next with
          | .error es =>
            streamError h st hs idx es
              (fun st hs => k st hs)
              (fun st hs => do
                let st ← failHere h st
                  s!"scan next failed with error {es.error}"
                mirrorAbort st hs idx k)
          | .ok false =>
            let st ← fcheck h st (os.cursor == os.want.size)
              "scan stream ended before the model's frozen view did"
            let s := slotM st idx
            let st := setSlotM st idx { s with stream := some { os with exhausted := true, positioned := false } }
            k (noteOp st "end") hs
          | .ok true =>
            let st ← fcheck h st (os.cursor < os.want.size)
              "scan stream returned an entry the model's frozen view does not have"
            if os.cursor >= os.want.size then
              k st hs
            else
              let entry := os.want[os.cursor]!
              let s := slotM st idx
              let os' := { os with positioned := true, keyServed := 0, valueServed := 0, cursor := os.cursor + 1 }
              let st := setSlotM st idx
                { s with stream := some os' }
              let ks ← ss.keySize
              let vs ← ss.valueSize
              let st ← fcheck h st (match ks with
                | .ok v => v == entry.1.size.toUInt64
                | .error _ => false) "scan key_size mismatch"
              let st ← fcheck h st (match vs with
                | .ok v => v == entry.2.size.toUInt64
                | .error _ => false) "scan value_size mismatch"
              if (match ks with | .error _ => true | .ok _ => false) || (match vs with | .error _ => true | .ok _ => false) then
                k st hs
              else
                let fully := (← st.rng.below 4) != 0
                streamScanReadCurrent h st hs idx fully
                  (fun st hs failure => do
                    match failure with
                    | none =>
                      k (noteOp st
                        s!"entry {os'.cursor}/{os'.want.size}") hs
                    | some es =>
                      streamError h st hs idx es
                        (fun st hs => k st hs)
                        (fun st hs => do
                          let st ← failHere h st
                            s!"scan read failed with error {es.error}"
                          mirrorAbort st hs idx k))

private def streamScanOpen (h : Harness) (st : St)
    (hs : Array SlotH) (idx : Nat)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  let (startB, endB) ← pickScanBounds st
  let st := { st with opDesc :=
    s!"stream_scan slot {idx} [{stringOf startB}, {stringOf endB})" }
  match (slotH hs idx).tx with
  | none => k st hs
  | some tx =>
    match ← tx.streamScanRange startB endB with
    | .error es =>
      streamError h st hs idx es
        (fun st hs => k st hs)
        (fun st hs => do
          let st ← failHere h st
            s!"stream_scan_range failed with error {es.error}"
          mirrorAbort st hs idx k)
    | .ok parts =>
      let ss := ScanStream.ofParts tx parts
      let want := scanWant (slotM st idx) startB endB
      let hs := setSlotH hs idx
        { slotH hs idx with scan := some ss }
      let osNew : StreamM := { kind := 2, startB := startB, endB := endB, want := want }
      let s := { slotM st idx with stream := some osNew }
      let st := setSlotM st idx s
      st.stats.modify (fun t => { t with
        scanOpened := t.scanOpened + 1 })
      let ks ← ss.keySize
      let st ← fcheck h st (match ks with
        | .error es => es.error == .invalidArgument
        | .ok _ => false)
        "scan key_size before the first next() not InvalidArgument"
      streamScanAdvance h (noteOp st
        s!"ok {want.size} entries") hs idx k

private def streamClose (h : Harness) (st : St)
    (hs : Array SlotH) (idx : Nat)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  let st := { st with opDesc := s!"stream close slot {idx}" }
  let os := ((slotM st idx).stream).get!
  let mut hs := hs
  if os.kind == 1 then
    match (slotH hs idx).get with
    | some gs =>
      gs.close
      gs.destroy
      hs := setSlotH hs idx { slotH hs idx with get := none }
    | none => pure ()
  else if os.kind == 2 then
    match (slotH hs idx).scan with
    | some ss =>
      ss.close
      ss.destroy
      hs := setSlotH hs idx { slotH hs idx with scan := none }
    | none => pure ()
  let s := { slotM st idx with stream := none }
  k (noteOp (setSlotM st idx s) "ok") hs

private def streamProbes (h : Harness) (st : St)
    (hs : Array SlotH) (idx : Nat)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  let st := { st with opDesc := s!"stream probes slot {idx}" }
  let os := ((slotM st idx).stream).get!
  let mut st := st
  match (slotH hs idx).tx with
  | none => k st hs
  | some tx =>
    match (← st.rng.below 3).toNat with
    | 0 =>
      let probeKey ← pickKey st
      match ← tx.streamGet probeKey with
      | .error es =>
        st ← fcheck h st (es.error == .invalidArgument)
          "second stream_get not refused"
        if es.error == .invalidArgument then
          st.stats.modify (fun t => { t with
            secondOpenRejected := t.secondOpenRejected + 1 })
      | .ok parts =>
        st ← fcheck h st false "second stream_get not refused"
        (GetStream.ofParts tx parts).destroy
    | 1 =>
      match ← tx.streamScanRange ByteArray.empty
          ByteArray.empty with
      | .error es =>
        st ← fcheck h st (es.error == .invalidArgument)
          "second stream_scan_range not refused"
        if es.error == .invalidArgument then
          st.stats.modify (fun t => { t with
            secondOpenRejected := t.secondOpenRejected + 1 })
      | .ok parts =>
        st ← fcheck h st false
          "second stream_scan_range not refused"
        (ScanStream.ofParts tx parts).destroy
    | _ =>
      let probeKey ← pickKey st
      match ← tx.streamPut probeKey with
      | .error es =>
        st ← fcheck h st (es.error == .invalidArgument)
          "second stream_put not refused"
        if es.error == .invalidArgument then
          st.stats.modify (fun t => { t with
            secondOpenRejected := t.secondOpenRejected + 1 })
      | .ok parts =>
        st ← fcheck h st false "second stream_put not refused"
        (PutStream.ofParts tx parts).destroy
    if os.kind == 0 then
      match ← tx.put os.key (bytesOf "probe") with
      | .error es =>
        st ← fcheck h st (es.error == .invalidArgument)
          "put of the put stream's key not refused"
        if es.error == .invalidArgument then
          st.stats.modify (fun t => { t with
            exclusionRejected := t.exclusionRejected + 1 })
      | .ok _ =>
        st ← fcheck h st false
          "put of the put stream's key not refused"
      match ← tx.delete_ os.key with
      | .error es =>
        st ← fcheck h st (es.error == .invalidArgument)
          "delete of the put stream's key not refused"
        if es.error == .invalidArgument then
          st.stats.modify (fun t => { t with
            exclusionRejected := t.exclusionRejected + 1 })
      | .ok _ =>
        st ← fcheck h st false
          "delete of the put stream's key not refused"
    else if os.kind == 2 then
      let mut target : Option ByteArray := none
      for key in st.keys do
        if target.isNone &&
            streamExcludes (slotM st idx) key then
          match st.owner.get? key with
          | none => target := some key
          | some o => if o == idx then target := some key
      match target with
      | some key =>
        match ← tx.put key (bytesOf "probe") with
        | .error es =>
          st ← fcheck h st (es.error == .invalidArgument)
            "in-range put under a scan stream not refused"
          if es.error == .invalidArgument then
            st.stats.modify (fun t => { t with
              exclusionRejected := t.exclusionRejected + 1 })
        | .ok _ =>
          st ← fcheck h st false
            "in-range put under a scan stream not refused"
      | none => pure ()
    k (noteOp st "ok") hs

private def opSpillPut (h : Harness) (st : St)
    (hs : Array SlotH) (k : St → Array SlotH → IO Unit) :
    IO Unit := do
  match ← pickSlot st true with
  | none => opBegin h st hs k
  | some idx =>
    let s := slotM st idx
    if s.stagedBytes > 65536 then
      k st hs
    else
      match ← pickStreamKey st idx with
      | none => k st hs
      | some key =>
        if streamExcludes s key then
          k st hs
        else
          let size := 1100000 + (← st.rng.below 900001).toNat
          let counter := st.valueCounter + 1
          let value := makeValue counter size
          let st := { st with valueCounter := counter, opDesc := s!"spill put slot {idx} key-len {key.size} value {size}" }
          match (slotH hs idx).tx with
          | none => k st hs
          | some tx =>
            match ← tx.put key value with
            | .error es =>
              writeError h st hs idx es
                (fun st hs =>
                  k (noteOp st "aborted(mirrored)") hs)
                (fun st hs => do
                  let st ← failHere h st
                    s!"spill put failed with error {es.error}"
                  mirrorAbort st hs idx k)
            | .ok _ =>
              let st := modelStagePut st idx key value true 1
              let st := noteOp st "ok"
              if (← st.rng.below 5) < 2 &&
                  (slotM st idx).stream.isNone then
                streamGetOpen h st hs idx (some key) k
              else
                k st hs

private def opStreamDeferred (h : Harness) (st : St)
    (hs : Array SlotH) (k : St → Array SlotH → IO Unit) :
    IO Unit := do
  streamSlot h st hs (fun st hs midx => do
    match midx with
    | none => k st hs
    | some idx =>
      if (slotM st idx).stream.isSome then
        k st hs
      else
        match ← pickStreamKey st idx with
        | none => k st hs
        | some key =>
          let st := { st with opDesc :=
            s!"deferred stream sequence slot {idx}" }
          let s := slotM st idx
          let afterPut : St → Array SlotH → IO Unit :=
            fun st hs => do
              if !((slotM st idx).keyDeferred.get? key
                  |>.getD false) then
                k st hs
              else
                streamPutOpen h st hs idx (some key)
                  (fun st hs => do
                    match (slotM st idx).stream with
                    | some os =>
                      if os.kind != 0 then k st hs
                      else
                        streamPutWriteSome h st hs idx
                          (1 <<< 20) (fun st hs => do
                            if (slotM st idx).stream.isNone then
                              k st hs
                            else
                              streamPutFinish h st hs idx
                                (fun st hs => do
                                  if !(slotM st idx).active || (slotM st idx).stream.isSome then
                                    k st hs
                                  else if (← st.rng.below 2)
                                      == 0 then
                                    streamGetOpen h st hs idx
                                      (some key) k
                                  else
                                    k st hs))
                    | none => k st hs)
          if !(s.keyDeferred.get? key |>.getD false) &&
              s.stagedBytes <= 65536 then
            let size := 1100000 +
              (← st.rng.below 900001).toNat
            let counter := st.valueCounter + 1
            let big := makeValue counter size
            let st := { st with valueCounter := counter }
            match (slotH hs idx).tx with
            | none => k st hs
            | some tx =>
              match ← tx.put key big with
              | .error es =>
                writeError h st hs idx es
                  (fun st hs =>
                    k (noteOp st "aborted(mirrored)") hs)
                  (fun st hs => do
                    let st ← failHere h st
                      s!"deferred sequence: spill put failed with error {es.error}"
                    mirrorAbort st hs idx k)
              | .ok _ =>
                afterPut (modelStagePut st idx key big true 1)
                  hs
          else
            afterPut st hs)

private def opStream (h : Harness) (st : St)
    (hs : Array SlotH) (k : St → Array SlotH → IO Unit) :
    IO Unit := do
  streamSlot h st hs (fun st hs midx => do
    match midx with
    | none => k st hs
    | some idx =>
      match (slotM st idx).stream with
      | none =>
        let roll := (← st.rng.below 100).toNat
        if roll < 35 then
          streamPutOpen h st hs idx none k
        else if roll < 60 then
          streamGetOpen h st hs idx none k
        else if roll < 85 then
          streamScanOpen h st hs idx k
        else
          opStreamDeferred h st hs k
      | some os =>
        let roll := (← st.rng.below 100).toNat
        if os.kind == 0 then
          if roll < 45 then
            let st := { st with opDesc :=
              s!"stream write slot {idx}" }
            let calls := 1 + (← st.rng.below 3).toNat
            streamPutWriteSome h st hs idx calls k
          else if roll < 75 then
            streamPutFinish h st hs idx k
          else if roll < 85 then
            streamAbandonPut h st hs idx k
          else
            streamProbes h st hs idx k
        else if os.kind == 1 then
          if roll < 55 then
            let st := { st with opDesc :=
              s!"stream read slot {idx}" }
            let calls := 1 + (← st.rng.below 3).toNat
            streamGetReadSome h st hs idx calls k
          else if roll < 80 then
            streamClose h st hs idx k
          else
            streamProbes h st hs idx k
        else
          if roll < 55 then
            streamScanAdvance h st hs idx k
          else if roll < 80 then
            streamClose h st hs idx k
          else
            streamProbes h st hs idx k)

-- ------------------------------------------------------------------
-- Phase events.
-- ------------------------------------------------------------------

private def resolveSlot (h : Harness) (st : St)
    (hs : Array SlotH) (idx : Nat)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  let s := slotM st idx
  if !s.active then
    k st hs
  else
    let putStreamOpen := match s.stream with
      | some os => os.kind == 0
      | none => false
    let mut abandon := false
    if putStreamOpen then
      abandon := (← st.rng.below 3) == 0
    if abandon then
      let st := { st with opDesc :=
        s!"resolve: abandon stream slot {idx}" }
      st.stats.modify (fun t => { t with
        putAbandoned := t.putAbandoned + 1 })
      destroySlotHandles hs idx (fun hs => do
        let s := { slotM st idx with stream := none, active := false }
        k (releaseOwnership (setSlotM st idx s) idx) hs)
    else if (← st.rng.below 2) == 0 then
      let st := { st with opDesc :=
        s!"resolve: commit slot {idx}" }
      match (slotH hs idx).tx with
      | none => k st hs
      | some tx =>
        let result ← tx.commit
        if putStreamOpen then
          let st ← fcheck h st (match result with
            | .error es => es.error == .txAborted
            | .ok _ => false)
            "resolve: commit with an open put stream did not abort"
          mirrorAbort st hs idx k
        else
          match result with
          | .error es =>
            writeError h st hs idx es
              (fun st hs => k st hs)
              (fun st hs => do
                let st ← failHere h st "resolve commit failed"
                mirrorAbort st hs idx k)
          | .ok _ =>
            destroyStreamHandles hs idx (fun hs => do
              tx.destroy
              let hs := setSlotH hs idx ⟨none, none, none, none⟩
              let s := { slotM st idx with stream := none, active := false }
              let st ← applyCommit (setSlotM st idx s) idx
              k st hs)
    else
      let st := { st with opDesc :=
        s!"resolve: rollback slot {idx}" }
      match (slotH hs idx).tx with
      | none => k st hs
      | some tx =>
        let st ← fcheck h st (← tx.rollback).isOk
          "resolve rollback failed"
        destroyStreamHandles hs idx (fun hs => do
          tx.destroy
          let hs := setSlotH hs idx ⟨none, none, none, none⟩
          let s := { slotM st idx with stream := none, active := false }
          k (releaseOwnership (setSlotM st idx s) idx) hs)

private def resolveAll (h : Harness) (st : St)
    (hs : Array SlotH) (k : St → Array SlotH → IO Unit) :
    IO Unit :=
  resolveSlot h st hs 0 (fun st hs =>
    resolveSlot h st hs 1 (fun st hs =>
      resolveSlot h st hs 2 k))

private def clearSlots (h : Harness) (st : St)
    (hs : Array SlotH) (k : St → Array SlotH → IO Unit) :
    IO Unit :=
  clearFrom 0 st hs k
where
  clearFrom (i : Nat) (st : St) (hs : Array SlotH)
      (k : St → Array SlotH → IO Unit) : IO Unit := do
    if i >= 3 then
      k { st with owner := ∅ } hs
    else
      destroySlotHandles hs i (fun hs => do
        let s := slotM st i
        let st := setSlotM st i { s with stream := none, active := false, writes := ∅, lockOnly := ∅, keyDeferred := ∅, stagedSource := ∅, stagedBytes := 0 }
        clearFrom (i + 1) st hs k)

private def taskPhase (h : Harness) (st : St)
    (hs : Array SlotH) (k : St → Array SlotH → IO Unit) :
    IO Unit := do
  let st := { st with phase := "task" }
  resolveAll h st hs (fun st hs => do
    match st.db with
    | none => k { st with phase := "ops" } hs
    | some db =>
      let st ← fcheck h st (← db.shutdown).isOk
        "task phase: shutdown"
      db.destroy
      let st := { st with db := none }
      let mut st := st
      match ← DbInner.openExisting st.live
          (innerConfig st.cfg) with
      | .error _ =>
        st ← fcheck h st false "task phase: inner open"
      | .ok inner =>
        st := { st with opDesc := "run_task_now vacuum" }
        st ← fcheck h st (← Scheduler.runTaskNow
          inner.scheduler "vacuum").isOk
          "task phase: vacuum task failed"
        st := { st with opDesc := "run_task_now checkpoint" }
        st ← fcheck h st (← Scheduler.runTaskNow
          inner.scheduler "checkpoint").isOk
          "task phase: checkpoint task failed"
        let checker ← TreeChecker.InvariantChecker.new inner
        if !(← checker.run) then
          st ← failHere h st
            s!"invariant checker: {← checker.why}"
        st ← fcheck h st (← inner.shutdown).isOk
          "task phase: inner shutdown"
      openPublic h st (fun st => do
        match st.db with
        | some db =>
          verifyFullScan h st db "post-task full scan"
            (fun st => k { st with phase := "ops" } hs)
        | none => k { st with phase := "ops" } hs))

/-- The arm's flush commit: the first unowned key gets
an 8-byte value committed through a fresh transaction. -/
private def armFlushCommit (h : Harness) (st : St)
    (hs : Array SlotH) (k : St → Array SlotH → IO Unit) :
    IO Unit := do
  match st.db with
  | none => k st hs
  | some db =>
    let mut st := st
    let mut done := false
    for candidate in st.keys do
      if done then break
      if st.owner.contains candidate then
        continue
      match ← db.begin with
      | .error _ => done := true
      | .ok parts =>
        let tx := Tx.ofParts db.txDb parts
        let counter := st.valueCounter + 1
        let value := makeValue counter 8
        st := { st with valueCounter := counter }
        match ← tx.put candidate value with
        | .error _ =>
          tx.destroy
          done := true
        | .ok _ =>
          match ← tx.commit with
          | .error _ =>
            tx.destroy
            done := true
          | .ok _ =>
            st := { st with committed :=
              st.committed.insert candidate value }
            tx.destroy
            done := true
    k st hs

/-- Keeps writing the armed stream until it crosses one
page payload (the publication-lag window). The fuel
bound is unreachable: every write serves at least one
byte while the assembly lasts. -/
private def armWriteUntilLag (h : Harness) (st : St)
    (hs : Array SlotH) (idx : Nat) (fuel : Nat)
    (k : St → Array SlotH → IO Unit) : IO Unit := do
  match fuel with
  | 0 =>
    match (slotM st idx).stream with
    | none => k st hs
    | some os =>
      let st ← fcheck h st (os.written > 4032)
        "arm: stream did not reach the publication-lag window"
      armFlushCommit h st hs k
  | fuel + 1 =>
    match (slotM st idx).stream with
    | none => k st hs
    | some os =>
      if os.written > 4032 then
        let st ← fcheck h st (os.written > 4032)
          "arm: stream did not reach the publication-lag window"
        armFlushCommit h st hs k
      else
        streamPutWriteSome h st hs idx 1 (fun st hs =>
          armWriteUntilLag h st hs idx fuel k)

/-- Before a crash phase, half the time: leave a put
stream half-written on some slot — written past one page
payload, so its chain really is in the publication-lag
window — then flush the WAL past its published pages
with an unrelated commit (the C++ `arm_crash_stream`). -/
private def armCrashStream (h : Harness) (st : St)
    (hs : Array SlotH) (k : St → Array SlotH → IO Unit) :
    IO Unit := do
  if (← st.rng.below 2) != 0 then
    k st hs
  else if st.slots.any (fun s => match s.stream with
      | some os => os.kind == 0
      | none => false) then
    k st hs
  else
    streamSlot h st hs (fun st hs midx => do
      match midx with
      | none => k st hs
      | some idx =>
        if (slotM st idx).stream.isSome then
          k st hs
        else
          match ← pickStreamKey st idx with
          | none => k st hs
          | some key =>
            let st := { st with opDesc :=
              s!"arm crash stream slot {idx}" }
            match (slotH hs idx).tx with
            | none => k st hs
            | some tx =>
              match ← tx.streamPut key with
              | .error es =>
                streamError h st hs idx es
                  (fun st hs => k st hs)
                  (fun st hs => do
                    let st ← failHere h st
                      s!"arm: stream_put failed with error {es.error}"
                    mirrorAbort st hs idx k)
              | .ok parts =>
                let ps := PutStream.ofParts tx parts
                let size := 20000 +
                  (← st.rng.below 25001).toNat
                let counter := st.valueCounter + 1
                let assembled := makeValue counter size
                let st := { st with valueCounter := counter }
                let hs := setSlotH hs idx
                  { slotH hs idx with put := some ps }
                let s := slotM st idx
                let owner := if s.writes.contains key
                  then st.owner else st.owner.insert key idx
                let osNew : StreamM := { kind := 0, key := key, assembled := assembled }
                let lockOnly' := if s.writes.contains key
                  then s.lockOnly else s.lockOnly.insert key ()
                let s := { s with stream := some osNew, lockOnly := lockOnly' }
                let st := setSlotM { st with owner := owner }
                  idx s
                st.stats.modify (fun t => { t with
                  putOpened := t.putOpened + 1,
                  putMultipage := t.putMultipage + 1 })
                armWriteUntilLag h (noteOp st "ok") hs idx
                  10000 k)

private def crashPhase (h : Harness) (st : St)
    (hs : Array SlotH) (k : St → Array SlotH → IO Unit) :
    IO Unit := do
  let st := { st with phase := "crash" }
  if st.slots.any (fun s => match s.stream with
      | some os => os.kind == 0 && os.written > 4032
      | none => false) then
    st.stats.modify (fun t => { t with
      crashWithStream := t.crashWithStream + 1 })
  cleanup st.copy
  copyDbFiles st.live st.copy
  let copyOpts := { optionsFor st with
    config_path := st.copy ++ ".test.conf" }
  let mut st := st
  match ← Db.openWithOptions st.copy copyOpts with
  | .error es =>
    st ← failHere h st
      s!"crash phase: copy open failed with error {es.error}"
  | .ok copyDb =>
    st ← verifyFullScanSt h st copyDb "crash copy full scan"
    st ← fcheck h st (← copyDb.shutdown).isOk
      "crash phase: copy shutdown"
    copyDb.destroy
  let savedLive := st.live
  st := { st with live := st.copy }
  checkTree h st "crash copy checker" (fun st => do
    let st := { st with live := savedLive }
    clearSlots h st hs (fun st hs => do
      match st.db with
      | some db => db.destroy
      | none => pure ()
      let st := { st with db := none, live := st.copy, copy := savedLive }
      cleanup st.copy
      openPublic h st (fun st =>
        k { st with phase := "ops" } hs)))
where
  verifyFullScanSt (h : Harness) (st : St) (db : Db)
      (where_ : String) : IO St := do
    let ref ← IO.mkRef st
    verifyFullScan h st db where_ (fun st' => ref.set st')
    ref.get

private def reopenPhase (h : Harness) (st : St)
    (hs : Array SlotH) (k : St → Array SlotH → IO Unit) :
    IO Unit := do
  let st := { st with phase := "reopen" }
  resolveAll h st hs (fun st hs => do
    match st.db with
    | none => k { st with phase := "ops" } hs
    | some db =>
      let st ← fcheck h st (← db.shutdown).isOk
        "reopen phase: shutdown"
      db.destroy
      let st := { st with db := none }
      checkTree h st "reopen checker" (fun st =>
        openPublic h st (fun st => do
          match st.db with
          | some db =>
            verifyFullScan h st db "post-reopen full scan"
              (fun st => k { st with phase := "ops" } hs)
          | none => k { st with phase := "ops" } hs)))

private def phaseEvent (h : Harness) (st : St)
    (hs : Array SlotH) (k : St → Array SlotH → IO Unit) :
    IO Unit := do
  let st := { st with opDesc := "phase event" }
  let st := noteOp st "start"
  let roll := (← st.rng.below 100).toNat
  let finish : St → Array SlotH → IO Unit :=
    fun st hs => do
      let n := 50 + (← st.rng.below 120).toNat
      k { st with opsUntilEvent := (n : Int) } hs
  if roll < 45 then
    taskPhase h st hs finish
  else if roll < 75 then
    armCrashStream h st hs (fun st hs =>
      crashPhase h st hs finish)
  else
    reopenPhase h st hs finish

private def windDown (h : Harness) (st : St)
    (hs : Array SlotH) : IO Unit := do
  let st := { st with phase := "wind-down" }
  resolveAll h st hs (fun st hs => do
    match st.db with
    | none =>
      checkTree h st "final checker" (fun st => do
        cleanup st.live
        cleanup st.copy)
    | some db =>
      verifyFullScan h st db "final full scan" (fun st => do
        let st ← fcheck h st (← db.shutdown).isOk
          "final shutdown"
        db.destroy
        checkTree h st "final checker" (fun st => do
          cleanup st.live
          cleanup st.copy)))

private def campaign (h : Harness) (st : St)
    (hs : Array SlotH) (opsLeft : Nat) : IO Unit := do
  match opsLeft with
  | 0 => windDown h st hs
  | opsLeft + 1 => do
    let st := { st with opIndex := st.opIndex + 1 }
    if (← h.failures.get) > 20 then
      return
    let st := { st with opsUntilEvent := st.opsUntilEvent - 1 }
    if st.opsUntilEvent <= 0 then
      let before ← h.failures.get
      phaseEvent h st hs (fun st hs => do
        let after ← h.failures.get
        if after != before || st.db.isNone then
          return
        campaign h st hs opsLeft)
    else
      let roll := (← st.rng.below 100).toNat
      let k : St → Array SlotH → IO Unit :=
        fun st hs => campaign h st hs opsLeft
      if roll < 8 then opBegin h st hs k
      else if roll < 34 then opPut h st hs k
      else if roll < 52 then opGet h st hs k
      else if roll < 61 then opDelete h st hs k
      else if roll < 71 then opScan h st hs k
      else if roll < 78 then opCommit h st hs k
      else if roll < 82 then opRollback h st hs k
      else if roll < 86 then opHotBurst h st hs k
      else if roll < 88 then opSpillPut h st hs k
      else if roll < 90 then opInvalid h st hs k
      else opStream h st hs k

-- ------------------------------------------------------------------
-- The campaign.
-- ------------------------------------------------------------------

private def configForSeed (seed : UInt64) : Cfg :=
  match seed % 4 with
  | 0 => { frameCount := 48, segmentSize := 16384, vacuumMaxPages := 3, vacuumMaxMs := 5 }
  | 1 => { frameCount := 128, segmentSize := 65536, vacuumMaxPages := 64, vacuumMaxMs := 10000 }
  | 2 => { frameCount := 1024, segmentSize := 16777216, vacuumMaxPages := 100000, vacuumMaxMs := 10000 }
  | _ => { frameCount := 37, segmentSize := 262144, vacuumMaxPages := 8, vacuumMaxMs := 50 }

private def runSeed (h : Harness) (stats : IO.Ref Stats)
    (seed : UInt64) (ops : Nat) : IO Unit := do
  let cfg := configForSeed seed
  let rng ← MtRng.new (seed * 0x9E3779B97F4A7C15 + 0xF022)
  let live ← scratchPath "fuzz_ops" "live"
  let copy ← scratchPath "fuzz_ops" "copy"
  let st0 : St :=
    { rng := rng, stats := stats, cfg := cfg, seed := seed,
      live := live, copy := copy, db := none, committed := ∅,
      slots := #[default, default, default], owner := ∅,
      keys := keyUniverse, valueCounter := 0,
      opsUntilEvent := 0, opIndex := 0, phase := "prologue",
      opDesc := "", history := #[], historyDumped := false }
  cleanup live
  cleanup copy
  writeConf cfg live
  openPublic h st0 (fun st => do
    match st.db with
    | none => return
    | some _ =>
      let n := 50 + (← rng.below 120).toNat
      let st := { st with opsUntilEvent := (n : Int) }
      campaign h st
        #[⟨none, none, none, none⟩, ⟨none, none, none, none⟩,
          ⟨none, none, none, none⟩] ops)
  let t ← stats.get
  IO.println s!"fuzz_ops seed {seed} done ({t.commits} commits, {t.mirroredAborts} mirrored aborts)"
  stats.modify (fun t => { t with commits := 0 })

/-- The suite entry point: 12 seeds x 900 ops from seed 1,
then the pinned regression seed 14. -/
def runFuzzOpsTest (h : Harness) : IO Unit := do
  let stats ← IO.mkRef (default : Stats)
  for s in [0:12] do
    runSeed h stats (1 + s.toUInt64) 900
    if (← h.failures.get) > 20 then break
  if (← h.failures.get) <= 20 then
    runSeed h stats 14 900
  let t ← stats.get
  IO.println s!"fuzz_ops coverage: put streams {t.putOpened} opened, {t.putFinished} finished ({t.deferredFinish} deferred), {t.putAbandoned} abandoned, {t.putMultipage} multi-page; get streams {t.getOpened} opened ({t.getStaged} staged, {t.getSpill} spill-resident, {t.getChainResident} chain-resident, {t.getChained} snapshot-chained); scan streams {t.scanOpened} opened; second opens refused {t.secondOpenRejected}; stream exclusions refused {t.exclusionRejected}; commits over an open stream {t.commitWithOpen}; crash phases with a put stream in the publication-lag window {t.crashWithStream}"

end FuzzOpsTest
end Test
