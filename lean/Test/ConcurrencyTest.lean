/-
  JomoDB — Test/ConcurrencyTest.lean

  Port of tests/concurrency_test.cpp (Phase 10, batch 4;
  the FCW and chain-free scenarios re-ported with the FCW
  adoption): multi-threaded stress with a history-checked
  model, same-key contention with prompt snapshot reads, a
  two-writer first-committer-wins race, the
  deferred-chain-free reader race, a pre-seeded key storm
  under a tiny buffer pool, and a multi-threaded
  LogManager append/flush workload with watermark
  invariants.

  Conventions, mirroring the C++ suite:
  - Values are 24-byte records: counter (u64 LE) at 0,
    writer id (u64 LE) at 8, a deleted flag at 16, and the
    counter's low byte repeated over 17..24 — a torn or
    foreign value fails to decode.
  - Every committed transaction appends its writes (with the
    read basis each write was computed from) and its reads
    to a mutex-guarded history; `checkHistoryAndModel`
    replays the C++ suite's witnesses over it and derives
    the expected final model.
  - Worker tasks never touch the harness directly (the
    LockTest convention): failures are recorded into a
    mutex-guarded log and reported by the main task, and
    shared counters are mutex-guarded — plain `IO.Ref`
    updates are not atomic across tasks.
  - Per-thread randomness is MT19937-64, bit for bit the
    C++ suite's generator (copied from TreeTest's port).

  Adaptations: `std::this_thread::yield` in retry/spin
  loops becomes `IO.sleep 1`; the contention scenario's
  read-latency bound (100 ms in the C++) is measured with
  the millisecond clock, so it is checked as `< 100` ms on
  that clock. Scenario sizes, thread counts, seeds and
  operation mixes are the C++ defaults (the harness passes
  no argv overrides).
-/

import JomoDB
import Std.Sync
import Test.Harness
import Test.TreeChecker

namespace Test.ConcurrencyTest

open JomoDB

/-- This suite's scratch directory. -/
private def scratchPath (name : String) : IO String :=
  Test.scratchPath "concurrency" name

private def cleanup (base : String) : IO Unit :=
  Test.removeDbFiles base

private def bytesOf (s : String) : ByteArray := Test.bytesOf s
private def stringOf (b : ByteArray) : String := Test.stringOf b
private def bytesLt (a b : ByteArray) : Bool := Test.TreeChecker.bytesLt a b
private def bytesCmp (a b : ByteArray) : Ordering :=
  Test.TreeChecker.bytesCmp a b

/-! ## Shared-state primitives -/

/-- A mutex-guarded failure log: worker tasks record, the
main task reports (one failed check per entry). -/
private structure FailLog where
  mutex : Std.BaseMutex
  messages : IO.Ref (Array String)

private def failLogNew : IO FailLog := do
  return { mutex := ← Std.BaseMutex.new, messages := ← IO.mkRef #[] }

/-- Runs `k` under a base mutex (the port's own withLock
pattern: BaseMutex has lock/unlock but no dot-notation
withLock on its opaque type). -/
private def withMutex (m : Std.BaseMutex) (k : IO α) : IO α := do
  m.lock
  try k finally m.unlock

private def flFail (fl : FailLog) (msg : String) : IO Unit :=
  withMutex fl.mutex (fl.messages.modify (·.push msg))

private def drainFails (h : Test.Harness) (fl : FailLog) : IO Unit := do
  let msgs ← withMutex fl.mutex do
    let msgs ← fl.messages.get
    fl.messages.set #[]
    return msgs
  for msg in msgs do
    Test.check h false msg

/-- A mutex-guarded counter (the C++ suite's atomics). -/
private structure ACounter where
  mutex : Std.BaseMutex
  value : IO.Ref UInt64

private def aCounterNew (init : UInt64 := 0) : IO ACounter := do
  return { mutex := ← Std.BaseMutex.new, value := ← IO.mkRef init }

private def aInc (c : ACounter) : IO Unit :=
  withMutex c.mutex (c.value.modify (· + 1))

private def aGet (c : ACounter) : IO UInt64 :=
  withMutex c.mutex (c.value.get)

private def aFetchAdd (c : ACounter) : IO UInt64 :=
  withMutex c.mutex (c.value.modifyGet (fun n => (n, n + 1)))

private def aStore (c : ACounter) (v : UInt64) : IO Unit :=
  withMutex c.mutex (c.value.set v)

/-! ## MT19937-64 (copied from TreeTest's port) -/

private structure Rng where
  mt : IO.Ref (Array UInt64)
  index : IO.Ref Nat

private def rngNew (seed : UInt64) : IO Rng := do
  let mt ← IO.mkRef (Array.replicate 312 (0 : UInt64))
  let index ← IO.mkRef 312
  let mut a := (Array.replicate 312 (0 : UInt64)).set! 0 seed
  for i in [1:312] do
    let prev := a[i - 1]!
    a := a.set! i
      ((6364136223846793005 : UInt64) * (prev ^^^ (prev >>> 62)) + i.toUInt64)
  mt.set a
  return { mt, index }

private def rngTwist (r : Rng) : IO Unit := do
  let mut a ← r.mt.get
  for i in [0:312] do
    let x := (a[i]! &&& 0xFFFFFFFF80000000) |||
      (a[(i + 1) % 312]! &&& 0x7FFFFFFF)
    let mut xa := x >>> 1
    if x &&& 1 != 0 then
      xa := xa ^^^ 0xB5026F5AA96619E9
    a := a.set! i (a[(i + 156) % 312]! ^^^ xa)
  r.mt.set a
  r.index.set 0

private def rngNext (r : Rng) : IO UInt64 := do
  if (← r.index.get) >= 312 then
    rngTwist r
  let i ← r.index.get
  r.index.set (i + 1)
  let a ← r.mt.get
  let mut y := a[i]!
  y := y ^^^ ((y >>> 29) &&& 0x5555555555555555)
  y := y ^^^ ((y <<< 17) &&& 0x71D67FFFEDA60000)
  y := y ^^^ ((y <<< 37) &&& 0xFFF7EEE000000000)
  y := y ^^^ (y >>> 43)
  return y

/-! ## The value encoding -/

private def loadLe64 (v : ByteArray) (off : Nat) : UInt64 := Id.run do
  let mut x : UInt64 := 0
  for i in [0:8] do
    x := x ||| (v[off + i]!.toUInt64 <<< (8 * i).toUInt64)
  return x

private def storeLe64 (v : ByteArray) (off : Nat) (x : UInt64) :
    ByteArray := Id.run do
  let mut out := v
  for i in [0:8] do
    out := out.set! (off + i) ((x >>> (8 * i).toUInt64) &&& 0xFF).toUInt8
  return out

private def encodeValue (counter writer : UInt64) (deleted : Bool) :
    ByteArray := Id.run do
  let mut v := ⟨Array.replicate 24 (0 : UInt8)⟩
  v := storeLe64 v 0 counter
  v := storeLe64 v 8 writer
  v := v.set! 16 (if deleted then 1 else 0)
  for i in [17:24] do
    v := v.set! i (counter &&& 0xFF).toUInt8
  return v

private def decodeValue (v : ByteArray) :
    Option (UInt64 × UInt64 × Bool) :=
  if v.size != 24 then
    none
  else
    let counter := loadLe64 v 0
    let writer := loadLe64 v 8
    let flag := v[16]!
    if flag != 0 && flag != 1 then
      none
    else if (List.range 7).any
        (fun j => v[17 + j]! != (counter &&& 0xFF).toUInt8) then
      none
    else
      some (counter, writer, flag == 1)

/-! ## History and model -/

private structure WriteRec where
  counter : UInt64
  deleted : Bool
  writer : UInt64
  putSeq : UInt64
  readCounter : UInt64
  readWriter : UInt64
deriving Inhabited

private structure ReadRec where
  key : ByteArray
  counter : UInt64
  writer : UInt64
deriving Inhabited

private structure History where
  mutex : Std.BaseMutex
  writes : IO.Ref (Array (ByteArray × WriteRec))
  reads : IO.Ref (Array ReadRec)

private def historyNew : IO History := do
  return { mutex := ← Std.BaseMutex.new,
           writes := ← IO.mkRef #[], reads := ← IO.mkRef #[] }

private def recordCommit (history : History)
    (writes : Array (ByteArray × WriteRec))
    (reads : Array ReadRec) : IO Unit :=
  withMutex history.mutex do
    history.writes.modify (· ++ writes)
    history.reads.modify (· ++ reads)

-- On the history's witnesses (the C++ suite's note, in its
-- post-FCW form): (counter, writer) pairs are NOT required
-- to be unique per key, and deliberately so. Historically a
-- Put acted on the latest state of the key, not on the
-- writer's snapshot (the writer's-view table in section
-- 5.3): a writer whose lock wait spanned another writer's
-- commit superseded the new head with a value computed from
-- its older snapshot — interposition — so the visible
-- counter could move backwards and a (counter, writer) pair
-- could repeat in a key's history. First-committer-wins
-- (01 section 6; OD-5 as decided 2026-12-04) has since
-- removed interposition: such a writer now aborts and its
-- retry re-reads the new head. The witnesses below are
-- unchanged: they were chosen as the sound forms under the
-- weaker semantics, and they remain sound — and sufficient
-- — under the stronger one.

/-- Replays the C++ suite's witnesses over the history and
derives the expected model (the C++
`check_history_and_model`). -/
private def checkHistoryAndModel (h : Test.Harness) (fl : FailLog)
    (history : History) (where_ : String) :
    IO (Array (ByteArray × Option ByteArray)) := do
  let (writes, reads) ← withMutex history.mutex do
    return (← history.writes.get, ← history.reads.get)
  -- Keys in first-appearance order, like the C++ map
  -- iteration over grouped writes (order is irrelevant to
  -- the witnesses; the model is sorted at the end).
  let mut keys : Array ByteArray := #[]
  for (k, _) in writes do
    if !keys.contains k then keys := keys.push k
  let mut model : Array (ByteArray × Option ByteArray) := #[]
  for key in keys do
    let ws := writes.filter (fun e => e.1 == key) |>.map (·.2)
    for w in ws do
      if !(w.counter >= 1 && w.counter <= ws.size.toUInt64) then
        flFail fl s!"{where_}: key {stringOf key}: write counter \
          {w.counter} outside [1, {ws.size}]"
      if !(w.readCounter == 0 && w.readWriter == 0) then
        let basis := ws.any (fun b =>
          b.putSeq < w.putSeq && b.counter == w.readCounter &&
            b.writer == w.readWriter)
        if !basis then
          flFail fl s!"{where_}: key {stringOf key}: write counter \
            {w.counter} by writer {w.writer} claims read basis \
            ({w.readCounter}, {w.readWriter}) that is not an earlier \
            committed write"
    let last := ws.foldl
      (fun acc w => if w.putSeq >= acc.putSeq then w else acc) ws[0]!
    model := model.push
      (key, some (encodeValue last.counter last.writer last.deleted))
  for r in reads do
    if r.counter != 0 then
      let ws := writes.filter (fun e => e.1 == r.key) |>.map (·.2)
      let witnessed := ws.any
        (fun w => w.counter == r.counter && w.writer == r.writer)
      if !witnessed then
        flFail fl s!"{where_}: read of {stringOf r.key} observed \
          ({r.counter}, {r.writer}), which no committed write produced"
  drainFails h fl
  return model.qsort (fun a b => bytesLt a.1 b.1)

/-- Compares a full scan against the model (the C++
`check_scan_equals_model`). -/
private def checkScanEqualsModel (h : Test.Harness) (fl : FailLog)
    (scan : Array (ByteArray × ByteArray))
    (model : Array (ByteArray × Option ByteArray))
    (where_ : String) : IO Unit := do
  let present := model.filterMap (fun e => e.2.map (fun v => (e.1, v)))
  if scan.size != present.size then
    flFail fl s!"{where_}: scan has {scan.size} entries, model has \
      {present.size}"
    let scanKeys := scan.map (·.1)
    for (k, _) in present do
      if !scanKeys.contains k then
        IO.eprintln s!"{where_}: model key missing from scan: {stringOf k}"
    let modelKeys := present.map (·.1)
    for (k, _) in scan do
      if !modelKeys.contains k then
        IO.eprintln s!"{where_}: scan key not in model: {stringOf k}"
    drainFails h fl
    return
  for i in [0 : scan.size] do
    if scan[i]!.1 != present[i]!.1 then
      flFail fl s!"{where_}: key mismatch at {i}: scan \
        {stringOf scan[i]!.1} vs model {stringOf present[i]!.1}"
      drainFails h fl
      return
    if scan[i]!.2 != present[i]!.2 then
      flFail fl s!"{where_}: value mismatch at {stringOf scan[i]!.1}"
      drainFails h fl
      return
  Test.check h true s!"{where_}: scan equals model"

/-- Opens a fresh DbInner over `path` and verifies the tree
plus the model scan (the C++ `check_tree_after_reopen`). -/
private def checkTreeAfterReopen (h : Test.Harness) (fl : FailLog)
    (path : String) (model : Array (ByteArray × Option ByteArray))
    (where_ : String) : IO Unit := do
  match ← DbInner.openExistingWithOptions path { frame_count := 64 } with
  | .error e =>
    Test.check h false s!"{where_}: reopen failed: {repr e.error}"
  | .ok inner =>
    let checker ← TreeChecker.InvariantChecker.new inner
    let ok ← checker.run
    if ok then
      Test.check h true s!"{where_}: tree invariants"
    else
      Test.check h false s!"{where_}: tree invariants: {(← checker.why)}"
    let tree := Tree.new inner.treeDb
    match ← tree.scanLatest ByteArray.empty ByteArray.empty with
    | .error e =>
      Test.check h false s!"{where_}: reopen scan failed: {repr e.error}"
    | .ok entries =>
      checkScanEqualsModel h fl
        (entries.map fun e => (e.key, e.value)) model where_
    let _ ← inner.shutdown

/-! ## The transaction engine -/

private structure Engine where
  db : Db
  history : History
  fails : FailLog
  commits : ACounter
  aborts : ACounter
  nextPutSeq : ACounter

/-- An engine over a shared history and failure log (the
C++ `Engine{db, history}`: the contention scenario's second
part reuses the first part's history). -/
private def engineNew (db : Db) (history : History)
    (fails : FailLog) : IO Engine := do
  return { db, history, fails,
           commits := ← aCounterNew, aborts := ← aCounterNew,
           nextPutSeq := ← aCounterNew 1 }

private def abortWorthy (e : Error) : Bool :=
  e == .txAborted || e == .bufferFull

private structure AttemptState where
  readCounter : IO.Ref (Array (ByteArray × UInt64))
  readWriter : IO.Ref (Array (ByteArray × UInt64))
  readLive : IO.Ref (Array (ByteArray × Bool))
  pending : IO.Ref (Array (ByteArray × WriteRec))
  myReads : IO.Ref (Array ReadRec)

private def attemptStateNew : IO AttemptState := do
  return { readCounter := ← IO.mkRef #[], readWriter := ← IO.mkRef #[],
           readLive := ← IO.mkRef #[], pending := ← IO.mkRef #[],
           myReads := ← IO.mkRef #[] }

private def getAssoc {α : Type} (arr : Array (ByteArray × α))
    (key : ByteArray) : Option α :=
  (arr.find? (fun e => e.1 == key)).map (·.2)

private def setAssoc {α : Type} (arr : Array (ByteArray × α))
    (key : ByteArray) (value : α) : Array (ByteArray × α) :=
  if arr.any (fun e => e.1 == key) then
    arr.map (fun e => if e.1 == key then (key, value) else e)
  else
    arr.push (key, value)

/-- The attempt's read path (the C++ `read_key`): `none`
means the whole attempt must be retried (or has failed). -/
private def readKey (engine : Engine) (tx : Tx) (st : AttemptState)
    (writer : UInt64) (key : ByteArray) : IO (Option Bool) := do
  if let some w := getAssoc (← st.pending.get) key then
    st.readCounter.modify (fun a => setAssoc a key w.counter)
    st.readWriter.modify (fun a => setAssoc a key writer)
    st.readLive.modify (fun a => setAssoc a key (!w.deleted))
    st.myReads.modify (·.push { key, counter := w.counter, writer })
    return some true
  match ← tx.get key with
  | .ok value =>
    match decodeValue value with
    | none =>
      flFail engine.fails s!"corrupt value at {stringOf key}"
      return none
    | some (counter, w, deleted) =>
      st.readCounter.modify (fun a => setAssoc a key counter)
      st.readWriter.modify (fun a => setAssoc a key w)
      st.readLive.modify (fun a => setAssoc a key (!deleted))
      st.myReads.modify (·.push { key, counter, writer := w })
      return some true
  | .error e =>
    if e.error == .notFound then
      st.readCounter.modify (fun a => setAssoc a key 0)
      st.readWriter.modify (fun a => setAssoc a key 0)
      st.readLive.modify (fun a => setAssoc a key false)
      st.myReads.modify (·.push { key, counter := 0, writer := 0 })
      return some true
    if abortWorthy e.error then
      return none
    flFail engine.fails s!"get {stringOf key}: {repr e.error}"
    return none

/-- `start` with its trailing number advanced by `span`
(the C++ scan-end computation). -/
private def bumpEnd (start : String) (span : Nat) : String := Id.run do
  let chars := start.toList
  let mut cut := chars.length
  while cut > 0 && chars[cut - 1]!.isDigit do
    cut := cut - 1
  if cut == chars.length then
    return start
  let pfx := String.ofList (chars.take cut)
  let digits := chars.drop cut
  let width := digits.length
  let idx := digits.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
  let num := toString (idx + span)
  let padded := String.ofList
    (List.replicate (width - min width num.length) '0') ++ num
  return pfx ++ padded

/-- One transaction attempt (the C++ `attempt`): true when
it committed. -/
private def attempt (engine : Engine) (rng : Rng) (writer : UInt64)
    (pickKey : IO ByteArray) (maxOps : Nat)
    (scanPct delPct putPct : Nat) (pickScanStart : IO ByteArray)
    (scanSpan : Nat) : IO Bool := do
  let parts ← match ← engine.db.begin with
    | .ok parts => pure parts
    | .error e =>
      if abortWorthy e.error then
        return false
      flFail engine.fails s!"begin: {repr e.error}"
      return false
  let tx := Tx.ofParts engine.db.txDb parts
  let st ← attemptStateNew
  let ops := 1 + ((← rngNext rng) % maxOps.toUInt64).toNat
  let mut result : Option Bool := none
  let mut opIdx : Nat := 0
  while result.isNone && opIdx < ops do
    opIdx := opIdx + 1
    let roll := ((← rngNext rng) % 100).toNat
    if roll < scanPct then
      let start ← pickScanStart
      let finish := bytesOf (bumpEnd (stringOf start) scanSpan)
      match ← tx.scanRange start finish with
      | .error e =>
        if abortWorthy e.error then
          result := some false
        else
          flFail engine.fails s!"scan_range: {repr e.error}"
          result := some false
      | .ok entries =>
        let mut prev : Option ByteArray := none
        for entry in entries do
          if bytesCmp entry.key start == .lt ||
              bytesCmp entry.key finish != .lt then
            flFail engine.fails "scan entry outside the range"
          if let some p := prev then
            if bytesCmp p entry.key != .lt then
              flFail engine.fails "scan not ascending"
          prev := some entry.key
          match decodeValue entry.value with
          | none =>
            flFail engine.fails
              s!"corrupt scan value at {stringOf entry.key}"
          | some (counter, w, _) =>
            st.myReads.modify
              (·.push { key := entry.key, counter, writer := w })
    else
      let key ← pickKey
      if roll < scanPct + delPct then
        -- Delete = tombstone write of counter + 1, in the
        -- same transaction as the delete_ call.
        if (getAssoc (← st.pending.get) key).isNone then
          if (getAssoc (← st.readCounter.get) key).isNone then
            match ← readKey engine tx st writer key with
            | none => result := some false
            | some _ => pure ()
          if result.isNone then
            if getAssoc (← st.readLive.get) key == some true then
              match ← tx.delete_ key with
              | .error e =>
                if abortWorthy e.error then
                  result := some false
                else if e.error != .notFound then
                  flFail engine.fails
                    s!"delete {stringOf key}: {repr e.error}"
                  result := some false
              | .ok () =>
                let next := (getAssoc (← st.readCounter.get) key).getD 0 + 1
                match ← tx.put key (encodeValue next writer true) with
                | .error e =>
                  if abortWorthy e.error then
                    result := some false
                  else
                    flFail engine.fails
                      s!"tombstone put {stringOf key}: {repr e.error}"
                    result := some false
                | .ok () =>
                  let seq ← aFetchAdd engine.nextPutSeq
                  let rc := (getAssoc (← st.readCounter.get) key).getD 0
                  let rw := (getAssoc (← st.readWriter.get) key).getD 0
                  st.pending.modify (fun a => setAssoc a key
                    { counter := next, deleted := true, writer,
                      putSeq := seq, readCounter := rc, readWriter := rw })
      else if roll < scanPct + delPct + putPct then
        if (getAssoc (← st.pending.get) key).isNone then
          if (getAssoc (← st.readCounter.get) key).isNone then
            match ← readKey engine tx st writer key with
            | none => result := some false
            | some _ => pure ()
          if result.isNone then
            let next := (getAssoc (← st.readCounter.get) key).getD 0 + 1
            match ← tx.put key (encodeValue next writer false) with
            | .error e =>
              if abortWorthy e.error then
                result := some false
              else
                flFail engine.fails
                  s!"put {stringOf key}: {repr e.error}"
                result := some false
            | .ok () =>
              let seq ← aFetchAdd engine.nextPutSeq
              let rc := (getAssoc (← st.readCounter.get) key).getD 0
              let rw := (getAssoc (← st.readWriter.get) key).getD 0
              st.pending.modify (fun a => setAssoc a key
                { counter := next, deleted := false, writer,
                  putSeq := seq, readCounter := rc, readWriter := rw })
      else
        match ← readKey engine tx st writer key with
        | none => result := some false
        | some _ => pure ()
  let committed ← match result with
    | some value => pure value
    | none =>
      match ← tx.commit with
      | .error e =>
        if abortWorthy e.error then
          pure false
        else
          flFail engine.fails s!"commit: {repr e.error}"
          pure false
      | .ok () =>
        recordCommit engine.history (← st.pending.get) (← st.myReads.get)
        aInc engine.commits
        pure true
  tx.destroy
  return committed

/-- Runs `txs` attempts, retrying aborts (the C++
`run_txs`). -/
private def runTxs (engine : Engine) (rng : Rng) (writer : UInt64)
    (txs : Nat) (pickKey : IO ByteArray) (maxOps : Nat)
    (scanPct delPct putPct : Nat) (pickScanStart : IO ByteArray)
    (scanSpan : Nat) (maxTries : Nat) : IO Unit := do
  for _ in [0:txs] do
    let mut tries : Nat := 0
    let mut done := false
    while !done do
      if ← attempt engine rng writer pickKey maxOps scanPct delPct
          putPct pickScanStart scanSpan then
        done := true
      else
        aInc engine.aborts
        tries := tries + 1
        if maxTries > 0 && tries > maxTries then
          flFail engine.fails "transaction starved after 2000 retries"
          done := true
        else if tries % 64 == 63 then
          IO.sleep 1

private def numberedKey (pfx : String) (idx width : Nat) : ByteArray :=
  let s := toString idx
  bytesOf (pfx ++
    String.ofList (List.replicate (width - min width s.length) '0') ++ s)

/-- A live full scan checked against the history model
(the C++ `check_live_scan`). -/
private def checkLiveScan (h : Test.Harness) (engine : Engine)
    (where_ : String) : IO Unit := do
  let model ← checkHistoryAndModel h engine.fails engine.history where_
  match ← engine.db.begin with
  | .error e =>
    Test.check h false s!"{where_}: begin failed: {repr e.error}"
  | .ok parts =>
    let tx := Tx.ofParts engine.db.txDb parts
    match ← tx.scanRange ByteArray.empty ByteArray.empty with
    | .error e =>
      Test.check h false s!"{where_}: scan failed: {repr e.error}"
    | .ok entries =>
      checkScanEqualsModel h engine.fails
        (entries.map fun e => (e.key, e.value)) model where_
    let _ ← tx.rollback
    tx.destroy

private def openDb (h : Test.Harness) (base : String)
    (options : Options := {}) : IO (Option Db) := do
  cleanup base
  match ← Db.openWithOptions base options with
  | .error e =>
    Test.check h false s!"open failed: {repr e.error}"
    return none
  | .ok db => return some db

private def spawnWorker (body : IO Unit) :
    IO (Task (Except IO.Error Unit)) :=
  IO.asTask (prio := .dedicated) body

/-! ## Scenarios -/

private def scenarioStress (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "stress"
  if let some db ← openDb h base then
    let engine ← engineNew db (← historyNew) (← failLogNew)
    let mut workers : Array (Task (Except IO.Error Unit)) := #[]
    for t in [0:8] do
      workers := workers.push (← spawnWorker do
        let rng ← rngNew (0x5eed + t.toUInt64 * 7919)
        let pickKey : IO ByteArray := do
          return numberedKey "s-" ((← rngNext rng) % 96).toNat 3
        let pickScan : IO ByteArray := do
          return numberedKey "s-" ((← rngNext rng) % 84).toNat 3
        runTxs engine rng (t + 1).toUInt64 250 pickKey 4 15 10 35 pickScan 12 0)
    for w in workers do
      let _ ← IO.wait w
    Test.checkEq h (← aGet engine.commits) (8 * 250) "stress: commits"
    checkLiveScan h engine "stress"
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    let model ← checkHistoryAndModel h engine.fails engine.history
      "stress (final)"
    checkTreeAfterReopen h engine.fails base model "stress reopen"
    db.destroy
  cleanup base

private def scenarioContention (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "contention"
  if let some db ← openDb h base then
    let history ← historyNew
    let fails ← failLogNew
    -- Part 1: an uncommitted hot write must not block or
    -- leak into snapshot reads, while writers wait on its
    -- key lock (strict 2PL, design-mvcc/02) and proceed in
    -- turn once it commits: the first waiter's snapshot
    -- predates the holder's commit, so first-committer-wins
    -- aborts its first attempt and it retries under a fresh
    -- snapshot (the pattern 01 section 6 prescribes); later
    -- writers begin after the previous commit and proceed
    -- directly. Disjoint keys proceed throughout.
    match ← db.begin with
    | .error e => Test.check h false s!"begin failed: {repr e.error}"
    | .ok parts =>
      let holder := Tx.ofParts db.txDb parts
      match ← holder.put (bytesOf "hot") (encodeValue 1 999 false) with
      | .error e => Test.check h false s!"holder put failed: {repr e.error}"
      | .ok () => pure ()
      let ready ← aCounterNew
      let turn ← aCounterNew
      let hotDone ← aCounterNew
      let promptReads ← aCounterNew
      let maxReadMs ← aCounterNew
      let mut workers : Array (Task (Except IO.Error Unit)) := #[]
      for t in [0:4] do
        workers := workers.push (← spawnWorker do
          for _ in [0:25] do
            let started ← IO.monoMsNow
            match ← db.begin with
            | .error e =>
              flFail fails s!"contention read begin: {repr e.error}"
            | .ok rparts =>
              let reader := Tx.ofParts db.txDb rparts
              match ← reader.get (bytesOf "hot") with
              | .error e =>
                if e.error == .notFound then
                  aInc promptReads
                else
                  flFail fails s!"contention read: {repr e.error}"
              | .ok _ =>
                flFail fails "contention read saw the uncommitted hot write"
              let _ ← reader.rollback
              reader.destroy
            let elapsed := (← IO.monoMsNow) - started
            withMutex maxReadMs.mutex
              (maxReadMs.value.modify (fun m => max m elapsed.toUInt64))
          aInc ready
          -- The hot write, in turn order so the committed
          -- history's put order is deterministic: it waits
          -- on the holder's lock (and then on each earlier
          -- worker's) before it can proceed, and the first
          -- writer's first attempt aborts under
          -- first-committer-wins — its snapshot predates
          -- the holder's commit — so it retries under a
          -- fresh snapshot, in turn, until it lands.
          while (← aGet turn) != t.toUInt64 do
            IO.sleep 1
          let mut wrote := false
          let mut gaveUp := false
          let mut attempts : Nat := 0
          while !wrote && !gaveUp && attempts < 100 do
            attempts := attempts + 1
            match ← db.begin with
            | .error e =>
              flFail fails s!"contention write begin: {repr e.error}"
              gaveUp := true
            | .ok wparts =>
              let writerTx := Tx.ofParts db.txDb wparts
              match ← writerTx.put (bytesOf "hot")
                  (encodeValue 1 (t.toUInt64 + 1) false) with
              | .error e =>
                if e.error != .txAborted then
                  flFail fails s!"contention write put: {repr e.error}"
                  gaveUp := true
                -- TxAborted: FCW abort — retry fresh.
              | .ok () =>
                match ← writerTx.commit with
                | .error e =>
                  if e.error != .txAborted then
                    flFail fails
                      s!"contention write commit: {repr e.error}"
                    gaveUp := true
                  -- TxAborted: FCW abort — retry fresh.
                | .ok () =>
                  recordCommit history
                    #[(bytesOf "hot",
                       { counter := 1, deleted := false,
                         writer := t.toUInt64 + 1,
                         putSeq := t.toUInt64 + 2,
                         readCounter := 0, readWriter := 0 })] #[]
                  wrote := true
              writerTx.destroy
          if !wrote then
            flFail fails "contention: hot-key write never landed"
          aInc hotDone
          aInc turn)
      while (← aGet ready) != 4 do
        IO.sleep 1
      IO.sleep 200
      Test.checkEq h (← aGet hotDone) 0
        "contention: a writer committed while the holder held the key"
      match ← holder.commit with
      | .error e => Test.check h false s!"holder commit failed: {repr e.error}"
      | .ok () =>
        recordCommit history
          #[(bytesOf "hot",
             { counter := 1, deleted := false, writer := 999, putSeq := 1,
               readCounter := 0, readWriter := 0 })] #[]
      holder.destroy
      for w in workers do
        let _ ← IO.wait w
      drainFails h fails
      Test.checkEq h (← aGet promptReads) 100 "contention: prompt reads"
      Test.check h ((← aGet maxReadMs) < 100)
        s!"contention: slowest prompt read took {(← aGet maxReadMs)} ms"
      Test.checkEq h (← aGet hotDone) 4 "contention: hot writers"
      match ← db.begin with
      | .error e => Test.check h false s!"begin failed: {repr e.error}"
      | .ok parts =>
        let tx := Tx.ofParts db.txDb parts
        match ← tx.get (bytesOf "hot") with
        | .error e =>
          Test.check h false s!"final get failed: {repr e.error}"
        | .ok value =>
          match decodeValue value with
          | some (counter, writer, deleted) =>
            Test.checkEq h counter 1 "contention: final counter"
            Test.checkEq h writer 4 "contention: final writer"
            Test.check h (!deleted) "contention: final value deleted"
          | none => Test.check h false "contention: final value corrupt"
        let _ ← tx.rollback
        tx.destroy
    -- Part 2: the hammer — batches of put-only transactions
    -- over sixteen hot keys; every batch must make progress.
    -- The engine shares part 1's history, as in the C++.
    match ← db.begin with
    | .error e => Test.check h false s!"seed begin failed: {repr e.error}"
    | .ok parts =>
      let seedTx := Tx.ofParts db.txDb parts
      for i in [0:16] do
        match ← seedTx.put (numberedKey "hot-" i 2) (encodeValue 1 0 false) with
        | .error e =>
          Test.check h false s!"seed put failed: {repr e.error}"
        | .ok () => pure ()
      match ← seedTx.commit with
      | .error e => Test.check h false s!"seed commit failed: {repr e.error}"
      | .ok () =>
        let mut recs : Array (ByteArray × WriteRec) := #[]
        for i in [0:16] do
          recs := recs.push (numberedKey "hot-" i 2,
            { counter := 1, deleted := false, writer := 0, putSeq := 0,
              readCounter := 0, readWriter := 0 })
        recordCommit history recs #[]
      seedTx.destroy
    let engine ← engineNew db history fails
    for batch in [0:2] do
      let commitsBefore ← aGet engine.commits
      let mut workers : Array (Task (Except IO.Error Unit)) := #[]
      for t in [0:8] do
        workers := workers.push (← spawnWorker do
          let rng ← rngNew (0xbeef + t.toUInt64 * 131 + batch.toUInt64 * 17)
          let pickKey : IO ByteArray := do
            return numberedKey "hot-" ((← rngNext rng) % 16).toNat 2
          runTxs engine rng (t + 1).toUInt64 10 pickKey 1 0 0 100
            pickKey 0 500)
      for w in workers do
        let _ ← IO.wait w
      Test.check h ((← aGet engine.commits) > commitsBefore)
        "hammer: a batch made no progress"
    drainFails h engine.fails
    checkLiveScan h engine "contention hammer"
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  cleanup base

/-- Scenario: FCW race (design-mvcc/01 section 6). Two
writers race one key from the same snapshot: exactly one
commits; the loser's write aborts with TxAborted
(first-committer-wins) instead of silently superseding a
version its snapshot never saw. Repeated over many rounds;
after each round the committed value is the winner's. -/
private def scenarioFcwRace (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "fcwrace"
  if let some db ← openDb h base then
    let fails ← failLogNew
    match ← db.begin with
    | .error e => Test.check h false s!"begin failed: {repr e.error}"
    | .ok parts =>
      let seed := Tx.ofParts db.txDb parts
      match ← seed.put (bytesOf "race") (encodeValue 1 0 false) with
      | .error e => Test.check h false s!"seed put failed: {repr e.error}"
      | .ok () => pure ()
      match ← seed.commit with
      | .error e => Test.check h false s!"seed commit failed: {repr e.error}"
      | .ok () => pure ()
      seed.destroy
    for round in [0:60] do
      let begunCount ← aCounterNew
      let winner ← aCounterNew  -- 0 = none yet, else me + 1
      let loserAborted ← aCounterNew
      let racer : UInt64 → IO Unit := fun me => do
        match ← db.begin with
        | .error _ => flFail fails "fcw race: begin failed"
        | .ok parts =>
          let tx := Tx.ofParts db.txDb parts
          let _ ← aFetchAdd begunCount
          while (← aGet begunCount) < 2 do
            IO.sleep 1
          let value := round.toUInt64 * 2 + me + 1
          match ← tx.put (bytesOf "race") (encodeValue 1 value false) with
          | .error e =>
            if e.error == .txAborted then
              aInc loserAborted
            else
              flFail fails "fcw race: put failed unexpectedly"
          | .ok () =>
            match ← tx.commit with
            | .error e =>
              if e.error == .txAborted then
                aInc loserAborted
              else
                flFail fails "fcw race: commit failed unexpectedly"
            | .ok () => aStore winner (me + 1)
          tx.destroy
      let ta ← spawnWorker (racer 0)
      let tb ← spawnWorker (racer 1)
      let _ ← IO.wait ta
      let _ ← IO.wait tb
      let w ← aGet winner
      Test.check h (w != 0) "fcw race: no winner"
      Test.checkEq h (← aGet loserAborted) 1 "fcw race: loser count"
      match ← db.begin with
      | .error e => Test.check h false s!"begin failed: {repr e.error}"
      | .ok parts =>
        let tx := Tx.ofParts db.txDb parts
        match ← tx.get (bytesOf "race") with
        | .error e =>
          Test.check h false s!"fcw race: get failed: {repr e.error}"
        | .ok value =>
          match decodeValue value with
          | some (counter, writer, _) =>
            if w != 0 then
              Test.checkEq h counter 1 "fcw race: counter"
              Test.checkEq h writer (round.toUInt64 * 2 + w)
                "fcw race: winner's value stands"
          | none => Test.check h false "fcw race: value corrupt"
        match ← tx.commit with
        | .error e =>
          Test.check h false s!"fcw race: read commit failed: {repr e.error}"
        | .ok () => pure ()
        tx.destroy
    drainFails h fails
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  cleanup base

/-- Scenario: chainfree (deferred chain frees, 06 section
5.3). Regression scenario for the chain-free race the FCW
round exposed: long-lived snapshot readers resolve a
committed version whose inline value a concurrent writer
converts into an overflow chain; the writer then rolls
back (undo restores the inline cell) while a churn thread
reallocates pages for other keys' chains. A reader that
materialises the chain after an immediate free would read
freed/reused pages — Corrupt, or another key's bytes. The
writer never commits, so every read must return the seeded
value exactly; any error or byte mismatch is a failure.
Abort cleanup's deferred-free rule (06 section 5.3) is
what makes the readers' liveness the pin: no chain a
reader can hold is freed while its transaction is
active. -/
private def scenarioChainfree (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "chainfree"
  if let some db ← openDb h base then
    let fails ← failLogNew
    let keys : Array ByteArray :=
      (List.range 64).map (fun i => numberedKey "victim-" i 3) |>.toArray
    let v0 := Test.filled 1000 'A'.toUInt8
    let v1 := Test.filled 1000 'B'.toUInt8
    let churnValue := Test.filled 5000 'C'.toUInt8
    match ← db.begin with
    | .error e => Test.check h false s!"begin failed: {repr e.error}"
    | .ok parts =>
      let seed := Tx.ofParts db.txDb parts
      for key in keys do
        match ← seed.put key v0 with
        | .error e =>
          Test.check h false s!"seed put failed: {repr e.error}"
        | .ok () => pure ()
      match ← seed.commit with
      | .error e => Test.check h false s!"seed commit failed: {repr e.error}"
      | .ok () => pure ()
      seed.destroy
    let stop ← IO.mkRef false
    let bad ← aCounterNew
    let reads ← aCounterNew
    let mut readers : Array (Task (Except IO.Error Unit)) := #[]
    for _ in [0:4] do
      readers := readers.push (← spawnWorker do
        match ← db.begin with
        | .error _ => pure ()
        | .ok parts =>
          let tx := Tx.ofParts db.txDb parts
          let mut i : Nat := 0
          let mut running := true
          while running do
            if (← stop.get) || (← aGet bad) != 0 then
              running := false
            else
              match ← tx.get keys[i % keys.size]! with
              | .error _ =>
                flFail fails "chainfree: reader get failed"
                aInc bad
                running := false
              | .ok value =>
                aInc reads
                if value != v0 then
                  flFail fails "chainfree: reader saw foreign bytes"
                  aInc bad
                  running := false
              i := i + 1
          match ← tx.rollback with
          | .error _ => flFail fails "chainfree: reader rollback failed"
          | .ok () => pure ()
          tx.destroy)
    let churn ← spawnWorker do
      let mut n : Nat := 0
      let mut running := true
      while running do
        if (← stop.get) || (← aGet bad) != 0 then
          running := false
        else
          match ← db.begin with
          | .error _ => running := false
          | .ok parts =>
            let tx := Tx.ofParts db.txDb parts
            let key := numberedKey "churn-" (n % 8) 1
            n := n + 1
            match ← tx.put key churnValue with
            | .error _ => running := false
            | .ok () =>
              match ← tx.commit with
              | .error _ => running := false
              | .ok () => pure ()
            tx.destroy
    for _ in [0:300] do
      if (← aGet bad) == 0 then
        match ← db.begin with
        | .error e =>
          Test.check h false s!"chainfree: writer begin failed: {repr e.error}"
        | .ok parts =>
          let tx := Tx.ofParts db.txDb parts
          let mut ok := true
          for key in keys do
            if ok then
              match ← tx.put key v1 with
              | .error _ => ok := false
              | .ok () => pure ()
          Test.check h ok "chainfree: writer put failed"
          match ← tx.rollback with
          | .error e =>
            Test.check h false
              s!"chainfree: writer rollback failed: {repr e.error}"
          | .ok () => pure ()
          tx.destroy
    stop.set true
    for t in readers do
      let _ ← IO.wait t
    let _ ← IO.wait churn
    drainFails h fails
    IO.println s!"chainfree: {← aGet reads} reads, {← aGet bad} bad"
    Test.checkEq h (← aGet bad) 0 "chainfree: bad reads"
    Test.check h ((← aGet reads) > 0) "chainfree: no reads"
    match ← db.begin with
    | .error e => Test.check h false s!"begin failed: {repr e.error}"
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      for key in keys do
        match ← tx.get key with
        | .error e =>
          Test.check h false s!"chainfree: final get failed: {repr e.error}"
        | .ok value =>
          Test.check h (value == v0) "chainfree: final value is the seed"
      match ← tx.rollback with
      | .error e =>
        Test.check h false s!"chainfree: final rollback failed: {repr e.error}"
      | .ok () => pure ()
      tx.destroy
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  cleanup base

private def scenarioStorm (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "storm"
  if let some db ← openDb h base { frame_count := 8 } then
    let history ← historyNew
    let fails ← failLogNew
    -- Pre-seed 3000 keys in batches of 100.
    for batchStart in List.range 30 do
      match ← db.begin with
      | .error e => Test.check h false s!"seed begin failed: {repr e.error}"
      | .ok parts =>
        let tx := Tx.ofParts db.txDb parts
        let mut recs : Array (ByteArray × WriteRec) := #[]
        for j in [0:100] do
          let key := numberedKey "storm-" (batchStart * 100 + j) 5
          match ← tx.put key (encodeValue 1 0 false) with
          | .error e =>
            Test.check h false s!"seed put failed: {repr e.error}"
          | .ok () =>
            recs := recs.push (key,
              { counter := 1, deleted := false, writer := 0, putSeq := 0,
                readCounter := 0, readWriter := 0 })
        match ← tx.commit with
        | .error e => Test.check h false s!"seed commit failed: {repr e.error}"
        | .ok () => recordCommit history recs #[]
        tx.destroy
    let engine ← engineNew db history fails
    let mut workers : Array (Task (Except IO.Error Unit)) := #[]
    for t in [0:8] do
      workers := workers.push (← spawnWorker do
        let rng ← rngNew (0xf00d + t.toUInt64 * 6151)
        let pickKey : IO ByteArray := do
          return numberedKey "storm-" ((← rngNext rng) % 3000).toNat 5
        let pickScan : IO ByteArray := do
          return numberedKey "storm-" ((← rngNext rng) % 2980).toNat 5
        runTxs engine rng (t + 1).toUInt64 120 pickKey 3 0 15 40 pickScan 20 0)
    for w in workers do
      let _ ← IO.wait w
    Test.checkEq h (← aGet engine.commits) (8 * 120) "storm: commits"
    checkLiveScan h engine "storm"
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    let model ← checkHistoryAndModel h engine.fails engine.history
      "storm (final)"
    checkTreeAfterReopen h engine.fails base model "storm reopen"
    db.destroy
  cleanup base

/-! ## The LogManager workload -/

private def makeLogRecord (tid seq : UInt64) (size : Nat) : ByteArray :=
  Id.run do
    let mut out := ⟨Array.replicate size (0 : UInt8)⟩
    for i in [0:4] do
      out := out.set! i ((tid >>> (8 * i).toUInt64) &&& 0xFF).toUInt8
    for i in [0:4] do
      out := out.set! (4 + i) ((seq >>> (8 * i).toUInt64) &&& 0xFF).toUInt8
    for i in [8:size] do
      out := out.set! i ((tid * 31 + seq * 7 + i.toUInt64) &&& 0xFF).toUInt8
    return out

private def envPositive (name : String) (fallback : Nat) : IO Nat := do
  match ← IO.getEnv name with
  | some value =>
    match value.toNat? with
    | some n => return if n > 0 then n else fallback
    | none => return fallback
  | none => return fallback

private def scenarioLogmt (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "logmt"
  cleanup base
  let buffer ← envPositive "JOMODB_LOGMT_BUFFER" 512
  let appenders ← envPositive "JOMODB_LOGMT_APPENDERS" 6
  let flushers ← envPositive "JOMODB_LOGMT_FLUSHERS" 2
  let records ← envPositive "JOMODB_LOGMT_RECORDS" 300
  let log ← LogManager.new base (4 * 1024 * 1024) 0 buffer
  let fails ← failLogNew
  let appendersDone ← IO.mkRef false
  let sentRefs ← (List.range appenders).mapM
    (fun _ => IO.mkRef (#[] : Array (Lsn × ByteArray)))
  let mut appenderTasks : Array (Task (Except IO.Error Unit)) := #[]
  for (t, sentRef) in (List.range appenders).zip sentRefs do
    appenderTasks := appenderTasks.push (← spawnWorker do
      let mut stopped := false
      for seq in [0:records] do
        if !stopped then
          let size := if t == 0 && seq % 50 == 49 then 1500 else 64
          let record := makeLogRecord t.toUInt64 seq.toUInt64 size
          match ← log.append record with
          | .ok lsn => sentRef.modify (·.push (lsn, record))
          | .error e =>
            flFail fails s!"appender {t} seq {seq}: {repr e.error}"
            stopped := true)
  let mut flusherTasks : Array (Task (Except IO.Error Unit)) := #[]
  for _ in [0:flushers] do
    flusherTasks := flusherTasks.push (← spawnWorker do
      while !(← appendersDone.get) do
        match ← log.flushUpTo (← log.nextLsn) with
        | .ok () => pure ()
        | .error e =>
          flFail fails s!"flusher: {repr e.error}"
          return
        IO.sleep 1)
  -- The monitor: watermark invariants on every sample.
  let samples ← aCounterNew
  let snapshotSamples ← aCounterNew
  let invariantOk ← IO.mkRef true
  let snapshotOk ← IO.mkRef true
  let violationsPrinted ← aCounterNew
  let reportViolation : IO Unit := do
    let n ← aFetchAdd violationsPrinted
    if n < 3 then
      let wm ← log.watermarks
      IO.eprintln s!"logmt: watermark invariant violated: \
        flushed={wm.flushed} written={wm.written} next={wm.next}"
  let monitor ← spawnWorker do
    let mut done := false
    while !done do
      let f ← log.flushedLsn
      let w ← log.writtenLsn
      let n ← log.nextLsn
      aInc samples
      if !(f <= w && w <= n) then
        invariantOk.set false
        reportViolation
      let wm ← log.watermarks
      aInc snapshotSamples
      if !(wm.flushed <= wm.written && wm.written <= wm.next) then
        snapshotOk.set false
        reportViolation
      if (← appendersDone.get) && (← aGet samples) >= 10 then
        done := true
      else
        IO.sleep 1
  for task in appenderTasks do
    let _ ← IO.wait task
  appendersDone.set true
  for task in flusherTasks do
    let _ ← IO.wait task
  let _ ← IO.wait monitor
  drainFails h fails
  Test.check h (← invariantOk.get) "logmt: watermark invariant violated"
  Test.check h (← snapshotOk.get)
    "logmt: watermark snapshot invariant violated"
  Test.check h ((← aGet samples) > 0) "logmt: monitor never sampled"
  Test.check h ((← log.stickyError).isNone) "logmt: sticky error set"
  let total ← log.nextLsn
  match ← log.flushUpTo total with
  | .error e => Test.check h false s!"final flush failed: {repr e.error}"
  | .ok () => pure ()
  Test.checkEq h (← log.flushedLsn) total "logmt: flushed != total"
  Test.checkEq h (← log.writtenLsn) total "logmt: written != total"
  -- The sent records, sorted by LSN, tile the log exactly.
  let mut all : Array (Lsn × ByteArray) := #[]
  for ref in sentRefs do
    all := all ++ (← ref.get)
  Test.checkEq h all.size (appenders * records) "logmt: sent count"
  let sorted := all.qsort (fun a b => a.1 < b.1)
  let mut expectLsn : Lsn := 0
  let mut tiles := true
  let mut expected : ByteArray := ByteArray.empty
  for (lsn, bytes) in sorted do
    if lsn != expectLsn then
      tiles := false
    expectLsn := expectLsn + bytes.size.toUInt64
    expected := expected ++ bytes
  Test.check h tiles "logmt: records do not tile the log"
  Test.checkEq h expectLsn total "logmt: tiled length != total"
  match ← File.open (base ++ ".wal.0000000001") oRdOnly with
  | .error e =>
    Test.check h false s!"segment open failed: {repr e.error}"
  | .ok file =>
    match ← file.readAt 0 expected.size with
    | .error e =>
      Test.check h false s!"segment read failed: {repr e.error}"
    | .ok onDisk =>
      Test.checkBytes h onDisk expected "logmt: segment bytes"
    file.close
  log.close
  cleanup base

/-- The suite entry point. -/
def run (h : Test.Harness) : IO Unit := do
  scenarioStress h
  scenarioContention h
  scenarioFcwRace h
  scenarioChainfree h
  scenarioStorm h
  scenarioLogmt h

end Test.ConcurrencyTest
