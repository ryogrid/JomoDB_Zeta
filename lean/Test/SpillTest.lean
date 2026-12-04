/-
Port of `tests/spill_test.cpp`: version-chain spill
(design-mvcc/01 section 3.4, 06 sections 2.1-2.3 and
5.1-5.4, 05 section 4 class 5) — spill and snapshot reads,
abort after spill with batch-copy compensation, recovery
erasing a batch-resident loser, vacuum whole-batch rounding
under a pinned snapshot, a crash mid-spill, spill with leaf
splits, and the FSM batch figures. Check-for-check
correspondence with the C++ file.

Adaptations:
- Handles are assembled from `Tx.BeginParts` with
  `Tx.ofParts db.txDb parts`; suites alternate public `Db`
  scopes and `DbInner` scopes over the same file, as in the
  C++.
- The C++ `open_inner` (Options frame_count 64 plus a quiet
  LoadedConfig) maps to `DbInner.openExisting` with the
  frame count folded into the LoadedConfig (the port's
  config carries it), triggers disarmed the same way.
- `run_vacuum_round(in)` maps to
  `runVacuumRound inner.vacuumDb`.
- The frozen-crash copies scan the scratch directory for
  WAL segment names, as the C++ `copy_db_files` does.
- The crash scenario's deliberately leaked handles map to
  destroying the originals AFTER the freeze copy is taken
  (documented in the scenario): a leaked Db's scheduler
  tasks would keep the process alive indefinitely.
- The tree checker is the port's `InvariantChecker`
  (Test/TreeChecker.lean).
-/
import JomoDB.Api
import JomoDB.Config
import JomoDB.File
import JomoDB.Page
import JomoDB.Tree
import JomoDB.OverflowChain
import JomoDB.Vacuum
import JomoDB.Db
import JomoDB.Open
import Test.Harness
import Test.TreeChecker

namespace Test.SpillTest

open JomoDB

private def scratchPath (name : String) : IO String :=
  Test.scratchPath "spill" name

private def cleanup (base : String) : IO Unit := do
  removeDbFiles base
  removeQuiet (base ++ ".conf")
  removeQuiet (base ++ ".log")
  removeQuiet (base ++ ".test.conf")

/-- The distinct 8-byte value of update `i` (the C++
`value_of`). -/
private def valueOf (i : Nat) : String :=
  let v := "v" ++ toString i
  v ++ String.ofList (List.replicate (8 - v.length) '.')

private def expectOk (h : Harness) (r : Except ErrorState α)
    (msg : String) : IO Unit :=
  check h r.isOk msg

private def expectErr (h : Harness) (r : Except ErrorState α)
    (e : Error) (msg : String) : IO Unit := do
  h.checks.modify (· + 1)
  match r with
  | .error es =>
    if es.error != e then
      h.failures.modify (· + 1)
      IO.eprintln s!"FAIL: {msg}: got error {es.error}, want {e}"
  | .ok _ =>
    h.failures.modify (· + 1)
    IO.eprintln s!"FAIL: {msg}: got ok, want error {e}"

private def writeTextFile (h : Harness) (path text : String) :
    IO Unit := do
  match ← File.open path (oRdWr ||| oCreat ||| oTrunc) with
  | .error _ => check h false s!"spill: write {path}"
  | .ok f =>
    check h true s!"spill: write {path}"
    match ← f.writeAt 0 (bytesOf text) with
    | .ok () => check h true "spill: written"
    | .error _ => check h false "spill: written"
    f.close

private def readTextFile (path : String) : IO String := do
  match ← File.open path oRdOnly with
  | .error _ => return ""
  | .ok f =>
    let size ← match ← f.size with
      | .ok n => pure n
      | .error _ => pure 0
    let data ← f.readAt 0 size.toNat
    f.close
    match data with
    | .ok bytes => return stringOf bytes
    | .error _ => return ""

private def countOccurrences (haystack needle : String) : Nat :=
  (haystack.splitOn needle).length - 1

/-- Polls `pred` every 100 ms until it holds or the timeout
passes (the C++ `wait_until`). -/
private def waitUntil (pred : IO Bool) (timeoutMs : UInt32) :
    IO Bool := do
  let mut waited : UInt32 := 0
  while waited < timeoutMs do
    if ← pred then return true
    IO.sleep 100
    waited := waited + 100
  return ← pred

/-- A configuration with every vacuum trigger disarmed, so
rounds happen only when the test drives them (the C++
`quiet_config`). -/
private def quietConfig (maxPages maxMs : UInt64) : LoadedConfig :=
  { config :=
      { Config.defaults with
        vacuum_interval_seconds := 0
        vacuum_dead_percent_threshold := 0
        vacuum_delete_threshold := 0
        vacuum_max_pages := maxPages
        vacuum_max_ms := maxMs }
    source := "" }

/-- Opens the file at the DbInner level for inspection and
manual rounds (triggers disarmed; frame_count 64 as in the
C++ `open_inner`). -/
private def openInner (h : Harness) (base : String) :
    IO (Option DbInner) := do
  let loaded : LoadedConfig :=
    { config :=
        { (quietConfig 100000 100000).config with frame_count := 64 }
      source := "" }
  match ← DbInner.openExisting base loaded with
  | .ok inner => check h true "spill: open inner"; return some inner
  | .error _ => check h false "spill: open inner"; return none

private def beginParts (h : Harness) (db : Db) :
    IO (Option Tx.BeginParts) := do
  match ← db.begin with
  | .ok parts => check h true "spill: begin"; return some parts
  | .error _ => check h false "spill: begin"; return none

private def commitPut (h : Harness) (db : Db) (key : ByteArray)
    (val : ByteArray) : IO Unit := do
  match ← beginParts h db with
  | none => return
  | some parts =>
    let tx := Tx.ofParts db.txDb parts
    expectOk h (← tx.put key val) "spill: commit put"
    expectOk h (← tx.commit) "spill: commit put commit"

private def getOpt (h : Harness) (tx : Tx) (key : ByteArray) :
    IO (Option ByteArray) := do
  match ← tx.get key with
  | .ok v => return some v
  | .error e =>
    checkEq h e.error Error.notFound "spill: get error is NotFound"
    return none

private def committedGet (h : Harness) (db : Db)
    (key : ByteArray) : IO (Option ByteArray) := do
  match ← beginParts h db with
  | none => return none
  | some parts =>
    let tx := Tx.ofParts db.txDb parts
    let out ← getOpt h tx key
    expectOk h (← tx.commit) "spill: commit get"
    return out

private def committedNotFound (h : Harness) (db : Db)
    (key : ByteArray) : IO Bool := do
  match ← db.begin with
  | .error _ => check h false "spill: begin not-found"; return false
  | .ok parts =>
    check h true "spill: begin not-found"
    let tx := Tx.ofParts db.txDb parts
    let value ← tx.get key
    expectOk h (← tx.rollback) "spill: rollback not-found"
    match value with
    | .error es => return es.error == Error.notFound
    | .ok _ => return false

private def checkDbShutdown (h : Harness) (db : Db) : IO Unit := do
  expectOk h (← db.shutdown) "spill: shutdown"

/-- The in-leaf segment of `key`, newest first. -/
private def chainOf (h : Harness) (inner : DbInner)
    (key : ByteArray) : IO (Array Tree.VersionInfo) := do
  let tree := Tree.new inner.treeDb
  let out ← IO.mkRef #[]
  match ← tree.visitChain key fun c => out.set c with
  | .ok () => check h true "spill: visit chain"
  | .error _ => check h false "spill: visit chain"
  return ← out.get

/-- Every spill batch of `key`, newest batch first, read
through the chain links. -/
private def batchesOf (h : Harness) (inner : DbInner)
    (key : ByteArray) : IO (Array BatchContents) := do
  let chain ← chainOf h inner key
  if chain.isEmpty then return #[]
  let oc : OverflowChains := { db := inner.chainDb }
  let mut out : Array BatchContents := #[]
  let mut head := chain[chain.size - 1]!.versionChainHead
  while head != 0 do
    match ← oc.readBatch head with
    | .error _ =>
      check h false "spill: read batch"
      head := 0
    | .ok batch =>
      out := out.push batch
      head := batch.previousBatchHead
      check h (out.size < 10000) "spill: batch cycle guard"
      if out.size >= 10000 then head := 0
  return out

/-- A batch record's value, materialised: the stored bytes
when the record holds its value inline, its value chain's
content otherwise. -/
private def recordValue (h : Harness) (inner : DbInner)
    (record : VersionRecord) : IO ByteArray := do
  if record.value.chainHead == 0 then
    return record.value.stored
  let oc : OverflowChains := { db := inner.chainDb }
  match ← oc.readChain record.value.chainHead
      record.value.totalLength kChainKindValue with
  | .ok bytes => return bytes
  | .error _ =>
    check h false "spill: read record chain"
    return ByteArray.empty

private def checkTreeClean (h : Harness) (inner : DbInner) :
    IO Unit := do
  let checker ← TreeChecker.InvariantChecker.new inner
  let ok ← checker.run
  if !ok then
    IO.eprintln s!"tree checker: {← checker.why}"
  check h ok "spill: tree checker clean"

private def copyFileBytes (h : Harness) (src dst : String) :
    IO Unit := do
  match ← File.open src oRdOnly with
  | .error _ => check h false s!"spill: copy open {src}"
  | .ok f =>
    let size ← match ← f.size with
      | .ok n => pure n
      | .error _ => pure 0
    let data ← f.readAt 0 size.toNat
    f.close
    match data with
    | .error _ => check h false s!"spill: copy read {src}"
    | .ok bytes =>
      match ← File.open dst (oRdWr ||| oCreat ||| oTrunc) with
      | .error _ => check h false s!"spill: copy create {dst}"
      | .ok out =>
        expectOk h (← out.writeAt 0 bytes) s!"spill: copy write {dst}"
        out.close

private def padNum (n width : Nat) : String :=
  String.ofList (List.replicate (width - (toString n).length) '0') ++
    toString n

/-- Copies the DB file and every WAL segment (the
frozen-crash pattern of the vacuum suite): segments are
found by scanning the directory, as in the C++. -/
private def copyDbFiles (h : Harness) (base copy : String) :
    IO Unit := do
  copyFileBytes h base copy
  let path := System.FilePath.mk base
  let fileName := path.fileName.getD ""
  let dir : String := match path.parent with
    | some p => if p.toString.isEmpty then "." else p.toString
    | none => "."
  let pfx := fileName ++ ".wal."
  let entries ← try System.FilePath.readDir ⟨dir⟩ catch _ => pure #[]
  let mut segments : Array String := #[]
  for entry in entries do
    let name := entry.fileName
    if name.length == pfx.length + 10 && name.startsWith pfx then
      segments := segments.push entry.path.toString
  let sorted := segments.qsort (· < ·)
  let mut i := 1
  for segment in sorted do
    copyFileBytes h segment (copy ++ ".wal." ++ padNum i 10)
    i := i + 1

/-- Vacuum rounds that reclaimed at least one version,
counted from the text log's done lines (the vacuum suite's
helper). -/
private def productiveVacuumLines (logPath : String) :
    IO Nat := do
  let text ← readTextFile logPath
  let parts := text.splitOn "versions_reclaimed="
  let mut count := 0
  for part in parts.drop 1 do
    -- strtol semantics: optional sign, then digits.
    let s := part.dropWhile (fun c => c == ' ')
    let (neg, digits) :=
      if s.startsWith "-" then (true, (s.drop 1).takeWhile Char.isDigit)
      else (false, s.takeWhile Char.isDigit)
    if !digits.isEmpty then
      let n := digits.toNat!
      if !neg && n > 0 then count := count + 1
  return count

-- ---------------------------------------------------------------
-- Spill and snapshot reads
-- ---------------------------------------------------------------

private def spillAndSnapshotReads (h : Harness) : IO Unit := do
  let base ← scratchPath "reads"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "spill: reads open"
  | .ok db =>
    check h true "spill: reads open"
    for i in [0:100] do
      commitPut h db (bytesOf "hot") (bytesOf (valueOf i))
    -- Pin a snapshot at update 99's commit; its version
    -- spills into a batch as the writes continue.
    match ← beginParts h db with
    | none => return
    | some pp =>
      let pinned := Tx.ofParts db.txDb pp
      for i in [100:300] do
        commitPut h db (bytesOf "hot") (bytesOf (valueOf i))
      -- The pinned snapshot reads its version out of a
      -- batch — by Get and by ScanRange alike.
      match ← pinned.get (bytesOf "hot") with
      | .ok v =>
        checkEq h (stringOf v) (valueOf 99) "spill: pinned get v99"
      | .error _ => check h false "spill: pinned get v99"
      match ← pinned.scanRange (bytesOf "h") (bytesOf "i") with
      | .error _ => check h false "spill: pinned scan"
      | .ok scanned =>
        checkEq h scanned.size 1 "spill: pinned scan one"
        if scanned.size == 1 then
          checkBytes h scanned[0]!.key (bytesOf "hot")
            "spill: pinned scan key"
          checkEq h (stringOf scanned[0]!.value) (valueOf 99)
            "spill: pinned scan v99"
      expectOk h (← pinned.commit) "spill: pinned commit"
    let latest ← committedGet h db (bytesOf "hot")
    check h (latest == some (bytesOf (valueOf 299)))
      "spill: latest is v299"
    checkDbShutdown h db
  -- The spill really happened: a short in-leaf segment with
  -- a batch link, and several batches behind it.
  match ← openInner h base with
  | none => return
  | some inner =>
    let chain ← chainOf h inner (bytesOf "hot")
    check h (chain.size < 100) "spill: in-leaf segment short"
    check h (!chain.isEmpty &&
      chain[chain.size - 1]!.versionChainHead != 0)
      "spill: batch link present"
    let batches ← batchesOf h inner (bytesOf "hot")
    check h (batches.size >= 3) "spill: at least 3 batches"
    checkTreeClean h inner
    expectOk h (← inner.shutdown) "spill: inner shutdown"
  cleanup base

-- ---------------------------------------------------------------
-- Abort after spill: batch-copy compensation
-- ---------------------------------------------------------------

private def abortAfterSpill (h : Harness) : IO Unit := do
  let base ← scratchPath "abort"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "spill: abort open"
  | .ok db =>
    check h true "spill: abort open"
    commitPut h db (bytesOf "k") (bytesOf "base....")
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      -- Thirty put/delete cycles: each cycle adds one of
      -- the transaction's own versions, and the later
      -- cycles' inserts spill the earlier ones into
      -- batches.
      for i in [0:30] do
        let v := "a" ++ toString i
        let v := v ++ String.ofList (List.replicate (8 - v.length) '.')
        expectOk h (← tx.put (bytesOf "k") (bytesOf v))
          "spill: abort cycle put"
        expectOk h (← tx.delete_ (bytesOf "k"))
          "spill: abort cycle delete"
      -- Sanity mid-flight: the transaction's own view is
      -- the delete it just made.
      expectErr h (← tx.get (bytesOf "k")) .notFound
        "spill: own view is the delete"
      expectOk h (← tx.rollback) "spill: abort rollback"
    -- The committed version beneath is untouched.
    let got ← committedGet h db (bytesOf "k")
    check h (got == some (bytesOf "base....")) "spill: base survives"
    checkDbShutdown h db
  -- The abort removed every one of its versions, in the
  -- leaf and in the batches: the committed version is the
  -- whole chain again, with no batch behind it.
  match ← openInner h base with
  | none => return
  | some inner =>
    let chain ← chainOf h inner (bytesOf "k")
    checkEq h chain.size 1 "spill: chain is one version"
    check h (!chain.isEmpty &&
      chain[chain.size - 1]!.versionChainHead == 0)
      "spill: no batch behind"
    checkTreeClean h inner
    expectOk h (← inner.shutdown) "spill: inner shutdown"
  -- And after a restart the aborted work is still
  -- invisible.
  match ← Db.open base with
  | .error _ => check h false "spill: abort reopen"
  | .ok db =>
    check h true "spill: abort reopen"
    let got ← committedGet h db (bytesOf "k")
    check h (got == some (bytesOf "base...."))
      "spill: base survives restart"
    match ← beginParts h db with
    | none => return
    | some parts =>
      let scan := Tx.ofParts db.txDb parts
      match ← scan.scanRange ByteArray.empty ByteArray.empty with
      | .error _ => check h false "spill: abort scan"
      | .ok all =>
        checkEq h all.size 1 "spill: scan one entry"
        if all.size == 1 then
          checkEq h (stringOf all[0]!.value) "base...."
            "spill: scan value is base"
      expectOk h (← scan.commit) "spill: scan commit"
    checkDbShutdown h db
  cleanup base

-- ---------------------------------------------------------------
-- Recovery erases a batch-resident loser
-- ---------------------------------------------------------------

private def recoveryErasesBatchResidentLoser (h : Harness) :
    IO Unit := do
  let base ← scratchPath "batchloser"
  cleanup base
  let conf := base ++ ".test.conf"
  writeTextFile h conf
    ("memory.transaction_limit_bytes = 1000000\n" ++
     "vacuum.interval_seconds = 0\n" ++
     "vacuum.dead_percent_threshold = 0\n" ++
     "vacuum.delete_threshold = 0\n")
  let loser ← IO.mkRef (0 : TxId)
  match ← Db.openWithOptions base { config_path := conf } with
  | .error _ => check h false "spill: loser open"
  | .ok db =>
    check h true "spill: loser open"
    commitPut h db (bytesOf "k") (bytesOf "base....")
    let big := filled 2000000 0x5A
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      -- The small update is memory-staged and applied at
      -- call time; the oversized one spill-stages and
      -- defers to commit phase 1.
      expectOk h (← tx.put (bytesOf "k") (bytesOf "planted!"))
        "spill: loser put k"
      expectOk h (← tx.put (bytesOf "big") big) "spill: loser put big"
      -- Find the transaction's spill file by scanning the
      -- directory (the C++ construction).
      let path := System.FilePath.mk base
      let fileName := path.fileName.getD ""
      let dir : String := match path.parent with
        | some p => if p.toString.isEmpty then "." else p.toString
        | none => "."
      let pfx := fileName ++ ".spill."
      let mut spill := ""
      let entries ← try System.FilePath.readDir ⟨dir⟩ catch _ =>
        pure #[]
      for entry in entries do
        let name := entry.fileName
        if name.startsWith pfx then
          spill := entry.path.toString
          loser.set (name.drop pfx.length).toNat!.toUInt64
      check h (!spill.isEmpty) "spill: loser spill file found"
      check h ((← loser.get) != 0) "spill: loser id parsed"
      if !spill.isEmpty then
        match ← File.open spill (oWrOnly ||| oTrunc) with
        | .ok f =>
          check h true "spill: truncate spill"
          f.close
        | .error _ => check h false "spill: truncate spill"
      expectErr h (← tx.commit) .io "spill: loser commit fails Io"
    -- The loser's version is invisible already; only its
    -- aborted status keeps it so.
    let seed ← committedGet h db (bytesOf "k")
    check h (seed == some (bytesOf "base...."))
      "spill: loser invisible in-process"
    -- Later committed updates push the loser's record down
    -- the chain and into spill batches.
    for i in [0:150] do
      commitPut h db (bytesOf "k") (bytesOf (valueOf (100 + i)))
    checkDbShutdown h db
  -- The reopen's recovery undo is what removes the record;
  -- afterwards no trace of the loser remains anywhere in
  -- the logical chain, and the newest committed value is
  -- the head.
  match ← Db.open base with
  | .error _ => check h false "spill: loser reopen"
  | .ok db =>
    check h true "spill: loser reopen"
    let got ← committedGet h db (bytesOf "k")
    check h (got == some (bytesOf (valueOf 249)))
      "spill: newest is v249"
    check h (← committedNotFound h db (bytesOf "big"))
      "spill: big not found"
    checkDbShutdown h db
  match ← openInner h base with
  | none => return
  | some inner =>
    let loserId ← loser.get
    let mut loserSeen := false
    for info in ← chainOf h inner (bytesOf "k") do
      if info.creator == loserId then loserSeen := true
    for batch in ← batchesOf h inner (bytesOf "k") do
      for record in batch.records do
        if record.creator == loserId then loserSeen := true
    check h (!loserSeen) "spill: no trace of the loser"
    checkTreeClean h inner
    expectOk h (← inner.shutdown) "spill: inner shutdown"
  cleanup base

-- ---------------------------------------------------------------
-- Vacuum whole-batch rounding under a pinned snapshot
-- ---------------------------------------------------------------

private def vacuumWholeBatchRounding (h : Harness) :
    IO Unit := do
  let base ← scratchPath "rounding"
  cleanup base
  let conf := base ++ ".test.conf"
  let logPath := base ++ ".log"
  writeTextFile h conf
    ("vacuum.interval_seconds = 1\n" ++
     "vacuum.dead_percent_threshold = 1\n" ++
     "vacuum.delete_threshold = 100000000\n" ++
     "vacuum.max_pages = 10000\n" ++
     "vacuum.max_ms = 5000\n" ++
     "log.file = " ++ logPath ++ "\n")
  match ← Db.openWithOptions base { config_path := conf } with
  | .error _ => check h false "spill: rounding open"
  | .ok db =>
    check h true "spill: rounding open"
    for i in [0:31] do
      commitPut h db (bytesOf "k") (bytesOf (valueOf i))
    -- Pin update 30's commit, then write past it.
    match ← beginParts h db with
    | none => return
    | some rp =>
      let reader := Tx.ofParts db.txDb rp
      for i in [31:60] do
        commitPut h db (bytesOf "k") (bytesOf (valueOf i))
      -- Churn on J summons productive rounds (its garbage
      -- crosses the share arm; the appends wake the
      -- scheduler).
      for i in [0:35] do
        commitPut h db (bytesOf "J") (bytesOf ("j" ++ toString i))
      check h (← waitUntil (do
        return (← productiveVacuumLines logPath) > 0) 90000)
        "spill: a productive round ran"
      -- The reader still reads its version — it survived
      -- the round inside its batch.
      match ← reader.get (bytesOf "k") with
      | .ok v =>
        checkEq h (stringOf v) (valueOf 30) "spill: reader reads v30"
      | .error _ => check h false "spill: reader reads v30"
      -- Shutdown with the reader still open: the scheduler
      -- stops first, so no later round can collect the
      -- boundary batch before the inspection below.
      checkDbShutdown h db
  match ← openInner h base with
  | none => return
  | some inner =>
    let chain ← chainOf h inner (bytesOf "k")
    let batches ← batchesOf h inner (bytesOf "k")
    check h (!batches.isEmpty) "spill: batches remain"
    if !batches.isEmpty then
      -- The boundary batch — the one holding update 30's
      -- record — is the OLDEST retained batch, and it is
      -- severed: its previous-batch link is 0.
      let boundary := batches[batches.size - 1]!
      let mut has30 := false
      let mut has29 := false
      for r in boundary.records do
        let v := stringOf (← recordValue h inner r)
        if v == valueOf 30 then has30 := true
        if v == valueOf 29 then has29 := true
      check h has30 "spill: boundary holds v30"
      checkEq h boundary.previousBatchHead 0
        "spill: boundary severed"
      -- Retained ENTIRE: update 29's record is collectable
      -- but the whole-batch rule keeps it in the boundary
      -- batch.
      check h has29 "spill: boundary retains v29 entire"
    -- The round did collect: fewer than the original 60
    -- versions remain — but more than the 30 that strictly
    -- survive (updates 30..59).
    let mut remaining := chain.size
    for b in batches do
      remaining := remaining + b.records.size
    check h (remaining < 60) "spill: round collected some"
    check h (remaining > 30) "spill: rounding retains the excess"
    checkTreeClean h inner
    -- With the snapshot gone, a manual round collects the
    -- rest: the chain is its head alone.
    match ← runVacuumRound inner.vacuumDb with
    | .ok _ => check h true "spill: manual round"
    | .error _ => check h false "spill: manual round"
    let chain2 ← chainOf h inner (bytesOf "k")
    checkEq h chain2.size 1 "spill: chain is head alone"
    check h (!chain2.isEmpty &&
      chain2[chain2.size - 1]!.versionChainHead == 0)
      "spill: no batch after manual round"
    checkTreeClean h inner
    expectOk h (← inner.shutdown) "spill: inner shutdown"
  match ← Db.open base with
  | .error _ => check h false "spill: rounding reopen"
  | .ok db =>
    check h true "spill: rounding reopen"
    let latest ← committedGet h db (bytesOf "k")
    check h (latest == some (bytesOf (valueOf 59)))
      "spill: latest is v59"
    checkDbShutdown h db
  cleanup base

-- ---------------------------------------------------------------
-- Crash mid-spill: a frozen copy reopens consistently
-- ---------------------------------------------------------------

private def crashMidSpill (h : Harness) : IO Unit := do
  let base ← scratchPath "crash"
  cleanup base
  let frozen ← scratchPath "crash-frozen"
  cleanup frozen
  match ← Db.open base with
  | .error _ => check h false "spill: crash open"
  | .ok db =>
    check h true "spill: crash open"
    -- Committed spill traffic on "hot".
    for i in [0:100] do
      commitPut h db (bytesOf "hot") (bytesOf (valueOf i))
    -- An uncommitted transaction whose own versions spill
    -- on "k2" — its work is in the WAL, undecided.
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      for i in [0:30] do
        let v := "u" ++ toString i
        let v := v ++ String.ofList (List.replicate (8 - v.length) '.')
        expectOk h (← tx.put (bytesOf "k2") (bytesOf v))
          "spill: crash cycle put"
        expectOk h (← tx.delete_ (bytesOf "k2"))
          "spill: crash cycle delete"
      -- The freeze: files as they stand, no shutdown — the
      -- crash. The C++ then deliberately leaks the handles
      -- into statics: destroying them would run the close
      -- protocol, which is not what a crash looks like. The
      -- port destroys the ORIGINALS after the freeze
      -- instead (the frozen copy is already byte-identical
      -- and is the thing under test): a leaked Db's
      -- background scheduler tasks would otherwise keep
      -- this process's task runtime alive forever, since a
      -- Lean process does not exit while tasks are pending.
      copyDbFiles h base frozen
      tx.destroy
      db.destroy
  -- Recovery on the frozen copy: the committed key reads at
  -- its newest value and the loser's key is absent.
  match ← Db.open frozen with
  | .error _ => check h false "spill: crash reopen"
  | .ok db =>
    check h true "spill: crash reopen"
    let got ← committedGet h db (bytesOf "hot")
    check h (got == some (bytesOf (valueOf 99)))
      "spill: hot is v99 after crash"
    check h (← committedNotFound h db (bytesOf "k2"))
      "spill: k2 absent after crash"
    checkDbShutdown h db
  match ← openInner h frozen with
  | none => return
  | some inner =>
    checkTreeClean h inner
    expectOk h (← inner.shutdown) "spill: inner shutdown"
  cleanup base
  cleanup frozen

-- ---------------------------------------------------------------
-- Spill interacting with leaf splits
-- ---------------------------------------------------------------

private def spillWithSplits (h : Harness) : IO Unit := do
  let base ← scratchPath "splits"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "spill: splits open"
  | .ok db =>
    check h true "spill: splits open"
    let keyOf := fun (k : Nat) =>
      String.ofList [Char.ofNat ('a'.toNat + k)]
    let roundValue := fun (key : String) (round : Nat) =>
      let v := key ++ "-" ++ toString round
      v ++ String.ofList (List.replicate (8 - v.length) '.')
    -- Twenty rounds over 26 keys: every key's group spills
    -- while the tree grows and splits around them.
    for round0 in [0:20] do
      for k in [0:26] do
        commitPut h db (bytesOf (keyOf k))
          (bytesOf (roundValue (keyOf k) round0))
    match ← beginParts h db with
    | none => return
    | some pp =>
      let pinned := Tx.ofParts db.txDb pp
      for round in [20:40] do
        for k in [0:26] do
          commitPut h db (bytesOf (keyOf k))
            (bytesOf (roundValue (keyOf k) round))
      -- The pinned snapshot's scan resolves every key to
      -- its round-19 value — read across spill batches, in
      -- a tree that has split many times since.
      match ← pinned.scanRange ByteArray.empty ByteArray.empty with
      | .error _ => check h false "spill: pinned scan splits"
      | .ok scanned =>
        checkEq h scanned.size 26 "spill: pinned scan 26"
        for entry in scanned do
          checkEq h (stringOf entry.value)
            (roundValue (stringOf entry.key) 19)
            "spill: pinned scan round 19"
      expectOk h (← pinned.commit) "spill: pinned commit"
    -- The current scan sees round 39 everywhere.
    match ← beginParts h db with
    | none => return
    | some rp =>
      let reader := Tx.ofParts db.txDb rp
      match ← reader.scanRange ByteArray.empty ByteArray.empty with
      | .error _ => check h false "spill: current scan splits"
      | .ok now =>
        checkEq h now.size 26 "spill: current scan 26"
        for entry in now do
          checkEq h (stringOf entry.value)
            (roundValue (stringOf entry.key) 39)
            "spill: current scan round 39"
      expectOk h (← reader.commit) "spill: reader commit"
    checkDbShutdown h db
  match ← openInner h base with
  | none => return
  | some inner =>
    -- At least one key really spilled (its segment carries
    -- a batch link) — the reads above crossed batches.
    let chain ← chainOf h inner (bytesOf "m")
    check h (!chain.isEmpty &&
      chain[chain.size - 1]!.versionChainHead != 0)
      "spill: m carries a batch link"
    checkTreeClean h inner
    expectOk h (← inner.shutdown) "spill: inner shutdown"
  cleanup base

-- ---------------------------------------------------------------
-- FSM batch figures (05 section 2)
-- ---------------------------------------------------------------

/-- A config whose vacuum rounds run on the interval with a
ZERO page quantum: they evaluate (refreshing figures) but
cannot collect. -/
private def figuresConf (h : Harness) (base logPath : String) :
    IO String := do
  let conf := base ++ ".test.conf"
  writeTextFile h conf
    ("vacuum.interval_seconds = 1\n" ++
     "vacuum.dead_percent_threshold = 0\n" ++
     "vacuum.delete_threshold = 0\n" ++
     "vacuum.max_pages = 0\n" ++
     "vacuum.max_ms = 5000\n" ++
     "log.file = " ++ logPath ++ "\n")
  return conf

/-- Waits until a vacuum round has STARTED after the moment
of the call (the round's phase 0 evaluates every leaf,
which is what refreshes the batch figures). -/
private def waitForEvaluatingRound (logPath : String) :
    IO Bool := do
  let before := countOccurrences (← readTextFile logPath)
    "[vacuum] start"
  waitUntil (do
    let now := countOccurrences (← readTextFile logPath)
      "[vacuum] start"
    return now > before) 30000

private def fsmBatchFigures (h : Harness) : IO Unit := do
  -- No snapshot: every batch is wholly collectable, so an
  -- evaluating round sets every batch page's figure to the
  -- full page size.
  let base ← scratchPath "figures"
  cleanup base
  let logPath := base ++ ".log"
  let conf ← figuresConf h base logPath
  match ← Db.openWithOptions base { config_path := conf } with
  | .error _ => check h false "spill: figures open"
  | .ok db =>
    check h true "spill: figures open"
    for i in [0:60] do
      commitPut h db (bytesOf "k") (bytesOf (valueOf i))
    check h (← waitForEvaluatingRound logPath)
      "spill: evaluating round ran"
    checkDbShutdown h db
  match ← openInner h base with
  | none => return
  | some inner =>
    let batches ← batchesOf h inner (bytesOf "k")
    check h (batches.size >= 2) "spill: figures has batches"
    for b in batches do
      for id in b.pages do
        match ← inner.fsm.entry id with
        | some entry =>
          checkEq h entry.garbageBytes 4096
            "spill: batch page fully garbage"
        | none => check h false "spill: batch page has fsm entry"
    expectOk h (← inner.shutdown) "spill: inner shutdown"
  cleanup base
  -- A pinned snapshot: the newest batch holds versions the
  -- snapshot still needs (figure 0); the oldest batch is
  -- wholly collectable (figure 4096 per page).
  let base ← scratchPath "figures2"
  cleanup base
  let logPath := base ++ ".log"
  let conf ← figuresConf h base logPath
  match ← Db.openWithOptions base { config_path := conf } with
  | .error _ => check h false "spill: figures2 open"
  | .ok db =>
    check h true "spill: figures2 open"
    for i in [0:30] do
      commitPut h db (bytesOf "k") (bytesOf (valueOf i))
    match ← beginParts h db with
    | none => return
    | some rp =>
      let reader := Tx.ofParts db.txDb rp
      for i in [30:60] do
        commitPut h db (bytesOf "k") (bytesOf (valueOf i))
      check h (← waitForEvaluatingRound logPath)
        "spill: evaluating round ran (pinned)"
      match ← reader.get (bytesOf "k") with
      | .ok v =>
        checkEq h (stringOf v) (valueOf 29) "spill: reader reads v29"
      | .error _ => check h false "spill: reader reads v29"
      checkDbShutdown h db
  match ← openInner h base with
  | none => return
  | some inner =>
    let batches ← batchesOf h inner (bytesOf "k")
    check h (batches.size >= 2) "spill: figures2 has batches"
    if batches.size >= 2 then
      for id in batches[0]!.pages do
        match ← inner.fsm.entry id with
        | some entry =>
          checkEq h entry.garbageBytes 0
            "spill: newest batch figure 0"
        | none => check h false "spill: newest batch has fsm entry"
      for id in batches[batches.size - 1]!.pages do
        match ← inner.fsm.entry id with
        | some entry =>
          checkEq h entry.garbageBytes 4096
            "spill: oldest batch fully garbage"
        | none => check h false "spill: oldest batch has fsm entry"
    expectOk h (← inner.shutdown) "spill: inner shutdown"
  cleanup base

def run (h : Harness) : IO Unit := do
  spillAndSnapshotReads h
  abortAfterSpill h
  recoveryErasesBatchResidentLoser h
  vacuumWholeBatchRounding h
  crashMidSpill h
  spillWithSplits h
  fsmBatchFigures h

end Test.SpillTest
