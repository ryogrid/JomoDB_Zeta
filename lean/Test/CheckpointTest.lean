/-
Port of `tests/checkpoint_test.cpp`: fuzzy checkpoints,
truncation, and the FPI reference point (design-mvcc/03),
driven through the scheduler's interval / WAL-threshold
triggers — since the scheduler round, no commit runs a
checkpoint synchronously, so scenarios WAIT for checkpoints
by counting "[checkpoint] done" lines in the text log,
exactly as the C++ suite does. Check-for-check
correspondence with the C++ file.

Adaptations:
- Keys and values are `ByteArray`; the C++ `std::string`
  keys/values are their UTF-8 bytes, and the scan model is
  a sorted array of byte pairs.
- The C++ file copy helpers move `std::string` payloads
  (byte-preserving); the port copies raw bytes and, like
  the C++, renumbers the copied segments from 1 in order.
- The four writer threads of the fuzzy scenario are
  `IO.asTask` tasks awaited with `IO.wait`.
- The CLI is located as the sibling of the running test
  executable (the C++ uses argv[0]'s directory), with the
  Lake build tree's `bin/jomodb-cli` as a further candidate
  before the C++ fallback `./jomodb-cli`.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.Db
import JomoDB.Open
import JomoDB.LogManager
import JomoDB.MetaPage
import JomoDB.Recovery
import Test.Harness
import Test.TreeChecker

namespace Test.CheckpointTest

open JomoDB
open Test.TreeChecker (bytesLt)

private def scratchPath (name : String) : IO String :=
  Test.scratchPath "checkpoint" name

private def cleanup (base : String) : IO Unit := do
  removeDbFiles base
  removeQuiet (base ++ ".conf")
  removeQuiet (base ++ ".test.conf")
  removeQuiet (base ++ ".log")

/-- Zero-padded 2-digit decimal (the C++ tests' `%02d`). -/
private def pad2 (n : Nat) : String :=
  let s := toString n
  (String.ofList (List.replicate (2 - s.length) '0')) ++ s

-- ------------------------------------------------------------------
-- Shared helpers (the C++ suite's file-local utilities)
-- ------------------------------------------------------------------

private def commitKv (h : Harness) (db : Db) (key val : ByteArray) :
    IO Unit := do
  match ← db.begin with
  | .error _ => check h false "ckpt: begin for commit_kv"
  | .ok parts =>
    let tx := Tx.ofParts db.txDb parts
    match ← tx.put key val with
    | .ok () => check h true "ckpt: put"
    | .error _ => check h false "ckpt: put"
    match ← tx.commit with
    | .ok () => check h true "ckpt: commit"
    | .error _ => check h false "ckpt: commit"

private def committedGet (h : Harness) (db : Db) (key : ByteArray) :
    IO (Option ByteArray) := do
  match ← db.begin with
  | .error _ => check h false "ckpt: begin for get"; return none
  | .ok parts =>
    let tx := Tx.ofParts db.txDb parts
    let out ← match ← tx.get key with
      | .ok v => pure (some v)
      | .error e =>
        checkEq h e.error Error.notFound "ckpt: get error is NotFound"
        pure none
    match ← tx.commit with
    | .ok () => check h true "ckpt: commit get"
    | .error _ => check h false "ckpt: commit get"
    return out

private def scanAll (h : Harness) (db : Db) :
    IO (Array (ByteArray × ByteArray)) := do
  match ← db.begin with
  | .error _ => check h false "ckpt: begin for scan"; return #[]
  | .ok parts =>
    let tx := Tx.ofParts db.txDb parts
    let out ← match ← tx.scanRange ByteArray.empty ByteArray.empty with
      | .ok entries =>
        check h true "ckpt: scan ok"
        pure (entries.map fun e => (e.key, e.value))
      | .error _ => check h false "ckpt: scan ok"; pure #[]
    match ← tx.commit with
    | .ok () => check h true "ckpt: commit scan"
    | .error _ => check h false "ckpt: commit scan"
    return out

/-- `scan_all(db) == model`, with the model sorted by key
bytes before comparing. -/
private def checkModel (h : Harness) (db : Db)
    (model : Array (ByteArray × ByteArray)) (msg : String) :
    IO Unit := do
  let got ← scanAll h db
  let sorted := model.qsort (fun a b => bytesLt a.1 b.1)
  checkEq h got.size sorted.size s!"{msg}: scan size"
  if got.size == sorted.size then
    for i in [0:got.size] do
      checkBytes h got[i]!.1 sorted[i]!.1 s!"{msg}: key {i}"
      checkBytes h got[i]!.2 sorted[i]!.2 s!"{msg}: value {i}"

private def checkDbShutdown (h : Harness) (db : Db)
    (msg : String) : IO Unit := do
  match ← db.shutdown with
  | .ok () => check h true msg
  | .error _ => check h false msg

private def writeTextFile (h : Harness) (path text : String) :
    IO Unit := do
  match ← File.open path (oRdWr ||| oCreat ||| oTrunc) with
  | .error _ => check h false s!"ckpt: write {path}"
  | .ok f =>
    check h true s!"ckpt: write {path}"
    match ← f.writeAt 0 (bytesOf text) with
    | .ok () => check h true "ckpt: written"
    | .error _ => check h false "ckpt: written"
    f.close

/-- The C++ `read_text_file`: the file's content, or "" when
it cannot be read. -/
private def readTextFile (path : String) : IO String := do
  match ← File.open path oRdOnly with
  | .error _ => return ""
  | .ok f =>
    let size ← f.size
    let out ← match size with
      | .error _ => pure ""
      | .ok 0 => pure ""
      | .ok n =>
        match ← f.readAt 0 n.toNat with
        | .error _ => pure ""
        | .ok bytes => pure (stringOf bytes)
    f.close
    return out

private def readFileBytes (h : Harness) (path : String) :
    IO ByteArray := do
  match ← File.open path oRdOnly with
  | .error _ => check h false s!"ckpt: copy open {path}"; return ByteArray.empty
  | .ok f =>
    let size ← f.size
    let out ← match size with
      | .error _ => check h false "ckpt: copy size"; pure ByteArray.empty
      | .ok n =>
        match ← f.readAt 0 n.toNat with
        | .error _ => check h false "ckpt: copy read"; pure ByteArray.empty
        | .ok bytes => pure bytes
    f.close
    return out

private def writeFileBytes (h : Harness) (path : String)
    (bytes : ByteArray) : IO Unit := do
  match ← File.open path (oRdWr ||| oCreat ||| oTrunc) with
  | .error _ => check h false s!"ckpt: copy create {path}"
  | .ok f =>
    match ← f.writeAt 0 bytes with
    | .ok () => check h true "ckpt: copy written"
    | .error _ => check h false "ckpt: copy written"
    f.close

-- ------------------------------------------------------------------
-- Checkpoint-completion signals in the text log
-- ------------------------------------------------------------------

private def countOccurrences (text needle : String) : Nat :=
  (text.splitOn needle).length - 1

private def checkpointsDone (logPath : String) : IO Nat := do
  return countOccurrences (← readTextFile logPath) "[checkpoint] done"

/-- Polls until at least `atLeast` checkpoints have completed
or the deadline passes; returns the final count. -/
private def waitCheckpointsDone (logPath : String) (atLeast : Nat)
    (timeoutMs : Nat := 30000) : IO Nat := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  let mut count ← checkpointsDone logPath
  while count < atLeast && (← IO.monoMsNow) < deadline do
    IO.sleep 10
    count ← checkpointsDone logPath
  return count

/-- Waits until a checkpoint completes after a fresh trigger:
the `nudge` appends at least one record (arming the
threshold trigger), repeated until a completion lands after
one of the nudges. -/
private def waitNextCheckpoint (logPath : String)
    (nudge : IO Unit) : IO Bool := do
  let before ← checkpointsDone logPath
  for _ in [0:50] do
    nudge
    let deadline := (← IO.monoMsNow) + 3000
    let mut landed := false
    while !landed && (← IO.monoMsNow) < deadline do
      if (← checkpointsDone logPath) > before then
        landed := true
      else
        IO.sleep 10
    if landed then
      return true
  return false

/-- Waits until the done count has been stable for `quietMs`
(30 s overall); returns the final count. -/
private def waitCheckpointsQuiet (logPath : String)
    (quietMs : Nat) : IO Nat := do
  let mut last ← checkpointsDone logPath
  let mut lastChange ← IO.monoMsNow
  let overall := lastChange + 30000
  let mut stable := false
  while !stable && (← IO.monoMsNow) < overall do
    IO.sleep 50
    let count ← checkpointsDone logPath
    if count != last then
      last := count
      lastChange ← IO.monoMsNow
    else if (← IO.monoMsNow) - lastChange >= quietMs then
      stable := true
  return last

-- ------------------------------------------------------------------
-- Segment files, copies, meta selection, log scans
-- ------------------------------------------------------------------

private def segmentPath (base : String) (index : Nat) : String :=
  base ++ ".wal." ++ (toString (10000000000 + index)).drop 1

/-- The indices of the segment files that currently exist,
in order — enumerated from the directory, since truncation
unlinks whole early segments. -/
private def segmentIndices (base : String) : IO (Array Nat) := do
  let path := System.FilePath.mk base
  let fileName := path.fileName.getD ""
  let dir : String := match path.parent with
    | some p => if p.toString.isEmpty then "." else p.toString
    | none => "."
  let entries ← try System.FilePath.readDir ⟨dir⟩ catch _ => pure #[]
  let walPrefix := fileName ++ ".wal."
  let mut out : Array Nat := #[]
  for e in entries do
    let name := e.fileName
    if name.startsWith walPrefix then
      let suffix := name.drop walPrefix.length
      if suffix.length == 10 && suffix.all (·.isDigit) then
        out := out.push suffix.toNat!
  return out.qsort (· < ·)

private def copyDbFiles (h : Harness) (srcBase dstBase : String) :
    IO Unit := do
  writeFileBytes h dstBase (← readFileBytes h srcBase)
  let indices ← segmentIndices srcBase
  let mut i : Nat := 1
  for index in indices do
    writeFileBytes h (segmentPath dstBase i)
      (← readFileBytes h (segmentPath srcBase index))
    i := i + 1

/-- The meta selection an open would make (both copies read
raw). -/
private def readMetaSelection (dbPath : String) : IO MetaSelection := do
  let readCopy (id : PageId) : IO PageImage := do
    match ← File.open dbPath oRdOnly with
    | .error _ => return ⟨Array.replicate kPageSize 0⟩
    | .ok f =>
      let r ← f.readAt (id * kPageSize.toUInt64) kPageSize
      f.close
      match r with
      | .ok img => return img
      | .error _ => return ⟨Array.replicate kPageSize 0⟩
  return selectMetaPage (← readCopy kMetaCopyAPageId)
    (← readCopy kMetaCopyBPageId)

/-- Every record of the retained log, in LSN order. -/
private def scanLog (h : Harness) (base : String)
    (segmentSize : UInt64) : IO (Array (Lsn × LogRecord)) := do
  match ← LogReader.open base segmentSize with
  | .error _ => check h false "ckpt: scan_log reader opens"; return #[]
  | .ok reader =>
    check h true "ckpt: scan_log reader opens"
    let scanner ← LogReader.scannerFrom reader reader.firstLsn
    let mut out : Array (Lsn × LogRecord) := #[]
    let mut done := false
    while !done do
      match ← LogReader.Scanner.next scanner with
      | .error _ =>
        check h false "ckpt: scan_log next"
        done := true
      | .ok none => done := true
      | .ok (some item) => out := out.push (item.lsn, item.decoded.record)
    reader.close
    return out

-- ------------------------------------------------------------------
-- Scenarios
-- ------------------------------------------------------------------

private def directCheckpointEntry (h : Harness) : IO Unit := do
  let base ← scratchPath "direct"
  cleanup base
  match ← DbInner.createWithOptions base { frame_count := 16 } with
  | .error _ => check h false "ckpt-direct: create"
  | .ok inner =>
    check h true "ckpt-direct: create"
    let createdCkpt := (← inner.metaSnapshot).lastCheckpointLsn
    check h (createdCkpt != 0) "ckpt-direct: creation checkpoint exists"
    match ← inner.runCheckpoint with
    | .error _ => check h false "ckpt-direct: run_checkpoint"
    | .ok outcome =>
      check h true "ckpt-direct: run_checkpoint"
      check h (outcome.beginLsn > createdCkpt)
        "ckpt-direct: begin after creation"
      check h (outcome.endLsn > outcome.beginLsn)
        "ckpt-direct: end after begin"
      checkEq h outcome.attEntries 0 "ckpt-direct: ATT empty"
      checkEq h outcome.dptPages 0 "ckpt-direct: DPT empty"
      checkEq h outcome.redoStartLsn outcome.endLsn
        "ckpt-direct: redo point is the End record"
      checkEq h outcome.logStartLsn 0 "ckpt-direct: log start 0"
      checkEq h (← inner.metaSnapshot).lastCheckpointLsn outcome.endLsn
        "ckpt-direct: meta republished"
      checkEq h (← inner.lastCheckpointEndLsn) outcome.endLsn
        "ckpt-direct: last end LSN tracked"
    -- A second run immediately after also completes.
    match ← inner.runCheckpoint with
    | .ok _ => check h true "ckpt-direct: second run completes"
    | .error _ => check h false "ckpt-direct: second run completes"
    match ← inner.shutdown with
    | .ok () => check h true "ckpt-direct: shutdown"
    | .error _ => check h false "ckpt-direct: shutdown"
  cleanup base

private def fuzzyCheckpointUnderLoad (h : Harness) : IO Unit := do
  let base ← scratchPath "load"
  let copyBase ← scratchPath "load-copy"
  cleanup base
  cleanup copyBase
  let conf := base ++ ".test.conf"
  let logPath := base ++ ".log"
  writeTextFile h conf
    ("checkpoint.interval_seconds = 0\n" ++
     "checkpoint.wal_threshold_bytes = 1\n" ++
     "log.file = " ++ logPath ++ "\n")
  match ← Db.openWithOptions base { config_path := conf } with
  | .error _ => check h false "ckpt-load: open"
  | .ok db =>
    check h true "ckpt-load: open"
    -- Four writer threads × 30 rounds over disjoint keys.
    let mut tasks : Array (Task (Except IO.Error Unit)) := #[]
    for t in [0:4] do
      let task ← IO.asTask (prio := .dedicated) do
        for r in [0:30] do
          commitKv h db
            (bytesOf ("t" ++ toString t ++ "k" ++ pad2 (r % 20)))
            (bytesOf ("v" ++ toString r))
      tasks := tasks.push task
    for task in tasks do
      let _ ← IO.wait task
    -- Each key's final value is its thread's last round.
    let mut model : Array (ByteArray × ByteArray) := #[]
    for t in [0:4] do
      for j in [0:20] do
        let last := if j + 20 < 30 then j + 20 else j
        model := model.push
          (bytesOf ("t" ++ toString t ++ "k" ++ pad2 j),
           bytesOf ("v" ++ toString last))
    checkModel h db model "ckpt-load: model after load"
    -- At least three runtime checkpoints on top of creation.
    check h ((← waitCheckpointsDone logPath 4) >= 4)
      "ckpt-load: four checkpoints completed"
    -- Let the scheduler go quiet before freezing the files.
    let _ ← waitCheckpointsQuiet logPath 2000
    -- Freeze the files mid-session: the copy is the crash state.
    copyDbFiles h base copyBase
    checkDbShutdown h db "ckpt-load: shutdown"
    -- The frozen log holds runtime checkpoints, at least one
    -- with a non-empty DPT snapshot.
    let records ← scanLog h copyBase kLogSegmentSize
    let mut endCheckpoints : Nat := 0
    let mut sawNonemptyDpt := false
    for (_, record) in records do
      if record.type == .endCheckpoint then
        endCheckpoints := endCheckpoints + 1
        if !record.dpt.isEmpty then
          sawNonemptyDpt := true
    check h (endCheckpoints >= 3) "ckpt-load: at least 3 EndCheckpoints"
    check h sawNonemptyDpt "ckpt-load: a non-empty DPT snapshot"
    -- Analysis of the frozen copy starts at the named
    -- checkpoint's Begin record.
    match ← LogReader.open copyBase kLogSegmentSize with
    | .error _ => check h false "ckpt-load: reader opens (analysis)"
    | .ok reader =>
      check h true "ckpt-load: reader opens (analysis)"
      let metaPage := (← readMetaSelection copyBase).metaPage
      check h (metaPage.lastCheckpointLsn != 0)
        "ckpt-load: meta names a checkpoint"
      match ← readRecordAt reader metaPage.lastCheckpointLsn with
      | .error _ => check h false "ckpt-load: named record reads"
      | .ok named =>
        check h true "ckpt-load: named record reads"
        check h (named.type == .endCheckpoint)
          "ckpt-load: named record is EndCheckpoint"
        match ← analyzeLog reader metaPage with
        | .error _ => check h false "ckpt-load: analysis runs"
        | .ok analysis =>
          check h true "ckpt-load: analysis runs"
          checkEq h analysis.scanStartLsn named.beginCheckpointLsn
            "ckpt-load: scan starts at the Begin record"
          check h (analysis.scanStartLsn > 0)
            "ckpt-load: scan start is past 0"
      reader.close
    -- The crash copy recovers exactly the committed model.
    match ← Db.open copyBase with
    | .error _ => check h false "ckpt-load: open copy"
    | .ok db2 =>
      check h true "ckpt-load: open copy"
      checkModel h db2 model "ckpt-load: model after recovery"
      checkDbShutdown h db2 "ckpt-load: shutdown copy"
  cleanup base
  cleanup copyBase

private def loserSpanningTwoCheckpoints (h : Harness) : IO Unit := do
  let base ← scratchPath "loser2ckpt"
  let copyBase ← scratchPath "loser2ckpt-copy"
  cleanup base
  cleanup copyBase
  let conf := base ++ ".test.conf"
  let logPath := base ++ ".log"
  writeTextFile h conf
    ("checkpoint.interval_seconds = 0\n" ++
     "checkpoint.wal_threshold_bytes = 1\n" ++
     "log.file = " ++ logPath ++ "\n")
  match ← Db.openWithOptions base { config_path := conf } with
  | .error _ => check h false "ckpt-loser: open"
  | .ok db =>
    check h true "ckpt-loser: open"
    commitKv h db (bytesOf "sentinel") (bytesOf "keep")
    match ← db.begin with
    | .error _ => check h false "ckpt-loser: begin loser"
    | .ok parts =>
      let loser := Tx.ofParts db.txDb parts
      match ← loser.put (bytesOf "victim") (bytesOf "v1") with
      | .ok () => check h true "ckpt-loser: loser put v1"
      | .error _ => check h false "ckpt-loser: loser put v1"
      commitKv h db (bytesOf "filler") (bytesOf "a")
      -- Fuzzy checkpoint 1 completes after victim=v1.
      check h (← waitNextCheckpoint logPath
        (commitKv h db (bytesOf "nudge") (bytesOf "x")))
        "ckpt-loser: checkpoint 1 completed"
      -- The same leaf page is re-dirtied in a new epoch.
      match ← loser.put (bytesOf "victim") (bytesOf "v2") with
      | .ok () => check h true "ckpt-loser: loser put v2"
      | .error _ => check h false "ckpt-loser: loser put v2"
      commitKv h db (bytesOf "filler") (bytesOf "b")
      check h (← waitNextCheckpoint logPath
        (commitKv h db (bytesOf "nudge") (bytesOf "x")))
        "ckpt-loser: checkpoint 2a completed"
      check h (← waitNextCheckpoint logPath
        (commitKv h db (bytesOf "nudge") (bytesOf "x")))
        "ckpt-loser: checkpoint 2b completed"
      -- Freeze once the scheduler is quiet (loser still open).
      let _ ← waitCheckpointsQuiet logPath 2000
      copyDbFiles h base copyBase
    checkDbShutdown h db "ckpt-loser: shutdown"
    match ← Db.open copyBase with
    | .error _ => check h false "ckpt-loser: open copy"
    | .ok db2 =>
      check h true "ckpt-loser: open copy"
      -- Both of the loser's writes are undone.
      match ← committedGet h db2 (bytesOf "victim") with
      | none => check h true "ckpt-loser: victim gone"
      | some _ => check h false "ckpt-loser: victim gone"
      match ← committedGet h db2 (bytesOf "sentinel") with
      | some v =>
        checkBytes h v (bytesOf "keep") "ckpt-loser: sentinel intact"
      | none => check h false "ckpt-loser: sentinel intact"
      match ← committedGet h db2 (bytesOf "filler") with
      | some v => checkBytes h v (bytesOf "b") "ckpt-loser: filler intact"
      | none => check h false "ckpt-loser: filler intact"
      checkDbShutdown h db2 "ckpt-loser: shutdown copy"
  cleanup base
  cleanup copyBase

private def truncationUnlinksSegments (h : Harness) : IO Unit := do
  let base ← scratchPath "truncate"
  cleanup base
  let conf := base ++ ".test.conf"
  let logPath := base ++ ".log"
  writeTextFile h conf
    ("wal.segment_size_bytes = 16384\n" ++
     "checkpoint.interval_seconds = 0\n" ++
     "checkpoint.wal_threshold_bytes = 1\n" ++
     "log.file = " ++ logPath ++ "\n")
  let mut model : Array (ByteArray × ByteArray) := #[]
  match ← Db.openWithOptions base { config_path := conf } with
  | .error _ => check h false "ckpt-truncate: open"
  | .ok db =>
    check h true "ckpt-truncate: open"
    let value48 := filled 48 'x'.toNat.toUInt8
    for i in [0:400] do
      let key := bytesOf ("k" ++ pad2 (i % 16))
      let val := value48 ++ bytesOf (toString i)
      commitKv h db key val
      model := match model.findIdx? (fun e => e.1 == key) with
        | some idx => model.set! idx (key, val)
        | none => model.push (key, val)
    checkModel h db model "ckpt-truncate: model"
    check h ((← waitCheckpointsDone logPath 2) >= 2)
      "ckpt-truncate: runtime checkpoints ran"
    checkDbShutdown h db "ckpt-truncate: shutdown"
  -- Segment 1 is gone; the retained run is short; the meta
  -- page's log start is the first retained segment's start.
  check h (!(← pathExists (segmentPath base 1)))
    "ckpt-truncate: segment 1 unlinked"
  let remaining ← segmentIndices base
  check h (!remaining.isEmpty) "ckpt-truncate: some segments remain"
  check h (remaining.size <= 4) "ckpt-truncate: retained run is short"
  let metaPage := (← readMetaSelection base).metaPage
  check h (metaPage.logStartLsn > 0) "ckpt-truncate: log start advanced"
  checkEq h (metaPage.logStartLsn % 16384) 0
    "ckpt-truncate: log start on a segment boundary"
  if !remaining.isEmpty then
    checkEq h remaining[0]!.toUInt64 (metaPage.logStartLsn / 16384 + 1)
      "ckpt-truncate: first retained segment matches log start"
  match ← LogReader.open base 16384 with
  | .error _ => check h false "ckpt-truncate: reader opens"
  | .ok reader =>
    check h true "ckpt-truncate: reader opens"
    checkEq h reader.firstLsn metaPage.logStartLsn
      "ckpt-truncate: reader starts at log start"
    reader.close
  -- Reopening with no config file preserves the data.
  match ← Db.open base with
  | .error _ => check h false "ckpt-truncate: reopen"
  | .ok db =>
    check h true "ckpt-truncate: reopen"
    checkModel h db model "ckpt-truncate: model after reopen"
    checkDbShutdown h db "ckpt-truncate: shutdown (2)"
  cleanup base

private def inflightTxPinsTruncation (h : Harness) : IO Unit := do
  let base ← scratchPath "pin"
  cleanup base
  let conf := base ++ ".test.conf"
  let logPath := base ++ ".log"
  writeTextFile h conf
    ("wal.segment_size_bytes = 16384\n" ++
     "checkpoint.interval_seconds = 0\n" ++
     "checkpoint.wal_threshold_bytes = 1\n" ++
     "log.file = " ++ logPath ++ "\n")
  match ← Db.openWithOptions base { config_path := conf } with
  | .error _ => check h false "ckpt-pin: open"
  | .ok db =>
    check h true "ckpt-pin: open"
    let fillerValue := filled 48 'f'.toNat.toUInt8
    let filler (n : Nat) : IO Unit := do
      for i in [0:n] do
        commitKv h db (bytesOf ("f" ++ pad2 (i % 16))) fillerValue
    let tailIndex : IO Nat := do
      let indices ← segmentIndices base
      return indices.foldl max 0
    -- Grow the log until its tail reaches the fourth segment.
    for _ in [0:1000] do
      if (← tailIndex) < 4 then
        filler 1
    check h ((← tailIndex) >= 4) "ckpt-pin: tail reached segment 4"
    -- Advance to a fresh tail segment.
    let mut freshIndex : Nat := 0
    for _ in [0:1000] do
      if freshIndex == 0 then
        let before ← tailIndex
        filler 1
        let after ← tailIndex
        if after > before then
          freshIndex := after
    check h (freshIndex > 0) "ckpt-pin: fresh segment reached"
    let pinnedSegment := segmentPath base freshIndex
    check h (← pathExists pinnedSegment) "ckpt-pin: pinned segment exists"
    match ← db.begin with
    | .error _ => check h false "ckpt-pin: begin long tx"
    | .ok parts =>
      let longTx := Tx.ofParts db.txDb parts
      match ← longTx.put (bytesOf "pinned") (bytesOf "pinned-value") with
      | .ok () => check h true "ckpt-pin: long tx put"
      | .error _ => check h false "ckpt-pin: long tx put"
      let doneBefore ← checkpointsDone logPath
      filler 30
      -- A checkpoint completed while the tx was in flight,
      -- and the segment still stands.
      check h ((← waitCheckpointsDone logPath (doneBefore + 1)) >
          doneBefore)
        "ckpt-pin: checkpoint completed in flight"
      check h (← pathExists pinnedSegment)
        "ckpt-pin: segment pinned by the ATT term"
      match ← longTx.commit with
      | .ok () => check h true "ckpt-pin: long tx commit"
      | .error _ => check h false "ckpt-pin: long tx commit"
      filler 60
      check h (← waitNextCheckpoint logPath (filler 1))
        "ckpt-pin: first fresh checkpoint"
      check h (← waitNextCheckpoint logPath (filler 1))
        "ckpt-pin: second fresh checkpoint"
      check h (!(← pathExists pinnedSegment))
        "ckpt-pin: segment unlinked after commit"
      match ← committedGet h db (bytesOf "pinned") with
      | some v =>
        checkBytes h v (bytesOf "pinned-value")
          "ckpt-pin: pinned value committed"
      | none => check h false "ckpt-pin: pinned value committed"
    checkDbShutdown h db "ckpt-pin: shutdown"
  cleanup base

private def fpiReferencePoint (h : Harness) : IO Unit := do
  -- Database A: a runtime checkpoint between the two commits.
  let baseA ← scratchPath "fpia"
  cleanup baseA
  let conf := baseA ++ ".test.conf"
  let logPath := baseA ++ ".log"
  writeTextFile h conf
    ("checkpoint.interval_seconds = 0\n" ++
     "checkpoint.wal_threshold_bytes = 1\n" ++
     "log.file = " ++ logPath ++ "\n")
  match ← Db.openWithOptions baseA { config_path := conf } with
  | .error _ => check h false "ckpt-fpi-a: open"
  | .ok db =>
    check h true "ckpt-fpi-a: open"
    commitKv h db (bytesOf "a") (bytesOf "1")  -- FPI + Update
    check h ((← waitCheckpointsDone logPath 2) >= 2)
      "ckpt-fpi-a: runtime checkpoint completed"
    commitKv h db (bytesOf "b") (bytesOf "2")  -- FPI iff it moved
    checkDbShutdown h db "ckpt-fpi-a: shutdown"
  let recordsA ← scanLog h baseA kLogSegmentSize
  let mut endCheckpoints : Array Lsn := #[]
  let mut rootImages : Array Lsn := #[]
  for (lsn, record) in recordsA do
    if record.type == .endCheckpoint then
      endCheckpoints := endCheckpoints.push lsn
    if record.type == .pageImage && record.pageId == kFirstTreePageId then
      rootImages := rootImages.push lsn
  check h (endCheckpoints.size >= 3) "ckpt-fpi-a: at least 3 checkpoints"
  checkEq h rootImages.size 2 "ckpt-fpi-a: two root FPIs"
  if endCheckpoints.size >= 2 && rootImages.size == 2 then
    check h (rootImages[1]! > endCheckpoints[1]!)
      "ckpt-fpi-a: second FPI after the runtime checkpoint"
    check h (rootImages[0]! > endCheckpoints[0]!)
      "ckpt-fpi-a: first FPI after creation"
  cleanup baseA
  -- Database B: no runtime checkpoint — exactly one FPI.
  let baseB ← scratchPath "fpib"
  cleanup baseB
  match ← Db.open baseB with
  | .error _ => check h false "ckpt-fpi-b: open"
  | .ok db =>
    check h true "ckpt-fpi-b: open"
    commitKv h db (bytesOf "a") (bytesOf "1")
    commitKv h db (bytesOf "b") (bytesOf "2")
    checkDbShutdown h db "ckpt-fpi-b: shutdown"
  let recordsB ← scanLog h baseB kLogSegmentSize
  let mut rootImageCount : Nat := 0
  for (_, record) in recordsB do
    if record.type == .pageImage && record.pageId == kFirstTreePageId then
      rootImageCount := rootImageCount + 1
  checkEq h rootImageCount 1 "ckpt-fpi-b: exactly one root FPI"
  cleanup baseB

/-- Stage 8 regression: the epoch FPI seed. A page written back
and re-dirtied by a span record inside one checkpoint epoch
keeps the FPI that opened the epoch, and the next checkpoint's
snapshot seeds the page's DPT entry at the FPI's position —
not the span's — so the record at the seeded recLSN is the
PageImage itself (shape (α) of the Stage 6 proof work). The
control half pins the unchanged case: an episode with no
intervening write-back seeds at its first record as before. -/
private def epochFpiSeed (h : Harness) : IO Unit := do
  let base ← scratchPath "fpiseed"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "ckpt-seed: open"
  | .ok db =>
    check h true "ckpt-seed: open"
    let rootId ← db.inner.rootPageId
    -- Episode 1: the first commit fires the FPI trigger on
    -- the root leaf (its stamp predates the creation
    -- checkpoint's End), so the log gains a PageImage and an
    -- Update for it.
    commitKv h db (bytesOf "a") (bytesOf "1")
    -- Write the root leaf back: its frame goes clean. The
    -- epoch FPI memory must survive this — it is the whole
    -- point of the fix.
    match ← db.inner.pool.flushPages #[rootId] with
    | .ok () => check h true "ckpt-seed: write-back"
    | .error _ => check h false "ckpt-seed: write-back"
    -- Episode 1 continues: a span-only re-dirtying. The
    -- page's stamp is past the creation End, so no new FPI
    -- fires; the frame recLSN becomes this Update's position.
    commitKv h db (bytesOf "b") (bytesOf "2")
    -- Checkpoint 1 (manual, fuzzy): the snapshot must seed
    -- the root page at the FPI position.
    match ← db.inner.runCheckpoint with
    | .error _ => check h false "ckpt-seed: checkpoint 1"
    | .ok outcome =>
      check h true "ckpt-seed: checkpoint 1"
      checkEq h outcome.dptPages 1 "ckpt-seed: one DPT page"
      let records ← scanLog h base kLogSegmentSize
      let mut ends : Array (Lsn × LogRecord) := #[]
      let mut creationEnd : Lsn := 0
      for (lsn, record) in records do
        if record.type == .endCheckpoint then
          if creationEnd == 0 then creationEnd := lsn
          ends := ends.push (lsn, record)
      checkEq h ends.size 2 "ckpt-seed: two EndCheckpoints so far"
      -- The episode FPI: the first root PageImage after the
      -- creation checkpoint. The re-dirtying span: the last
      -- root Update before checkpoint 1's End.
      let mut fpiLsn : Lsn := 0
      let mut spanLsn : Lsn := 0
      let mut seed1 : Lsn := 0
      if ends.size == 2 then
        let ckpt1End := ends[1]!.2
        for (lsn, record) in records do
          if record.pageId == rootId then
            if record.type == .pageImage && lsn > creationEnd &&
                fpiLsn == 0 then
              fpiLsn := lsn
            if record.type == .update && lsn < ends[1]!.1 then
              spanLsn := lsn
        for entry in ckpt1End.dpt do
          if entry.pageId == rootId then seed1 := entry.recLsn
      check h (fpiLsn != 0) "ckpt-seed: episode FPI present"
      check h (spanLsn > fpiLsn)
        "ckpt-seed: span re-dirtying after the FPI"
      checkEq h seed1 fpiLsn
        "ckpt-seed: DPT seed is the FPI position"
      checkEq h outcome.redoStartLsn fpiLsn
        "ckpt-seed: redo start is the FPI position"
      -- Control: a fresh episode with no intervening
      -- write-back. The root page's stamp now predates
      -- checkpoint 1's End, so this commit fires a new FPI,
      -- which is the episode's first record; the next
      -- snapshot seeds there — the frame recLSN, unchanged
      -- by the fix.
      commitKv h db (bytesOf "c") (bytesOf "3")
      match ← db.inner.runCheckpoint with
      | .error _ => check h false "ckpt-seed: checkpoint 2"
      | .ok outcome2 =>
        check h true "ckpt-seed: checkpoint 2"
        checkEq h outcome2.dptPages 1
          "ckpt-seed: one DPT page (control)"
        let records2 ← scanLog h base kLogSegmentSize
        let mut ends2 : Array (Lsn × LogRecord) := #[]
        for item in records2 do
          if item.2.type == .endCheckpoint then
            ends2 := ends2.push item
        checkEq h ends2.size 3
          "ckpt-seed: three EndCheckpoints so far"
        let mut fpi2 : Lsn := 0
        let mut seed2 : Lsn := 0
        if ends2.size == 3 then
          for (lsn, record) in records2 do
            if record.pageId == rootId &&
                record.type == .pageImage && lsn > ends[1]!.1 then
              if fpi2 == 0 then fpi2 := lsn
          for entry in ends2[2]!.2.dpt do
            if entry.pageId == rootId then seed2 := entry.recLsn
        check h (fpi2 > ends[1]!.1)
          "ckpt-seed: control FPI after checkpoint 1"
        checkEq h seed2 fpi2
          "ckpt-seed: control seed is the episode's first record"
        checkEq h outcome2.redoStartLsn fpi2
          "ckpt-seed: control redo start"
    checkDbShutdown h db "ckpt-seed: shutdown"
  cleanup base

/-- Stage 8 regression, the seed rule's other direction: an
FPI emitted AFTER the frame recLSN. The episode opens
span-only — write-back, then a span re-dirtying, as in
`epochFpiSeed` — and while the page is still dirty with the
span as its frame recLSN, a PageImage for it lands later in
the log (the trigger firing again mid-episode, after a
checkpoint completion advanced the reference point past the
page's stamp) and refreshes the epoch entry to that later
position. The next checkpoint must seed the page at the
later FPI, not at the span: the FPI's before-image already
reflects the span, and redo's stamp-gated PageImage
installation replays from it for torn and intact copies
alike, while the span is not an image and cannot repair a
torn page. (Seeding at the minimum of the two positions
would name the span — the defect this scenario pins.)

The mid-episode FPI is driven at the sink interface — a
genuine PageImage record appended through
`DbInner.appendLogRecord`, followed by the pool's
`notePageRecord` / `noteEpochFpi`, the calls `Tx`'s FPI sink
makes when the trigger fires — as in the C++ `fpi_seed_rule`
test: a fuzzy checkpoint flushes its snapshot's pages in
step 3, so a page dirty at the snapshot cannot be held dirty
across a completion by a sequential commit script, and the
state the seed rule must handle is constructed directly. -/
private def epochFpiSeedLateFpi (h : Harness) : IO Unit := do
  let base ← scratchPath "fpiseed2"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "ckpt-seed2: open"
  | .ok db =>
    check h true "ckpt-seed2: open"
    let rootId ← db.inner.rootPageId
    -- The episode opens with the trigger's FPI (the root
    -- leaf's stamp predates the creation checkpoint's End),
    -- then the page is written back and re-dirtied by a span
    -- only, exactly as in `epochFpiSeed`: the frame recLSN
    -- is now the span's position.
    commitKv h db (bytesOf "a") (bytesOf "1")
    match ← db.inner.pool.flushPages #[rootId] with
    | .ok () => check h true "ckpt-seed2: write-back"
    | .error _ => check h false "ckpt-seed2: write-back"
    commitKv h db (bytesOf "b") (bytesOf "2")
    let records ← scanLog h base kLogSegmentSize
    let mut creationEnd : Lsn := 0
    let mut fpi1 : Lsn := 0
    let mut spanLsn : Lsn := 0
    for (lsn, record) in records do
      if record.type == .endCheckpoint && creationEnd == 0 then
        creationEnd := lsn
      if record.pageId == rootId then
        if record.type == .pageImage && lsn > creationEnd &&
            fpi1 == 0 then
          fpi1 := lsn
        if record.type == .update then
          spanLsn := lsn
    check h (fpi1 != 0) "ckpt-seed2: episode FPI present"
    check h (spanLsn > fpi1) "ckpt-seed2: span after the FPI"
    -- The mid-episode FPI, driven at the sink interface: a
    -- PageImage carrying the page's current image (its stamp
    -- is the span's LSN, the last record applied to it),
    -- appended after the span. `notePageRecord` leaves the
    -- frame recLSN at the span — the page was already dirty —
    -- and `noteEpochFpi` refreshes the epoch entry to this
    -- later position.
    match ← db.inner.pool.fetch rootId .read with
    | .error _ => check h false "ckpt-seed2: fetch root"
    | .ok guard =>
      let image ← guard.bytes
      guard.release
      let record : LogRecord :=
        { type := .pageImage, pageId := rootId, pageImage := image }
      match ← db.inner.appendLogRecord record with
      | .error _ => check h false "ckpt-seed2: mid-episode FPI append"
      | .ok fpi2 =>
        check h true "ckpt-seed2: mid-episode FPI append"
        db.inner.pool.notePageRecord rootId fpi2
        db.inner.pool.noteEpochFpi rootId fpi2
        check h (fpi2 > spanLsn) "ckpt-seed2: FPI after the span"
        -- The further checkpoint: the DPT seed for the page
        -- is the later FPI's position — under a minimum rule
        -- it would be the span's.
        match ← db.inner.runCheckpoint with
        | .error _ => check h false "ckpt-seed2: checkpoint"
        | .ok outcome =>
          check h true "ckpt-seed2: checkpoint"
          checkEq h outcome.dptPages 1 "ckpt-seed2: one DPT page"
          let records2 ← scanLog h base kLogSegmentSize
          let mut seed : Lsn := 0
          for (_, record) in records2 do
            if record.type == .endCheckpoint then
              for entry in record.dpt do
                if entry.pageId == rootId then seed := entry.recLsn
          checkEq h seed fpi2
            "ckpt-seed2: DPT seed is the later FPI position"
          check h (seed != spanLsn)
            "ckpt-seed2: seed is not the span position"
          checkEq h outcome.redoStartLsn fpi2
            "ckpt-seed2: redo start is the later FPI position"
    checkDbShutdown h db "ckpt-seed2: shutdown"
  cleanup base

private def configWiring (h : Harness) : IO Unit := do
  let base ← scratchPath "config"
  cleanup base
  let confSmall := base ++ ".test.conf"
  writeTextFile h confSmall "wal.segment_size_bytes = 16384\n"
  match ← Db.openWithOptions base { config_path := confSmall } with
  | .error _ => check h false "ckpt-config: create"
  | .ok db =>
    check h true "ckpt-config: create"
    commitKv h db (bytesOf "k") (bytesOf "v")
    checkDbShutdown h db "ckpt-config: shutdown"
  checkEq h (← readMetaSelection base).metaPage.logSegmentSize 16384
    "ckpt-config: segment size recorded"
  -- A mismatched segment size on reopen is an error.
  let confBig ← scratchPath "config-big.conf"
  writeTextFile h confBig "wal.segment_size_bytes = 32768\n"
  match ← Db.openWithOptions base { config_path := confBig } with
  | .ok _ => check h false "ckpt-config: mismatched size refused"
  | .error e =>
    checkEq h e.error Error.corrupt "ckpt-config: mismatched size refused"
  removeQuiet confBig
  -- The matching size opens, and so does a plain open.
  match ← Db.openWithOptions base { config_path := confSmall } with
  | .error _ => check h false "ckpt-config: matching size opens"
  | .ok db =>
    check h true "ckpt-config: matching size opens"
    checkDbShutdown h db "ckpt-config: shutdown (2)"
  match ← Db.open base with
  | .error _ => check h false "ckpt-config: plain open"
  | .ok db =>
    check h true "ckpt-config: plain open"
    match ← committedGet h db (bytesOf "k") with
    | some v => checkBytes h v (bytesOf "v") "ckpt-config: value survives"
    | none => check h false "ckpt-config: value survives"
    checkDbShutdown h db "ckpt-config: shutdown (3)"
  cleanup base
  -- Sibling discovery + text log lines.
  let base2 ← scratchPath "configlog"
  cleanup base2
  let logPath := base2 ++ ".log"
  writeTextFile h (base2 ++ ".conf")
    ("log.file = " ++ logPath ++ "\n" ++
     "checkpoint.interval_seconds = 0\n" ++
     "checkpoint.wal_threshold_bytes = 1\n")
  match ← Db.open base2 with
  | .error _ => check h false "ckpt-configlog: open"
  | .ok db =>
    check h true "ckpt-configlog: open"
    commitKv h db (bytesOf "k") (bytesOf "v")
    checkDbShutdown h db "ckpt-configlog: shutdown"
  let logText ← readTextFile logPath
  check h (strContains logText ("[db] opened " ++ base2))
    "ckpt-configlog: opened line"
  check h (strContains logText ("(config=" ++ base2 ++ ".conf)"))
    "ckpt-configlog: config named in opened line"
  check h (strContains logText "format_version=2")
    "ckpt-configlog: format version line"
  check h (strContains logText "[checkpoint] done")
    "ckpt-configlog: checkpoint done line"
  check h (strContains logText "wal_truncated_to=")
    "ckpt-configlog: truncation line"
  check h (strContains logText "[db] shutdown complete")
    "ckpt-configlog: shutdown line"
  cleanup base2

private def cliConfigOption (h : Harness) : IO Unit := do
  let appDir := (← IO.appPath).parent.getD "."
  let candidates : List String :=
    [appDir.toString ++ "/jomodb-cli",
     ".lake/build/bin/jomodb-cli",
     "./jomodb-cli"]
  let mut cli := "./jomodb-cli"
  let mut found := false
  for c in candidates do
    if !found && (← pathExists c) then
      cli := c
      found := true
  let base ← scratchPath "cli"
  cleanup base
  let conf := base ++ ".test.conf"
  writeTextFile h conf "wal.segment_size_bytes = 16384\n"
  let input := base ++ ".in"
  let output := base ++ ".out"
  writeTextFile h input "quit\n"
  let command := cli ++ " --config " ++ conf ++ " " ++ base ++
    " < " ++ input ++ " > " ++ output ++ " 2>&1"
  let out ← IO.Process.output { cmd := "/bin/sh", args := #["-c", command] }
  checkEq h out.exitCode 0 "ckpt-cli: exit code 0"
  check h (strContains (← readTextFile output) "(created)")
    "ckpt-cli: database created"
  checkEq h (← readMetaSelection base).metaPage.logSegmentSize 16384
    "ckpt-cli: segment size honoured"
  removeQuiet input
  removeQuiet output
  cleanup base

def run (h : Harness) : IO Unit := do
  directCheckpointEntry h
  fuzzyCheckpointUnderLoad h
  loserSpanningTwoCheckpoints h
  truncationUnlinksSegments h
  inflightTxPinsTruncation h
  fpiReferencePoint h
  epochFpiSeed h
  epochFpiSeedLateFpi h
  configWiring h
  cliConfigOption h

end Test.CheckpointTest
