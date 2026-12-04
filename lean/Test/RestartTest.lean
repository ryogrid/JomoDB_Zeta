/-
  JomoDB — Test/RestartTest.lean

  Port of tests/restart_test.cpp (Phase 10, batch 4):
  restart behaviour — the graceful fast path, the [recovery]
  summary line, seeded torn tails, crash restarts, idempotent
  recovery, torn meta copies (one, both, and both with every
  checkpoint record damaged), and torn pages with and without
  a PageImage (FPI) to repair them.

  Conventions, mirroring the C++ suite:
  - `commitKv` / `committedGet` run one short transaction per
    call on the public `Db` handle; `scanAll` returns the
    sorted committed model.
  - Crash copies are frozen by copying the database files
    while the writing session is still open; the original is
    destroyed only after the copy exists (`Db.destroy` closes
    files without writing to the copy), and poisoned/torn
    files are edited as raw bytes, exactly like the C++.
  - `log_value` reads the LAST "[recovery]" line of the text
    log and parses `key=` out of it (the C++ helper of the
    same name, `strtol` semantics: optional sign, then digits).

  Adaptation: the C++ suite addresses WAL segments by
  enumerating the directory; the port's established
  convention (CheckpointTest) enumerates them the same way.
  Scenario functions return early when an open they depend on
  failed, after recording the failure — the C++ suite's
  helpers instead return a default handle and let the
  following checks fail; the assertions themselves are
  unchanged.
-/

import JomoDB
import Test.Harness

namespace Test.RestartTest

open JomoDB

/-- This suite's scratch directory. -/
private def scratchPath (name : String) : IO String :=
  Test.scratchPath "restart" name

private def cleanup (base : String) : IO Unit := do
  Test.removeDbFiles base
  Test.removeQuiet (base ++ ".conf")
  Test.removeQuiet (base ++ ".log")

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

private def committedGet (h : Test.Harness) (db : Db) (key : String) :
    IO (Option String) := do
  match ← db.begin with
  | .error e =>
    Test.check h false s!"begin failed: {repr e.error}"
    return none
  | .ok parts =>
    let tx := Tx.ofParts db.txDb parts
    let result ← tx.get (Test.bytesOf key)
    let out ← match result with
      | .ok value =>
        let _ ← tx.commit
        pure (some (Test.stringOf value))
      | .error e =>
        if e.error == .notFound then
          let _ ← tx.rollback
          pure none
        else do
          Test.check h false s!"get({key}) failed: {repr e.error}"
          pure none
    tx.destroy
    return out

private def expectGet (h : Test.Harness) (db : Db) (key value : String) :
    IO Unit := do
  match ← committedGet h db key with
  | some v => Test.checkEq h v value s!"get({key})"
  | none => Test.check h false s!"get({key}): expected a value, got NotFound"

private def expectMissing (h : Test.Harness) (db : Db) (key : String) :
    IO Unit := do
  Test.check h (← committedGet h db key).isNone
    s!"get({key}): expected NotFound"

/-- The committed model, sorted (the C++ `scan_all`). -/
private def scanAll (h : Test.Harness) (db : Db) :
    IO (Array (ByteArray × ByteArray)) := do
  match ← db.begin with
  | .error e =>
    Test.check h false s!"begin failed: {repr e.error}"
    return #[]
  | .ok parts =>
    let tx := Tx.ofParts db.txDb parts
    let out ← match ← tx.scanRange ByteArray.empty ByteArray.empty with
      | .ok entries =>
        let _ ← tx.commit
        pure (entries.map fun e => (e.key, e.value))
      | .error e =>
        Test.check h false s!"scan failed: {repr e.error}"
        pure #[]
    tx.destroy
    return out

/-- Model equality: same size, same keys and values in
order (the C++ suite compares the two maps directly). -/
private def checkModel (h : Test.Harness)
    (actual expected : Array (ByteArray × ByteArray))
    (what : String) : IO Unit := do
  Test.checkEq h actual.size expected.size s!"{what}: size"
  if actual.size == expected.size then
    for i in [0 : actual.size] do
      Test.checkBytes h actual[i]!.1 expected[i]!.1 s!"{what}: key {i}"
      Test.checkBytes h actual[i]!.2 expected[i]!.2 s!"{what}: value {i}"

private def readWholeFile (path : String) : IO ByteArray := do
  match ← File.open path oRdOnly with
  | .error e => throw (IO.userError s!"read {path}: {repr e.error}")
  | .ok file =>
    let size ← match ← file.size with
      | .ok n => pure n
      | .error e => throw (IO.userError s!"size {path}: {repr e.error}")
    let result ← file.readAt 0 size.toNat
    file.close
    match result with
    | .error e => throw (IO.userError s!"read {path}: {repr e.error}")
    | .ok bytes => return bytes

private def writeWholeFile (path : String) (bytes : ByteArray) :
    IO Unit := do
  match ← File.open path
      (oRdWr ||| oCreat ||| oTrunc) with
  | .error e => throw (IO.userError s!"write {path}: {repr e.error}")
  | .ok file =>
    match ← file.writeAt 0 bytes with
    | .error e =>
      file.close
      throw (IO.userError s!"write {path}: {repr e.error}")
    | .ok () => file.close

private def writeTextFile (path text : String) : IO Unit :=
  writeWholeFile path (Test.bytesOf text)

private def readTextFile (path : String) : IO String := do
  if ← Test.pathExists path then
    return Test.stringOf (← readWholeFile path)
  return ""

private def segmentPath (base : String) (i : UInt64) : String :=
  base ++ ".wal." ++ (toString (10000000000 + i)).drop 1

/-- Segment indices present on disk, ascending (directory
enumeration, as in CheckpointTest). -/
private def segmentIndices (base : String) : IO (Array UInt64) := do
  let path := System.FilePath.mk base
  let fileName := path.fileName.getD ""
  let dir : String := match path.parent with
    | some p => p.toString
    | none => "."
  let mut out : Array UInt64 := #[]
  if ← Test.pathExists dir then
    for entry in ← System.FilePath.readDir (System.FilePath.mk dir) do
      let name := entry.fileName
      let pfx := fileName ++ ".wal."
      if name.startsWith pfx then
        let digits := (name.drop pfx.length).toNat?
        if let some n := digits then
          if n > 0 then out := out.push n.toUInt64
  return out.qsort (· < ·)

private def copyDbFiles (src dst : String) : IO Unit := do
  writeWholeFile dst (← readWholeFile src)
  for i in ← segmentIndices src do
    writeWholeFile (segmentPath dst i)
      (← readWholeFile (segmentPath src i))
  if ← Test.pathExists (src ++ ".rebuild") then
    writeWholeFile (dst ++ ".rebuild") (← readWholeFile (src ++ ".rebuild"))

/-- Flips every bit of the byte at `offset` in `path` (the
C++ `flip_byte`). -/
private def flipByte (path : String) (offset : Nat) : IO Unit := do
  let mut bytes ← readWholeFile path
  if offset < bytes.size then
    bytes := bytes.set! offset (bytes[offset]! ^^^ 0xFF)
    writeWholeFile path bytes

/-- The winning meta copy on disk (the C++ `read_meta`). -/
private def readMetaSelection (base : String) : IO MetaSelection := do
  let readCopy (id : PageId) : IO PageImage := do
    match ← File.open base oRdOnly with
    | .error _ => return ⟨Array.replicate kPageSize 0⟩
    | .ok f =>
      let r ← f.readAt (id * kPageSize.toUInt64) kPageSize
      f.close
      match r with
      | .ok img => return img
      | .error _ => return ⟨Array.replicate kPageSize 0⟩
  return selectMetaPage (← readCopy kMetaCopyAPageId)
    (← readCopy kMetaCopyBPageId)

/-- Creates a fresh database, commits the entries, shuts
down (the C++ `make_db`). -/
private def makeDb (h : Test.Harness) (base : String)
    (entries : Array (String × String)) : IO Unit := do
  cleanup base
  match ← Db.open base with
  | .error e => Test.check h false s!"open failed: {repr e.error}"
  | .ok db =>
    for (k, v) in entries do
      commitKv h db k v
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy

private def openDb (h : Test.Harness) (base : String) : IO (Option Db) := do
  match ← Db.open base with
  | .error e =>
    Test.check h false s!"open({base}) failed: {repr e.error}"
    return none
  | .ok db => return some db

/-- `strtol` prefix parse: optional sign, then digits; 0
when no digits (the C++ `log_value`'s tail). -/
private def parseLongPrefix (s : String) : Int := Id.run do
  let chars := s.toList
  let (sign, rest) := match chars with
    | '-' :: t => (-1, t)
    | '+' :: t => (1, t)
    | t => (1, t)
  let digits := rest.takeWhile (fun c => c.isDigit)
  if digits.isEmpty then 0
  else sign * (digits.foldl
    (fun acc c => acc * 10 + ((c.toNat - '0'.toNat : Nat) : Int)) 0)

/-- Parses `key=` out of the LAST "[recovery]" line (the
C++ `log_value`). -/
private def logValue (text key : String) : Int := Id.run do
  let mut found : Option String := none
  for line in text.splitOn "\n" do
    if Test.strContains line "[recovery]" then
      found := some line
  match found with
  | none => 0
  | some line =>
    match (line.splitOn (key ++ "="))[1]? with
    | none => 0
    | some tail => parseLongPrefix tail

/-! ## Scenarios -/

private def gracefulRestartUsesFastPath (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "graceful"
  makeDb h base #[("a", "1"), ("b", "2"), ("c", "3")]
  -- The meta page must carry the clean-shutdown certificate,
  -- and the analysis over it must take the fast path: nothing
  -- to redo, nothing to undo, log end exactly at the end.
  let selection ← readMetaSelection base
  let metaPage := selection.metaPage
  Test.check h metaPage.cleanShutdown "meta lacks the clean shutdown flag"
  match ← LogReader.open base kLogSegmentSize with
  | .error e => Test.check h false s!"reader open failed: {repr e.error}"
  | .ok reader =>
    match ← analyzeLog reader metaPage with
    | .error e => Test.check h false s!"analyze failed: {repr e.error}"
    | .ok analysis =>
      Test.check h analysis.fastPath "analysis did not take the fast path"
      Test.checkEq h analysis.att.size 0 "ATT not empty on the fast path"
      Test.checkEq h analysis.validLogEnd reader.streamSize
        "valid log end != stream size"
  if let some db ← openDb h base then
    expectGet h db "a" "1"
    expectGet h db "b" "2"
    expectGet h db "c" "3"
    let _ ← db.shutdown
    db.destroy
  cleanup base

private def recoverySummaryLine (h : Test.Harness) : IO Unit := do
  let confFor (logPath : String) : String :=
    "log.file = " ++ logPath ++ "\n" ++
    "checkpoint.interval_seconds = 0\n" ++
    "checkpoint.wal_threshold_bytes = 0\n" ++
    "vacuum.interval_seconds = 0\n" ++
    "vacuum.dead_percent_threshold = 0\n" ++
    "vacuum.delete_threshold = 0\n"
  let key02 (i : Nat) : String :=
    "key" ++ (if i < 10 then "0" else "") ++ toString i
  -- Clean shutdown: the fast path.
  let base := ← scratchPath "summary"
  cleanup base
  let logPath := base ++ ".log"
  writeTextFile (base ++ ".conf") (confFor logPath)
  if let some db ← openDb h base then
    for i in [0:40] do
      commitKv h db (key02 i) "value"
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  if let some db ← openDb h base then
    expectGet h db "key07" "value"
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  let text ← readTextFile logPath
  -- Exactly one [recovery] line: the create emitted none,
  -- the reopening open emitted its summary.
  let mut occurrences : Nat := 0
  for line in text.splitOn "\n" do
    if Test.strContains line "[recovery]" then
      occurrences := occurrences + 1
  Test.checkEq h occurrences 1 "recovery line count after a clean restart"
  Test.check h (logValue text "restart_lsn" > 0) "restart_lsn not positive"
  Test.checkEq h (logValue text "analysis_bytes") 0
    "the fast path scanned bytes"
  Test.checkEq h (logValue text "redo_count") 0 "fast path redid records"
  Test.checkEq h (logValue text "undo_count") 0 "fast path undid transactions"
  cleanup base
  -- Crash: seeded recovery with a loser to undo. The
  -- configuration (and its log) belongs to the COPY: the
  -- frozen file family is opened under it.
  let base2 := ← scratchPath "summary-crash"
  let copy := ← scratchPath "summary-crash-copy"
  cleanup base2
  cleanup copy
  let copyLog := copy ++ ".log"
  writeTextFile (copy ++ ".conf") (confFor copyLog)
  if let some db ← openDb h base2 then
    commitKv h db "stay" "1"
    match ← db.begin with
    | .error e => Test.check h false s!"begin loser failed: {repr e.error}"
    | .ok parts =>
      let loser := Tx.ofParts db.txDb parts
      match ← loser.put (Test.bytesOf "ghost") (Test.bytesOf "boo") with
      | .error e => Test.check h false s!"loser put failed: {repr e.error}"
      | .ok () => pure ()
      -- A later commit flushes the loser's records into the
      -- frozen log.
      commitKv h db "stay" "2"
      copyDbFiles base2 copy
      loser.destroy
    db.destroy
  if let some db ← openDb h copy then
    expectGet h db "stay" "2"
    expectMissing h db "ghost"
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  let text ← readTextFile copyLog
  Test.check h (logValue text "restart_lsn" > 0)
    "crash restart_lsn not positive"
  Test.check h (logValue text "analysis_bytes" > 0)
    "crash restart analysed no bytes"
  Test.check h (logValue text "redo_count" > 0)
    "crash restart redid nothing"
  Test.checkEq h (logValue text "undo_count") 1
    "crash restart did not undo exactly the loser"
  cleanup base2
  cleanup copy

private def seededTornTail (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "torntail"
  let copy := ← scratchPath "torntail-copy"
  cleanup base
  cleanup copy
  if let some db ← openDb h base then
    commitKv h db "a" "1"
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  let mut validEnd : UInt64 := 0
  if let some db ← openDb h base then
    commitKv h db "tail" "kept"
    copyDbFiles base copy
    match ← LogReader.open copy kLogSegmentSize with
    | .error e => Test.check h false s!"reader open failed: {repr e.error}"
    | .ok reader => validEnd := reader.streamSize
    db.destroy
  Test.checkEq h (← segmentIndices copy).size 1 "segment file count"
  -- Append garbage past the last valid record.
  let segment := copy ++ ".wal.0000000001"
  let bytes ← readWholeFile segment
  Test.checkEq h bytes.size validEnd.toNat "segment size != stream size"
  let garbage : ByteArray :=
    ⟨(List.range 37).map (fun i => (0xA5 + i).toUInt8) |>.toArray⟩
  writeWholeFile segment (bytes ++ garbage)
  match ← LogReader.open copy kLogSegmentSize with
  | .error e => Test.check h false s!"reader open failed: {repr e.error}"
  | .ok reader =>
    let metaPage := (← readMetaSelection copy).metaPage
    Test.check h (!metaPage.cleanShutdown ||
        reader.streamSize != metaPage.logEndAtShutdown)
      "meta claims a clean shutdown over the torn tail"
    match ← analyzeLog reader metaPage with
    | .error e => Test.check h false s!"analyze failed: {repr e.error}"
    | .ok analysis =>
      Test.check h (!analysis.fastPath) "analysis took the fast path"
      Test.checkEq h analysis.validLogEnd validEnd "valid log end"
  if let some db ← openDb h copy then
    expectGet h db "a" "1"
    expectGet h db "tail" "kept"
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  cleanup base
  cleanup copy

private def crashRestart (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "crash"
  let copy := ← scratchPath "crash-copy"
  cleanup base
  cleanup copy
  if let some db ← openDb h base then
    commitKv h db "stay" "1"
    commitKv h db "gone" "x"
    match ← db.begin with
    | .error e => Test.check h false s!"begin del failed: {repr e.error}"
    | .ok parts =>
      let del := Tx.ofParts db.txDb parts
      match ← del.delete_ (Test.bytesOf "gone") with
      | .error e =>
        Test.check h false s!"delete failed: {repr e.error}"
      | .ok () => pure ()
      match ← del.commit with
      | .error e => Test.check h false s!"commit failed: {repr e.error}"
      | .ok () => pure ()
      del.destroy
    match ← db.begin with
    | .error e => Test.check h false s!"begin loser failed: {repr e.error}"
    | .ok parts =>
      let loser := Tx.ofParts db.txDb parts
      match ← loser.put (Test.bytesOf "ghost") (Test.bytesOf "boo") with
      | .error e => Test.check h false s!"loser put failed: {repr e.error}"
      | .ok () => pure ()
      -- A later commit flushes the loser's records into the
      -- frozen log.
      commitKv h db "stay" "2"
      copyDbFiles base copy
      loser.destroy
    db.destroy
  if let some db ← openDb h copy then
    expectGet h db "stay" "2"
    expectMissing h db "gone"
    expectMissing h db "ghost"
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  cleanup base
  cleanup copy

private def crashDuringRecoveryIsIdempotent (h : Test.Harness) :
    IO Unit := do
  let base := ← scratchPath "idem"
  let copy1 := ← scratchPath "idem-1"
  let copy2 := ← scratchPath "idem-2"
  let copy2Again := ← scratchPath "idem-2-again"
  cleanup base
  cleanup copy1
  cleanup copy2
  cleanup copy2Again
  let want : Array (ByteArray × ByteArray) :=
    #[(Test.bytesOf "a", Test.bytesOf "1"),
      (Test.bytesOf "b", Test.bytesOf "3")]
  if let some db ← openDb h base then
    commitKv h db "a" "1"
    commitKv h db "b" "2"
    match ← db.begin with
    | .error e => Test.check h false s!"begin loser failed: {repr e.error}"
    | .ok parts =>
      let loser := Tx.ofParts db.txDb parts
      match ← loser.put (Test.bytesOf "a") (Test.bytesOf "evil") with
      | .error e => Test.check h false s!"loser put failed: {repr e.error}"
      | .ok () => pure ()
      match ← loser.put (Test.bytesOf "c") (Test.bytesOf "evil") with
      | .error e => Test.check h false s!"loser put failed: {repr e.error}"
      | .ok () => pure ()
      commitKv h db "b" "3"  -- the flush carries the loser
      copyDbFiles base copy1
      copyDbFiles base copy2
      loser.destroy
    db.destroy
  if let some db ← openDb h copy1 then
    checkModel h (← scanAll h db) want "first recovery"
    -- No shutdown: the handle's destruction closes the files
    -- with the recovered state in them; the files as they
    -- now stand are "recovery crashed after finishing"
    -- input.
    db.destroy
  copyDbFiles copy1 copy2Again
  if let some db ← openDb h copy2 then
    checkModel h (← scanAll h db) want "second copy"
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  if let some db ← openDb h copy2Again then
    checkModel h (← scanAll h db) want "recovery of recovery output"
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  cleanup base
  cleanup copy1
  cleanup copy2
  cleanup copy2Again

private def tornMetaOneCopy (h : Test.Harness) : IO Unit := do
  for victim in [kMetaCopyAPageId, kMetaCopyBPageId] do
    let base := ← scratchPath "metaone"
    cleanup base
    if let some db ← openDb h base then
      commitKv h db "k" "v"
      match ← db.shutdown with
      | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
      | .ok () => pure ()
      db.destroy
    flipByte base (victim.toNat * kPageSize + 100)
    if let some db ← openDb h base then
      expectGet h db "k" "v"
      match ← db.shutdown with
      | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
      | .ok () => pure ()
      db.destroy
    cleanup base

private def tornMetaBothCopies (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "metaboth"
  cleanup base
  if let some db ← openDb h base then
    commitKv h db "k" "v"
    commitKv h db "k2" "v2"
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  flipByte base 100
  flipByte base (kPageSize + 100)
  Test.check h (!(← readMetaSelection base).anyValid)
    "a torn meta copy still validates"
  if let some db ← openDb h base then
    expectGet h db "k" "v"
    expectGet h db "k2" "v2"
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  let after ← readMetaSelection base
  Test.check h (after.aValid && after.bValid)
    "ladder did not rewrite both meta copies"
  cleanup base

private def tornMetaBothNoCheckpoint (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "torn-meta-nockpt"
  makeDb h base #[("a", "1"), ("b", "2")]
  flipByte base 100
  flipByte base (kPageSize + 100)
  -- Damage every EndCheckpoint record too: with no valid
  -- meta and no surviving checkpoint, the ladder has nothing
  -- to stand on and the open must fail Corrupt.
  let mut endLsns : Array Lsn := #[]
  match ← LogReader.open base kLogSegmentSize with
  | .error e => Test.check h false s!"reader open failed: {repr e.error}"
  | .ok reader =>
    let scanner ← LogReader.scannerFrom reader reader.firstLsn
    let mut done := false
    while !done do
      match ← LogReader.Scanner.next scanner with
      | .error e =>
        Test.check h false s!"scan failed: {repr e.error}"
        done := true
      | .ok none => done := true
      | .ok (some item) =>
        if item.decoded.record.type == .endCheckpoint then
          endLsns := endLsns.push item.lsn
  Test.checkEq h endLsns.size 2 "expected exactly two EndCheckpoint records"
  let indices ← segmentIndices base
  Test.checkEq h indices.size 1 "expected exactly one segment"
  if indices.size == 1 then
    for lsn in endLsns do
      flipByte (segmentPath base indices[0]!) (lsn.toNat + 10)
  match ← Db.open base with
  | .ok db =>
    Test.check h false "open succeeded with no meta and no checkpoint"
    let _ ← db.shutdown
    db.destroy
  | .error e =>
    Test.check h (e.error == .corrupt) "open error kind"
  cleanup base

private def tornPageWithPageImage (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "torn-page-fpi"
  let copy := ← scratchPath "torn-page-fpi-copy"
  cleanup base
  cleanup copy
  if let some db ← openDb h base then
    commitKv h db "k" "before"
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  if let some db ← openDb h base then
    commitKv h db "k" "after"
    copyDbFiles base copy
    db.destroy
  -- Sanity: the frozen log really holds a PageImage for the
  -- root page (the FPI fired).
  let mut sawImage := false
  match ← LogReader.open copy kLogSegmentSize with
  | .error e => Test.check h false s!"reader open failed: {repr e.error}"
  | .ok reader =>
    let scanner ← LogReader.scannerFrom reader 0
    let mut done := false
    while !done do
      match ← LogReader.Scanner.next scanner with
      | .error e =>
        Test.check h false s!"scan failed: {repr e.error}"
        done := true
      | .ok none => done := true
      | .ok (some item) =>
        let record := item.decoded.record
        if record.type == .pageImage &&
            record.pageId == kFirstTreePageId then
          sawImage := true
  Test.check h sawImage "no PageImage for the root page in the frozen log"
  -- Tear the frozen root page (a byte in its cell area): the
  -- checkpoint's PageImage must repair it during recovery.
  flipByte copy (kFirstTreePageId.toNat * kPageSize + 100)
  if let some db ← openDb h copy then
    expectGet h db "k" "after"
    let _ ← db.shutdown
    db.destroy
  cleanup base
  cleanup copy

private def tornPageWithoutPageImage (h : Test.Harness) : IO Unit := do
  -- Root torn: a clean shutdown's reopen verifies the root
  -- page as it loads it, and no recovery runs to repair it
  -- (the fast path), so the open itself fails Corrupt.
  let base2 := ← scratchPath "torn-page-root"
  cleanup base2
  let bigValue := Test.stringOf (Test.filled 100 'v'.toUInt8)
  let keyOf (i : Nat) : String :=
    "key" ++ (String.ofList (List.replicate (3 - (toString i).length) '0'))
      ++ toString i
  if let some db ← openDb h base2 then
    -- 100-byte values: a leaf holds only a few dozen cells,
    -- so 200 keys force several splits (leaves at pages 2,
    -- 3, ..., an internal root above them).
    for i in [0:200] do
      commitKv h db (keyOf i) bigValue
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  let rootId := (← readMetaSelection base2).metaPage.rootPageId
  flipByte base2 (rootId.toNat * kPageSize + 100)
  match ← Db.open base2 with
  | .ok db =>
    Test.check h false "open succeeded with a torn root"
    let _ ← db.shutdown
    db.destroy
  | .error e =>
    Test.check h (e.error == .corrupt) "torn root open error kind"
  cleanup base2
  -- Non-root leaf torn: the open succeeds (the root is
  -- intact), but scanning into the torn leaf is Corrupt.
  let base3 := ← scratchPath "torn-page-leaf"
  cleanup base3
  if let some db ← openDb h base3 then
    for i in [0:200] do
      commitKv h db (keyOf i) bigValue
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  -- Page 3 is a leaf (the first split's sibling); it is not
  -- the root (the root moved to a later page at the split).
  Test.check h ((← readMetaSelection base3).metaPage.rootPageId != 3)
    "page 3 is unexpectedly the root"
  flipByte base3 (3 * kPageSize + 100)
  match ← Db.open base3 with
  | .error e =>
    Test.check h false s!"open failed with a torn leaf: {repr e.error}"
  | .ok db =>
    match ← db.begin with
    | .error e => Test.check h false s!"begin failed: {repr e.error}"
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.scanRange ByteArray.empty ByteArray.empty with
      | .ok _ =>
        Test.check h false "scan succeeded over a torn leaf"
      | .error e =>
        Test.check h (e.error == .corrupt) "torn leaf scan error"
      tx.destroy
    db.destroy
  cleanup base3

/-- The suite entry point. -/
def run (h : Test.Harness) : IO Unit := do
  gracefulRestartUsesFastPath h
  recoverySummaryLine h
  seededTornTail h
  crashRestart h
  crashDuringRecoveryIsIdempotent h
  tornMetaOneCopy h
  tornMetaBothCopies h
  tornMetaBothNoCheckpoint h
  tornPageWithPageImage h
  tornPageWithoutPageImage h

end Test.RestartTest
