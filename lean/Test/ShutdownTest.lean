/-
  JomoDB — Test/ShutdownTest.lean

  Port of tests/shutdown_test.cpp (Phase 10, batch 4):
  orderly shutdown — it aborts the active transaction,
  leaves the files recoverable, is idempotent, releases
  file descriptors, invalidates transaction handles, takes
  the final checkpoint whose records land in the WAL in the
  documented shape, keeps pre-shutdown crash copies valid,
  and reports (rather than hides) a poisoned WAL.

  Conventions, mirroring the C++ suite:
  - Helpers run one short transaction per call on the public
    `Db` handle; the model is the sorted committed content.
  - `expectErr` is the payload-Repr-free variant used by the
    earlier suites (DbTest/SpillTest): the ok payloads here
    include `ByteArray`, which has no `Repr`.
  - The descriptor count reads `/proc/self/fd` through
    `IO.FS.readDir`; Lean's readDir closes its own directory
    handle before returning, so the three counts are
    self-consistent and the deltas the C++ asserts hold
    exactly.
  - The WAL poison is the port's `File.capFileSize` shim
    (RLIMIT_FSIZE), the same mechanism LogTest uses.

  Adaptation: the C++ suite's open helpers return a handle
  value and let later checks fail on it; here they return
  `Option Db` and scenarios return early after recording the
  failure. Assertions are unchanged.
-/

import JomoDB
import Test.Harness

namespace Test.ShutdownTest

open JomoDB

/-- This suite's scratch directory. -/
private def scratchPath (name : String) : IO String :=
  Test.scratchPath "shutdown" name

private def cleanup (base : String) : IO Unit :=
  Test.removeDbFiles base

/-- Asserts an error result of the expected kind (the
payload-Repr-free `expect_err`). -/
private def expectErr {α : Type} (h : Test.Harness)
    (result : Result α) (kind : Error) (what : String) : IO Unit :=
  match result with
  | .ok _ => Test.check h false s!"{what}: expected {repr kind}, got ok"
  | .error e => Test.check h (e.error == kind)
      s!"{what}: expected {repr kind}, got {repr e.error}"

private def openFresh (h : Test.Harness) (base : String) :
    IO (Option Db) := do
  cleanup base
  match ← Db.open base with
  | .error e =>
    Test.check h false s!"open failed: {repr e.error}"
    return none
  | .ok db => return some db

private def reopen (h : Test.Harness) (base : String) :
    IO (Option Db) := do
  match ← Db.open base with
  | .error e =>
    Test.check h false s!"reopen failed: {repr e.error}"
    return none
  | .ok db => return some db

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

private def segmentPath (base : String) (i : UInt64) : String :=
  base ++ ".wal." ++ (toString (10000000000 + i)).drop 1

/-- Removes every WAL segment and recreates segment 1 empty:
the database file alone must still hold the model via the
shutdown checkpoint's page images (the C++ `empty_wal`). -/
private def emptyWal (base : String) : IO Unit := do
  let mut i : UInt64 := 1
  while ← Test.pathExists (segmentPath base i) do
    Test.removeQuiet (segmentPath base i)
    i := i + 1
  writeWholeFile (segmentPath base 1) ByteArray.empty

/-- Open descriptor count of this process. -/
private def countOpenFds : IO Nat := do
  let entries ← System.FilePath.readDir (System.FilePath.mk "/proc/self/fd")
  return entries.size

/-- The winning meta copy on disk. -/
private def readMeta (base : String) : IO MetaPage := do
  let readCopy (id : PageId) : IO PageImage := do
    match ← File.open base oRdOnly with
    | .error _ => return ⟨Array.replicate kPageSize 0⟩
    | .ok f =>
      let r ← f.readAt (id * kPageSize.toUInt64) kPageSize
      f.close
      match r with
      | .ok img => return img
      | .error _ => return ⟨Array.replicate kPageSize 0⟩
  let selection := selectMetaPage
    (← readCopy kMetaCopyAPageId) (← readCopy kMetaCopyBPageId)
  return selection.metaPage

private def copyDbFiles (src dst : String) : IO Unit := do
  writeWholeFile dst (← readWholeFile src)
  let mut i : UInt64 := 1
  while ← Test.pathExists (segmentPath src i) do
    writeWholeFile (segmentPath dst i)
      (← readWholeFile (segmentPath src i))
    i := i + 1
  if ← Test.pathExists (src ++ ".rebuild") then
    writeWholeFile (dst ++ ".rebuild") (← readWholeFile (src ++ ".rebuild"))

/-! ## Scenarios -/

private def shutdownAbortsActiveTx (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "aborts-active"
  if let some db ← openFresh h base then
    commitKv h db "stable" "1"
    match ← db.begin with
    | .error e => Test.check h false s!"begin failed: {repr e.error}"
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.put (Test.bytesOf "pending") (Test.bytesOf "x") with
      | .error e => Test.check h false s!"put failed: {repr e.error}"
      | .ok () => pure ()
      -- Shutdown with the transaction still active: it is
      -- aborted as part of the shutdown.
      match ← db.shutdown with
      | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
      | .ok () => pure ()
      expectErr h (← tx.put (Test.bytesOf "more") (Test.bytesOf "y"))
        .dbClosed "put after shutdown"
      expectErr h (← tx.get (Test.bytesOf "stable")) .dbClosed
        "get after shutdown"
      expectErr h (← tx.commit) .dbClosed "commit after shutdown"
      expectErr h (← tx.rollback) .dbClosed "rollback after shutdown"
      tx.destroy
    -- And the database itself refuses new work.
    match ← db.begin with
    | .ok parts =>
      Test.check h false "begin after shutdown succeeded"
      (Tx.ofParts db.txDb parts).destroy
    | .error e =>
      Test.check h (e.error == .dbClosed) "begin after shutdown error kind"
    db.destroy
  -- The aborted transaction left nothing behind.
  if let some db ← reopen h base then
    let model ← scanAll h db
    checkModel h model #[(Test.bytesOf "stable", Test.bytesOf "1")]
      "after abort"
    let _ ← db.shutdown
    db.destroy
  cleanup base

private def shutdownFlushesDbFile (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "flushes"
  let mut expected : Array (ByteArray × ByteArray) := #[]
  if let some db ← openFresh h base then
    for i in [0:25] do
      commitKv h db s!"k{i}" s!"v{i}"
    expected ← scanAll h db
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  -- With the WAL emptied, the reopen recovers the model
  -- from the database file alone.
  emptyWal base
  if let some db ← reopen h base then
    let model ← scanAll h db
    checkModel h model expected "after empty-WAL reopen"
    let _ ← db.shutdown
    db.destroy
  cleanup base

private def shutdownIdempotentAndReleasing (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "idempotent"
  if let some db ← openFresh h base then
    commitKv h db "a" "1"
    for _ in [0:3] do
      match ← db.shutdown with
      | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
      | .ok () => pure ()
    match ← db.begin with
    | .ok parts =>
      Test.check h false "begin after shutdown succeeded"
      (Tx.ofParts db.txDb parts).destroy
    | .error e =>
      Test.check h (e.error == .dbClosed) "begin after shutdown error kind"
    -- A second handle on the same path opens and works
    -- while the shut-down handle is still alive.
    if let some db2 ← reopen h base then
      let model ← scanAll h db2
      checkModel h model #[(Test.bytesOf "a", Test.bytesOf "1")] "second handle"
      let _ ← db2.shutdown
      db2.destroy
    db.destroy
  cleanup base

private def shutdownReleasesFileDescriptors (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "fds"
  cleanup base
  let before ← countOpenFds
  if let some db ← reopen h base then
    commitKv h db "a" "1"
    let whileOpen ← countOpenFds
    Test.check h (whileOpen > before)
      s!"no descriptors held while open ({before} -> {whileOpen})"
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    let after ← countOpenFds
    Test.checkEq h after before "descriptors leaked by shutdown"
    Test.check h (after < whileOpen) "shutdown released nothing"
    db.destroy
  cleanup base

private def txHandlesAfterShutdown (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "tx-handles"
  if let some db ← openFresh h base then
    commitKv h db "k" "v"
    -- A finished (committed) handle...
    match ← db.begin with
    | .error e => Test.check h false s!"begin failed: {repr e.error}"
    | .ok parts =>
      let done := Tx.ofParts db.txDb parts
      match ← done.put (Test.bytesOf "done") (Test.bytesOf "1") with
      | .error e => Test.check h false s!"put failed: {repr e.error}"
      | .ok () => pure ()
      match ← done.commit with
      | .error e => Test.check h false s!"commit failed: {repr e.error}"
      | .ok () => pure ()
      -- ...and an active reader handle both outlive the
      -- database's shutdown.
      match ← db.begin with
      | .error e => Test.check h false s!"begin failed: {repr e.error}"
      | .ok parts2 =>
        let reader := Tx.ofParts db.txDb parts2
        match ← reader.get (Test.bytesOf "k") with
        | .error e => Test.check h false s!"get failed: {repr e.error}"
        | .ok _ => pure ()
        match ← db.shutdown with
        | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
        | .ok () => pure ()
        expectErr h (← done.put (Test.bytesOf "x") (Test.bytesOf "y"))
          .dbClosed "done.put after shutdown"
        expectErr h (← done.commit) .dbClosed "done.commit after shutdown"
        expectErr h (← reader.get (Test.bytesOf "k")) .dbClosed
          "reader.get after shutdown"
        expectErr h (← reader.delete_ (Test.bytesOf "k")) .dbClosed
          "reader.delete after shutdown"
        expectErr h (← reader.scanRange ByteArray.empty ByteArray.empty)
          .dbClosed "reader.scan after shutdown"
        expectErr h (← reader.rollback) .dbClosed
          "reader.rollback after shutdown"
        reader.destroy
      done.destroy
    db.destroy
  cleanup base

/-- Decodes the whole WAL image record by record (the C++
`walk_wal_image`): every record must decode and the walk
must end exactly at the image size. -/
private def walkWalImage (h : Test.Harness) (wal : ByteArray) :
    IO (Array (UInt64 × DecodedRecord)) := do
  let records ← IO.mkRef (#[] : Array (UInt64 × DecodedRecord))
  let mut offset : Nat := 0
  let mut failed := false
  while offset < wal.size && !failed do
    match decodeLogRecord (wal.extract offset wal.size) with
    | .error e =>
      Test.check h false s!"record at {offset} does not decode: {repr e.error}"
      failed := true
    | .ok decoded =>
      records.modify (·.push (offset.toUInt64, decoded))
      offset := offset + decoded.totalLength.toNat
  if !failed then
    Test.checkEq h offset wal.size "walk does not end at the image size"
  return ← records.get

private def checkpointRecordInWal (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "ckpt-record"
  if let some db ← openFresh h base then
    commitKv h db "a" "1"
    commitKv h db "b" "2"
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  let wal ← readWholeFile (segmentPath base 1)
  Test.check h (wal.size > 0) "WAL is empty after shutdown"
  let records ← walkWalImage h wal
  let endCheckpoints := records.filter
    (fun r => r.2.record.type == .endCheckpoint)
  Test.checkEq h endCheckpoints.size 2 "EndCheckpoint count"
  if records.size > 0 then
    let (lastOffset, last) := records[records.size - 1]!
    Test.check h (last.record.type == .endCheckpoint)
      "last record is not EndCheckpoint"
    Test.checkEq h last.record.txId 0 "last record tx id"
    Test.checkEq h last.record.prevLsn 0 "last record prev_lsn"
    Test.checkEq h (lastOffset + last.totalLength.toUInt64) wal.size.toUInt64
      "last record does not end the WAL"
    -- Walk back over the FSM snapshot chunks of the final
    -- checkpoint to its BeginCheckpoint.
    if records.size >= 2 then
      let mut beginIndex := records.size - 2
      let mut chunks : Nat := 0
      while records[beginIndex]!.2.record.type == .fsmSnapshot do
        chunks := chunks + 1
        if beginIndex == 0 then break
        beginIndex := beginIndex - 1
      Test.check h (chunks >= 1) "no FSM snapshot chunk before the end"
      let (beginOffset, begin) := records[beginIndex]!
      Test.check h (begin.record.type == .beginCheckpoint)
        "record before the chunks is not BeginCheckpoint"
      Test.checkEq h last.record.beginCheckpointLsn beginOffset
        "End names a different Begin"
      Test.checkEq h last.record.redoStartLsn lastOffset
        "redo start is not the End record itself"
      Test.checkEq h last.record.att.size 0 "End ATT not empty"
      Test.checkEq h last.record.dpt.size 0 "End DPT not empty"
      -- The meta page points at the same records.
      let metaPage ← readMeta base
      Test.checkEq h metaPage.lastCheckpointLsn lastOffset
        "meta checkpoint LSN mismatch"
      if beginIndex + 1 < records.size then
        Test.checkEq h metaPage.fsmSnapshotLsn records[beginIndex + 1]!.1
          "meta FSM snapshot LSN mismatch"
      Test.check h metaPage.cleanShutdown "meta lacks the clean shutdown flag"
      Test.checkEq h metaPage.logEndAtShutdown wal.size.toUInt64
        "meta log end mismatch"
      -- And the analysis over this state takes the fast path.
      match ← LogReader.open base kLogSegmentSize with
      | .error e => Test.check h false s!"reader failed: {repr e.error}"
      | .ok reader =>
        match ← analyzeLog reader metaPage with
        | .error e => Test.check h false s!"analyze failed: {repr e.error}"
        | .ok analysis =>
          Test.checkEq h analysis.validLogEnd wal.size.toUInt64
            "analysis valid end mismatch"
          Test.checkEq h analysis.att.size 0 "analysis ATT not empty"
          Test.checkEq h analysis.lastCheckpointEndLsn lastOffset
            "analysis checkpoint end mismatch"
          Test.check h analysis.fastPath "analysis did not take the fast path"
  cleanup base

private def checkpointThenMoreWorkSurvivesCrashState
    (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "ckpt-then-work"
  let copy := ← scratchPath "ckpt-then-work-copy"
  cleanup copy
  if let some db ← openFresh h base then
    commitKv h db "a" "1"
    -- Force the open-time checkpoint into the middle of the
    -- log by doing more work, then freeze a crash copy.
    commitKv h db "b" "2"
    commitKv h db "c" "3"
    copyDbFiles base copy
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  -- The copy's WAL holds an EndCheckpoint strictly inside
  -- the log (not at its end).
  let wal ← readWholeFile (segmentPath copy 1)
  let records ← walkWalImage h wal
  let mut midCheckpoint := false
  for (offset, decoded) in records do
    if decoded.record.type == .endCheckpoint &&
        offset + decoded.totalLength.toUInt64 < wal.size.toUInt64 then
      midCheckpoint := true
  Test.check h midCheckpoint "no mid-log EndCheckpoint in the crash copy"
  if let some db ← reopen h copy then
    let model ← scanAll h db
    checkModel h model
      #[(Test.bytesOf "a", Test.bytesOf "1"),
        (Test.bytesOf "b", Test.bytesOf "2"),
        (Test.bytesOf "c", Test.bytesOf "3")] "crash copy model"
    let _ ← db.shutdown
    db.destroy
  cleanup base
  cleanup copy

private def poisonedDbShutdownReportsError (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "poisoned"
  if let some db ← openFresh h base then
    commitKv h db "stable" "1"
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  if let some db ← reopen h base then
    let walSize ← Test.fileSizeOrZero (segmentPath base 1)
    Test.check h (walSize > 0) "WAL segment is empty"
    match ← db.begin with
    | .error e => Test.check h false s!"begin failed: {repr e.error}"
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.put (Test.bytesOf "phantom") (Test.bytesOf "x") with
      | .error e => Test.check h false s!"put failed: {repr e.error}"
      | .ok () => pure ()
      -- Cap the file size at the current WAL size: the
      -- commit's flush cannot grow the log and must fail,
      -- and the shutdown's checkpoint must fail the same way
      -- instead of pretending success.
      let _ ← capFileSize walSize
      expectErr h (← tx.commit) .io "commit over a capped WAL"
      let _ ← restoreFileSize
      expectErr h (← db.shutdown) .io "shutdown over a poisoned WAL"
      expectErr h (← db.shutdown) .io "second shutdown over a poisoned WAL"
      tx.destroy
    db.destroy
  cleanup base

/-- The suite entry point. -/
def run (h : Test.Harness) : IO Unit := do
  shutdownAbortsActiveTx h
  shutdownFlushesDbFile h
  shutdownIdempotentAndReleasing h
  shutdownReleasesFileDescriptors h
  txHandlesAfterShutdown h
  checkpointRecordInWal h
  checkpointThenMoreWorkSurvivesCrashState h
  poisonedDbShutdownReportsError h

end Test.ShutdownTest
