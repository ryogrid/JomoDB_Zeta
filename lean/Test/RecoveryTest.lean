/-
  JomoDB — Test/RecoveryTest.lean

  Port of tests/recovery_test.cpp (Phase 10, batch 4): ARIES
  recovery over frozen database copies — torn tails ignored,
  bad CRCs stop the scan, committed transactions redone,
  losers undone, transaction ids never reused, runtime aborts
  surviving reopen, checkpoint-start recovery, and the
  fuzz-round-2 seed-14 regression (a loser replay that
  materialises a key descriptor through reused page contents).

  Conventions, mirroring the C++ suite:
  - `commitKv` / `committedGet` run one short transaction per
    call on the public `Db` handle.
  - "Crash state" copies are made by copying the database
    files while the session that wrote them is still open,
    exactly like the C++ suite. The original session is
    destroyed only after the copy is frozen; since `Db.destroy`
    closes files without a shutdown checkpoint (the internal
    close is best-effort and writes nothing to the frozen
    copy), the copy keeps the crash state.
  - The tx-id scenario reaches `DbInner` directly, as the C++
    suite reaches `detail::DbInner` directly.

  Adaptation: the C++ suite's helpers take the database by
  reference and let scope exit destroy handles; here the
  helpers return the handle and each scenario destroys or
  shuts it down explicitly, in the same order.
-/

import JomoDB
import Test.Harness

namespace Test.RecoveryTest

open JomoDB

/-- This suite's scratch directory. -/
private def scratchPath (name : String) : IO String :=
  Test.scratchPath "recovery" name

private def cleanup (base : String) : IO Unit :=
  Test.removeDbFiles base

/-- One committed put on the public handle. -/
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

/-- One read-only get on the public handle: `some` value or
`none` for NotFound (the C++ `committed_get`). -/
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
  match ← committedGet h db key with
  | some v => Test.check h false s!"get({key}): expected NotFound, got '{v}'"
  | none => pure ()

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

/-- Copies the db image and every WAL segment (the C++
`copy_db_files`): freezes a crash state while the writing
session is still open. -/
private def copyDbFiles (src dst : String) : IO Unit := do
  writeWholeFile dst (← readWholeFile src)
  let mut i : UInt64 := 1
  while ← Test.pathExists (segmentPath src i) do
    writeWholeFile (segmentPath dst i)
      (← readWholeFile (segmentPath src i))
    i := i + 1
  if ← Test.pathExists (src ++ ".rebuild") then
    writeWholeFile (dst ++ ".rebuild") (← readWholeFile (src ++ ".rebuild"))

/-- Appends bytes to the named WAL segment file (the C++
`append_to_segment`). -/
private def appendToSegment (base : String) (i : UInt64)
    (bytes : ByteArray) : IO Unit := do
  let path := segmentPath base i
  let existing ← readWholeFile path
  writeWholeFile path (existing ++ bytes)

/-- Size of the named WAL segment file. -/
private def segmentSize (base : String) (i : UInt64) : IO UInt64 :=
  Test.fileSizeOrZero (segmentPath base i)

/-- The winning meta copy on disk (the C++ `read_meta`):
both copies read raw, the port's selection applied. -/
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

/-- Creates a fresh database with one committed key, then
shuts it down (the C++ `make_db`). -/
private def makeDb (h : Test.Harness) (base : String) : IO Unit := do
  cleanup base
  match ← Db.open base with
  | .error e => Test.check h false s!"open failed: {repr e.error}"
  | .ok db =>
    commitKv h db "seed" "1"
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy

/-- Opens `base` on the public handle; `none` after recording
the failure. -/
private def openDb (h : Test.Harness) (base : String) : IO (Option Db) := do
  match ← Db.open base with
  | .error e =>
    Test.check h false s!"open({base}) failed: {repr e.error}"
    return none
  | .ok db => return some db

/-! ## Scenarios -/

private def tornTailIgnored (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "torn-tail"
  makeDb h base
  let copy := ← scratchPath "torn-tail-copy"
  cleanup copy
  if let some db ← openDb h base then
    commitKv h db "a" "1"
    -- Garbage after the valid end: a truncated record header.
    appendToSegment base 1 (Test.filled 7 0xEE)
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  if let some db ← openDb h base then
    expectGet h db "seed" "1"
    expectGet h db "a" "1"
    let _ ← db.shutdown
    db.destroy
  cleanup base
  cleanup copy

private def badCrcStopsScan (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "bad-crc"
  makeDb h base
  if let some db ← openDb h base then
    commitKv h db "good" "yes"
    let _ ← db.shutdown
    db.destroy
  -- Corrupt the last byte of segment 1 (inside the final
  -- record's CRC): recovery must stop there, keeping "good".
  let segment := ← readWholeFile (segmentPath base 1)
  Test.check h (segment.size > 0) "segment 1 is empty"
  if segment.size > 0 then
    let mut bytes := segment
    let last := bytes.size - 1
    bytes := bytes.set! last (bytes[last]! ^^^ 0xFF)
    writeWholeFile (segmentPath base 1) bytes
  if let some db ← openDb h base then
    expectGet h db "seed" "1"
    expectGet h db "good" "yes"
    let _ ← db.shutdown
    db.destroy
  cleanup base

private def committedRedoAndLoserUndo (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "redo-undo"
  let copy := ← scratchPath "redo-undo-copy"
  makeDb h base
  cleanup copy
  if let some db ← openDb h base then
    -- A committed transaction...
    commitKv h db "winner" "yes"
    -- ...and a loser that overwrites it and adds a key,
    -- never committing. The handle is left open across the
    -- freeze copy (its destruction afterwards cannot touch
    -- the copy).
    match ← db.begin with
    | .error e => Test.check h false s!"begin failed: {repr e.error}"
    | .ok parts =>
      let loser := Tx.ofParts db.txDb parts
      match ← loser.put (Test.bytesOf "winner") (Test.bytesOf "no") with
      | .error e => Test.check h false s!"loser put failed: {repr e.error}"
      | .ok () => pure ()
      match ← loser.put (Test.bytesOf "loser-only") (Test.bytesOf "x") with
      | .error e => Test.check h false s!"loser put failed: {repr e.error}"
      | .ok () => pure ()
      copyDbFiles base copy
      loser.destroy
    db.destroy
  if let some db ← openDb h copy then
    expectGet h db "seed" "1"
    expectGet h db "winner" "yes"
    expectMissing h db "loser-only"
    let _ ← db.shutdown
    db.destroy
  cleanup base
  cleanup copy

private def txIdsNotReused (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "tx-ids"
  makeDb h base
  -- Append records of a transaction far in the future: a
  -- no-op update (before == after) on the root page and its
  -- commit. The next open must seed the id allocator past it.
  let root := ← readWholeFile base
  let spanStart := (kFirstTreePageId.toNat * kPageSize) + 200
  Test.check h (root.size >= spanStart + 8) "db file too small for the span"
  if root.size >= spanStart + 8 then
    let spanBytes := root.extract spanStart (spanStart + 8)
    let endLsn ← segmentSize base 1
    let update : LogRecord :=
      { type := .update
        txId := 1000000
        pageId := kFirstTreePageId
        spans := #[{ offset := 200, before := spanBytes, after := spanBytes }] }
    appendToSegment base 1 (encodeLogRecord update)
    let commit : LogRecord :=
      { type := .commit, txId := 1000000, prevLsn := endLsn }
    appendToSegment base 1 (encodeLogRecord commit)
  let loaded : LoadedConfig := { config := Config.defaults, source := "" }
  match ← DbInner.openExisting base loaded with
  | .error e => Test.check h false s!"open_existing failed: {repr e.error}"
  | .ok inner =>
    let fresh ← inner.allocateTxId
    Test.check h (fresh > 1000000)
      s!"tx id {fresh} reuses an id present in the log"
    -- A normal rollback still stays rolled back across the
    -- same recovery: nothing above wrote real data.
    let tree := Tree.new inner.treeDb
    match ← tree.getLatest (Test.bytesOf "seed") with
    | .ok value => Test.checkEq h (Test.stringOf value) "1" "seed survives"
    | .error e => Test.check h false s!"get seed failed: {repr e.error}"
    let _ ← inner.shutdown
  cleanup base

private def runtimeAbortSurvivesReopen (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "runtime-abort"
  cleanup base
  -- A tiny pool on purpose: the aborted transaction's undo
  -- and the later scans both have to work with four frames.
  let options : Options := { frame_count := 4 }
  match ← Db.openWithOptions base options with
  | .error e => Test.check h false s!"open failed: {repr e.error}"
  | .ok db =>
    commitKv h db "k" "committed"
    match ← db.begin with
    | .error e => Test.check h false s!"begin failed: {repr e.error}"
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.put (Test.bytesOf "k") (Test.bytesOf "aborted") with
      | .error e => Test.check h false s!"put failed: {repr e.error}"
      | .ok () => pure ()
      for i in [0:200] do
        match ← tx.put (Test.bytesOf s!"filler-{i}")
            (Test.bytesOf s!"f{i}") with
        | .error e =>
          Test.check h false s!"filler put {i} failed: {repr e.error}"
        | .ok () => pure ()
      match ← tx.rollback with
      | .error e => Test.check h false s!"rollback failed: {repr e.error}"
      | .ok () => pure ()
      tx.destroy
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  match ← Db.openWithOptions base options with
  | .error e => Test.check h false s!"reopen failed: {repr e.error}"
  | .ok db =>
    expectGet h db "k" "committed"
    expectMissing h db "filler-0"
    expectMissing h db "filler-199"
    let _ ← db.shutdown
    db.destroy
  cleanup base

private def checkpointStartRecoversPostCheckpointWork
    (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "checkpoint-start"
  let copy := ← scratchPath "checkpoint-start-copy"
  makeDb h base
  cleanup copy
  if let some db ← openDb h base then
    commitKv h db "a" "1"
    -- A shutdown takes a final checkpoint; the copy made
    -- just before it therefore starts recovery from that
    -- checkpoint with post-checkpoint work after it.
    copyDbFiles base copy
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  -- The frozen copy's log analysis must report a checkpoint
  -- start, not the fast path and not the beginning.
  let metaPage ← readMeta copy
  match ← LogReader.open copy kLogSegmentSize with
  | .error e => Test.check h false s!"reader open failed: {repr e.error}"
  | .ok reader =>
    match ← analyzeLog reader metaPage with
    | .error e => Test.check h false s!"analyze failed: {repr e.error}"
    | .ok analysis =>
      Test.check h (!analysis.fastPath) "analysis took the fast path"
      Test.check h (analysis.lastCheckpointEndLsn > 0)
        "no checkpoint end recorded"
      Test.check h (analysis.scanStartLsn > 0)
        "scan does not start at the checkpoint"
      Test.check h (analysis.lastCheckpointEndLsn < analysis.validLogEnd)
        "checkpoint end is not before the log end"
  if let some db ← openDb h copy then
    expectGet h db "seed" "1"
    expectGet h db "a" "1"
    let _ ← db.shutdown
    db.destroy
  cleanup base
  cleanup copy

/-- Scans `base`'s log for the first PageImage that
publishes an overflow page of the given kind, returning the
page it belongs to (the C++ `first_published_chain_head`). -/
private def firstPublishedChainHead (h : Test.Harness) (base : String)
    (kind : UInt16) : IO PageId := do
  match ← LogReader.open base kLogSegmentSize with
  | .error e =>
    Test.check h false s!"reader open failed: {repr e.error}"
    return 0
  | .ok reader =>
    let scanner ← LogReader.scannerFrom reader 0
    let mut result : PageId := 0
    let mut done := false
    while !done do
      match ← LogReader.Scanner.next scanner with
      | .error e =>
        Test.check h false s!"scan failed: {repr e.error}"
        done := true
      | .ok none => done := true
      | .ok (some item) =>
        let record := item.decoded.record
        if record.type == .pageImage then
          let image := record.pageImage
          if OverflowPage.isOverflowImage image &&
              OverflowPage.kind image == kind then
            result := record.pageId
            done := true
    return result

/-- The raw value chain head stored for `key` in the root
leaf's cells, read straight from the database file (the
C++ `raw_value_chain_head`). -/
private def rawValueChainHead (base : String) (key : ByteArray) :
    IO PageId := do
  let metaPage ← readMeta base
  let image ← do
    match ← File.open base oRdOnly with
    | .error _ => pure ⟨Array.replicate kPageSize 0⟩
    | .ok f =>
      let r ← f.readAt (metaPage.rootPageId * kPageSize.toUInt64) kPageSize
      f.close
      match r with
      | .ok img => pure img
      | .error _ => pure ⟨Array.replicate kPageSize 0⟩
  for slot in [0 : TreePage.cellCount image] do
    let cell := TreePage.leafCell image slot
    if cell.keyLength == key.size.toUInt64 && cell.key == key then
      return cell.valueChainHead
  return 0

/-- Regression (fuzz round 2, seed 14): during loser replay,
an aborted transaction's key descriptor must not be
materialised through a chain page that has since been reused
for another key's chain. A creates the long key (its key
chain takes the first overflow page) and stays open; B writes
another key on the same leaf; A aborts (undo removes the long
key's cell, and the abort cleanup releases its key chain —
deferred, per 06 section 5.3, until every transaction that
was active at the abort has ended: B is the last witness, and
its commit is what drains the deferral and actually frees the
page); C commits a one-chain-page value, reusing the freed
page as a VALUE chain; E, the loser, writes and stays open;
the crash copy is frozen with E still open. -/
private def loserReplayToleratesReusedKeyChainPage
    (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "seed14"
  let copy := ← scratchPath "seed14-copy"
  cleanup base
  cleanup copy
  let longKey := Test.stringOf (Test.filled 1101 'x'.toUInt8)
  let mut aKeyHead : PageId := 0
  if let some db ← openDb h base then
    -- A creates the long key and stays open.
    match ← db.begin with
    | .error e => Test.check h false s!"begin A failed: {repr e.error}"
    | .ok partsA =>
      let a := Tx.ofParts db.txDb partsA
      match ← a.put (Test.bytesOf longKey) (Test.bytesOf "v1") with
      | .error e => Test.check h false s!"A put failed: {repr e.error}"
      | .ok () => pure ()
      -- B writes another key on the same leaf: its Update's
      -- before-state is the leaf still holding A's cell.
      match ← db.begin with
      | .error e => Test.check h false s!"begin B failed: {repr e.error}"
      | .ok partsB =>
        let b := Tx.ofParts db.txDb partsB
        match ← b.put (Test.bytesOf "k2") (Test.bytesOf "b-value") with
        | .error e => Test.check h false s!"B put failed: {repr e.error}"
        | .ok () => pure ()
        -- A aborts: undo removes the long key's cell, and the
        -- abort cleanup releases its key chain — deferred
        -- until B, the last witness active at the abort, ends.
        match ← a.rollback with
        | .error e =>
          Test.check h false s!"A rollback failed: {repr e.error}"
        | .ok () => pure ()
        a.destroy
        -- B's commit drains the deferral and actually frees
        -- the page. (While B stayed open the page would
        -- remain allocated, however many allocations passed.)
        match ← b.commit with
        | .error e =>
          Test.check h false s!"B commit failed: {repr e.error}"
        | .ok () => pure ()
        b.destroy
        -- C commits a value of exactly one chain page: the
        -- allocator reuses the freed page as a VALUE chain.
        commitKv h db "c" (Test.stringOf (Test.filled 4032 'z'.toUInt8))
        -- E, the loser, writes and stays open.
        match ← db.begin with
        | .error e => Test.check h false s!"begin E failed: {repr e.error}"
        | .ok partsE =>
          let e := Tx.ofParts db.txDb partsE
          match ← e.put (Test.bytesOf "e") (Test.bytesOf "loser-value") with
          | .error e =>
            Test.check h false s!"E put failed: {repr e.error}"
          | .ok () => pure ()
          copyDbFiles base copy
          -- A's key chain head, from the chain's first
          -- publication in the frozen log — the page A's
          -- rollback released and C's commit then reused.
          aKeyHead ← firstPublishedChainHead h copy kChainKindKey
          -- The session is destroyed without shutdown — for
          -- the copy, this is the crash, with E still open.
          e.destroy
    db.destroy
  if let some db ← openDb h copy then
    expectMissing h db longKey
    expectGet h db "k2" "b-value"
    expectMissing h db "e"
    expectGet h db "c" (Test.stringOf (Test.filled 4032 'z'.toUInt8))
    match ← db.shutdown with
    | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
    | .ok () => pure ()
    db.destroy
  -- The reuse this scenario is built on, asserted rather
  -- than assumed: C's value chain head (its final leaf
  -- descriptor, read raw) is the very page A's key chain
  -- head named.
  let cValueHead ← rawValueChainHead copy (Test.bytesOf "c")
  Test.check h (aKeyHead != 0) "A's key chain head not found in the log"
  Test.check h (cValueHead != 0) "C's value chain head not in the root leaf"
  Test.checkEq h aKeyHead cValueHead
    "the freed key chain page was not reused for C's value chain"
  cleanup base
  cleanup copy

/-- The suite entry point. -/
def run (h : Test.Harness) : IO Unit := do
  tornTailIgnored h
  badCrcStopsScan h
  committedRedoAndLoserUndo h
  txIdsNotReused h
  runtimeAbortSurvivesReopen h
  checkpointStartRecoversPostCheckpointWork h
  loserReplayToleratesReusedKeyChainPage h

end Test.RecoveryTest
