/-
Port of `tests/log_test.cpp`: the WAL record codec and the log
manager (design-mvcc/03): encode/decode round-trips and
rejection cases, append/flush/scan, segment rollover and
padding, truncation, sticky errors, and the concurrent-append
watermark invariant. Check-for-check correspondence with the
C++ file.

Adaptations:
- Each scenario works in its own directory under the scratch
  root (the C++ uses one temp directory per test via
  test_cleanup.hpp); setup removes and recreates it, teardown
  removes it.
- `LogManager.close` is called where the C++ manager's scope
  ends: the port's manager holds its segment descriptors open
  until closed, and the concurrency scenario runs twenty rounds
  of managers in one process.
- The flush-failure scenario uses the file layer's size cap
  (RLIMIT_FSIZE with SIGXFSZ ignored) — the same mechanism the
  C++ test uses, exposed by the port's shim as
  `capFileSize` / `restoreFileSize`.
-/
import Std.Sync
import JomoDB.Api
import JomoDB.Page
import JomoDB.LogRecord
import JomoDB.PageDiff
import JomoDB.LogManager
import JomoDB.File
import Test.Harness

namespace Test.LogTest

open JomoDB

/-- 16 KiB segments keep rollover arithmetic small. -/
private def kSeg : UInt64 := 16384

/-- Fresh per-scenario directory: (directory, db path inside). -/
private def makeScratch (name : String) :
    IO (String × String) := do
  let dir := scratchDir ++ "/log-" ++ name
  removeDirAll dir
  IO.FS.createDirAll ⟨dir⟩
  return (dir, dir ++ "/test.db")

private def cleanup (dir : String) : IO Unit := removeDirAll dir

private def segmentExists (db : String) (index : UInt64) : IO Bool :=
  pathExists (walSegmentFileName db index)

private def segmentFileSize (db : String) (index : UInt64) : IO UInt64 :=
  fileSizeOrZero (walSegmentFileName db index)

/-- A PageImage record's page: a deterministic pattern derived
from the seed. -/
private def patternedImage (seed : UInt64) : PageImage :=
  ⟨(Array.range kPageSize).map fun i => (seed.toNat + i * 7).toUInt8⟩

private def pageImageRecord (page : PageId) (seed : UInt64) :
    LogRecord :=
  { type := .pageImage, pageId := page,
    pageImage := patternedImage seed }

private def recordsEqual (a b : LogRecord) : Bool := a == b

/-- Encode, decode, and require the decoded record to equal the
original and re-encode to the identical bytes (4 checks). -/
private def checkRoundTrip (h : Harness) (original : LogRecord)
    (msg : String) : IO Unit := do
  let encoded := encodeLogRecord original
  match decodeLogRecord encoded with
  | .error e =>
    check h false s!"{msg}: decodes ({e.error})"
    check h false s!"{msg}: total length"
    check h false s!"{msg}: fields round-trip"
    check h false s!"{msg}: re-encode identical"
  | .ok decoded =>
    check h true s!"{msg}: decodes"
    checkEq h decoded.totalLength.toNat encoded.size
      s!"{msg}: total length"
    check h (recordsEqual decoded.record original)
      s!"{msg}: fields round-trip"
    checkBytes h (encodeLogRecord decoded.record) encoded
      s!"{msg}: re-encode identical"

private def expectCorrupt (h : Harness) (bytes : ByteArray)
    (msg : String) : IO Unit := do
  match decodeLogRecord bytes with
  | .ok _ => check h false msg
  | .error e => checkEq h e.error Error.corrupt msg

/-- Recompute the trailing CRC after a deliberate corruption, so
the decoder's structural checks (not the checksum) are what
reject the record. -/
private def fixCrc (bytes : ByteArray) : ByteArray :=
  storeU32 bytes (bytes.size - 4) (crc32c (bytes.extract 0 (bytes.size - 4)))

private def codecRoundTrips (h : Harness) : IO Unit := do
  -- Update with three spans: a plain modification, an
  -- insert-only span (empty before), and a modification at the
  -- very end of the page.
  let tail := filled 96 0x5A
  let update : LogRecord :=
    { type := .update, txId := 7, prevLsn := 12345, pageId := 42,
      spans := #[
        { offset := 100, before := bytesOf "before", after := bytesOf "after!" },
        { offset := 200, before := ByteArray.empty, after := bytesOf "inserted" },
        { offset := 4000, before := tail, after := tail } ] }
  checkRoundTrip h update "log codec: update"
  -- Empty-body types encode at exactly the minimum size.
  let emptyBody : List (LogRecordType × String) :=
    [(.commit, "commit"), (.abort, "abort"),
     (.«end», "end"), (.beginCheckpoint, "begin-checkpoint")]
  for (ty, name) in emptyBody do
    let record : LogRecord := { type := ty, txId := 3, prevLsn := 9 }
    checkEq h (encodeLogRecord record).size kLogRecordMinSize
      s!"log codec: {name} minimum size"
    checkRoundTrip h record s!"log codec: {name}"
  -- CLR: undo_next plus a redo span; a dummy CLR (undo_next ==
  -- prev == 0) is legal.
  let clr : LogRecord :=
    { type := .clr, txId := 5, prevLsn := 77, pageId := 9,
      undoNextLsn := 55,
      spans := #[{ offset := 0, before := bytesOf "x", after := bytesOf "y" }] }
  checkRoundTrip h clr "log codec: clr"
  let dummy : LogRecord := { type := .clr }
  checkRoundTrip h dummy "log codec: dummy clr"
  checkRoundTrip h (pageImageRecord 12 3) "log codec: page image"
  let pageRewrite : LogRecord :=
    { type := .pageRewrite, pageId := 12,
      pageImage := patternedImage 4 }
  checkRoundTrip h pageRewrite "log codec: page rewrite"
  -- EndCheckpoint with the full ATT (one entry per status) and
  -- DPT.
  let endCheckpoint : LogRecord :=
    { type := .endCheckpoint, beginCheckpointLsn := 500,
      redoStartLsn := 450, rootPageId := 2, pageCount := 17,
      att := #[
        { txId := 5, status := .running, firstLsn := 100, lastLsn := 200 },
        { txId := 6, status := .committing, firstLsn := 300, lastLsn := 400 },
        { txId := 7, status := .aborting, firstLsn := 500, lastLsn := 600 } ],
      dpt := #[{ pageId := 2, recLsn := 111 },
               { pageId := 9, recLsn := 222 }] }
  checkRoundTrip h endCheckpoint "log codec: end checkpoint"
  -- FsmSnapshot: a middle chunk and the final chunk.
  let fsmMiddle : LogRecord :=
    { type := .fsmSnapshot, chunkIndex := 0, chunkCount := 2,
      finalChunk := false, fsmFirstPageId := 2,
      fsmEntries := #[
        { freeBytes := 100, garbageBytes := 0, kind := 1, state := 1 },
        { freeBytes := 200, garbageBytes := 50, kind := 3, state := 2 } ] }
  checkRoundTrip h fsmMiddle "log codec: fsm middle chunk"
  let fsmFinal : LogRecord :=
    { type := .fsmSnapshot, chunkIndex := 1, chunkCount := 2,
      finalChunk := true, fsmFirstPageId := 4,
      fsmEntries := #[
        { freeBytes := 0, garbageBytes := 0, kind := 1, state := 3 } ] }
  checkRoundTrip h fsmFinal "log codec: fsm final chunk"

private def codecRejects (h : Harness) : IO Unit := do
  -- The corruption cases start from a good commit encoding.
  let commit : LogRecord := { type := .commit }
  let good := encodeLogRecord commit
  expectCorrupt h ByteArray.empty "log codec: empty rejected"
  expectCorrupt h (good.extract 0 10)
    "log codec: truncated header rejected"
  -- A flipped body byte breaks the CRC.
  let badCrc := good.set! 10 (good[10]! ^^^ 0xFF)
  expectCorrupt h badCrc "log codec: bad crc rejected"
  -- Length field below the minimum (CRC fixed, so the length
  -- check itself must fire).
  let badLen := good.set! 0 20
  expectCorrupt h (fixCrc badLen) "log codec: bad length rejected"
  -- Unknown record type 11 (the type byte is at offset 4).
  let badType := good.set! 4 11
  expectCorrupt h (fixCrc badType) "log codec: bad type rejected"
  -- An empty-body type with a trailing body byte: the encoding
  -- is not canonical, so decode rejects it. Insert a byte
  -- before the CRC and fix length + CRC.
  let grown0 := good.extract 0 (good.size - 4) ++ ⟨#[0]⟩
    ++ good.extract (good.size - 4) good.size
  let grown1 := grown0.set! 0 grown0.size.toUInt8
  expectCorrupt h (fixCrc grown1) "log codec: trailing byte rejected"
  -- Span before-image running past the page end.
  let pastEnd : LogRecord :=
    { type := .update, pageId := 1,
      spans := #[{ offset := 4090, before := bytesOf "0123456789abcdef",
                   after := ByteArray.empty }] }
  expectCorrupt h (encodeLogRecord pastEnd)
    "log codec: span past page end rejected"
  -- Overlapping spans (the second starts inside the first's
  -- before-image range).
  let overlap : LogRecord :=
    { type := .update, pageId := 1,
      spans := #[{ offset := 100, before := bytesOf "0123456789",
                   after := ByteArray.empty },
                 { offset := 105, before := ByteArray.empty,
                   after := bytesOf "x" }] }
  expectCorrupt h (encodeLogRecord overlap)
    "log codec: overlapping spans rejected"
  -- A length-changing span list the splice model admits: an
  -- early delete (100 bytes at offset 0) makes room for a later
  -- span whose after length runs past the page end in
  -- before-image coordinates (3900 + 200 > 4096) but lands at
  -- 3800 in the after image. The codec accepts it; only the
  -- splice onto a concrete page judges total length.
  let spliced : LogRecord :=
    { type := .update, pageId := 1,
      spans := #[{ offset := 0, before := filled 100 0,
                   after := ByteArray.empty },
                 { offset := 3900, before := filled 100 0,
                   after := filled 200 0 }] }
  match decodeLogRecord (encodeLogRecord spliced) with
  | .error _ => check h false "log codec: spliced spans decode"
  | .ok decoded =>
    check h (decoded.record.spans.size == 2)
      "log codec: spliced spans decode"
  -- An Update with no spans is not a page change.
  let spanless : LogRecord := { type := .update, pageId := 1 }
  expectCorrupt h (encodeLogRecord spanless)
    "log codec: spanless update rejected"
  -- FSM chunk index out of range, and a final flag on a
  -- non-final chunk.
  let badChunk : LogRecord :=
    { type := .fsmSnapshot, chunkIndex := 2, chunkCount := 2,
      finalChunk := true }
  expectCorrupt h (encodeLogRecord badChunk)
    "log codec: fsm chunk index rejected"
  let badFinal : LogRecord :=
    { type := .fsmSnapshot, chunkIndex := 0, chunkCount := 2,
      finalChunk := true }
  expectCorrupt h (encodeLogRecord badFinal)
    "log codec: fsm final flag rejected"
  -- Dropping a byte inside the FSM entry array leaves a body
  -- whose length is not a whole number of entries.
  let fsm : LogRecord :=
    { type := .fsmSnapshot, chunkIndex := 0, chunkCount := 1,
      finalChunk := true, fsmFirstPageId := 0,
      fsmEntries := #[{ freeBytes := 1, garbageBytes := 2, kind := 3,
                        state := 4 }] }
  let fsmBytes := encodeLogRecord fsm
  let shrunk0 := fsmBytes.extract 0 (fsmBytes.size - 5)
    ++ fsmBytes.extract (fsmBytes.size - 4) fsmBytes.size
  let shrunk1 := shrunk0.set! 0 (shrunk0[0]! - 1)
  expectCorrupt h (fixCrc shrunk1)
    "log codec: fsm ragged entries rejected"

private def managerAppendFlushScan (h : Harness) : IO Unit := do
  let (dir, db) ← makeScratch "basic"
  let log ← LogManager.new db kSeg 0 256
  check h ((← log.stickyError).isNone) "log basic: no sticky error"
  let update : LogRecord :=
    { type := .update, txId := 7, prevLsn := 0, pageId := 42,
      spans := #[{ offset := 100, before := bytesOf "before",
                   after := bytesOf "after!" }] }
  let updateBytes := encodeLogRecord update
  let commit : LogRecord := { type := .commit, txId := 7 }
  let commitBytes := encodeLogRecord commit
  match ← log.append updateBytes with
  | .ok lsn => checkEq h lsn 0 "log basic: update at lsn 0"
  | .error _ => check h false "log basic: update at lsn 0"
  match ← log.append commitBytes with
  | .ok lsn =>
    checkEq h lsn updateBytes.size.toUInt64
      "log basic: commit follows update"
  | .error _ => check h false "log basic: commit follows update"
  let total := updateBytes.size.toUInt64 + commitBytes.size.toUInt64
  checkEq h (← log.nextLsn) total "log basic: next_lsn"
  match ← log.flushUpTo total with
  | .ok () => check h true "log basic: flush"
  | .error _ => check h false "log basic: flush"
  let wm ← log.watermarks
  checkEq h wm.flushed total "log basic: flushed == total"
  checkEq h wm.written total "log basic: written == total"
  checkEq h wm.next total "log basic: watermark next"
  checkEq h wm.logStart 0 "log basic: log_start 0"
  log.close
  -- Scan the stream back through the reader.
  match ← LogReader.open db kSeg with
  | .error _ => check h false "log basic: reader opens"
  | .ok reader =>
    check h true "log basic: reader opens"
    checkEq h reader.streamSize total "log basic: stream size"
    let scanner ← LogReader.scannerFrom reader 0
    match ← scanner.next with
    | .ok (some item) =>
      checkEq h item.lsn 0 "log basic: scan item 1 lsn"
      check h (item.decoded.record.type == .update)
        "log basic: scan item 1 type"
      check h (recordsEqual item.decoded.record update)
        "log basic: scan item 1 record"
    | _ =>
      check h false "log basic: scan item 1 lsn"
      check h false "log basic: scan item 1 type"
      check h false "log basic: scan item 1 record"
    match ← scanner.next with
    | .ok (some item) =>
      checkEq h item.lsn updateBytes.size.toUInt64
        "log basic: scan item 2 lsn"
      check h (item.decoded.record.type == .commit)
        "log basic: scan item 2 type"
    | _ =>
      check h false "log basic: scan item 2 lsn"
      check h false "log basic: scan item 2 type"
    match ← scanner.next with
    | .ok none => check h true "log basic: scan ends"
    | _ => check h false "log basic: scan ends"
  cleanup dir

private def managerReopenResumes (h : Harness) : IO Unit := do
  let (dir, db) ← makeScratch "reopen"
  let first := pageImageRecord 2 1
  let second := pageImageRecord 3 2
  let recordBytes := (encodeLogRecord first).size.toUInt64
  let mut streamEnd : Lsn := 0
  do
    let log ← LogManager.new db kSeg 0 256
    match ← log.append (encodeLogRecord first) with
    | .ok _ => check h true "log reopen: append 1"
    | .error _ => check h false "log reopen: append 1"
    match ← log.append (encodeLogRecord second) with
    | .ok _ => check h true "log reopen: append 2"
    | .error _ => check h false "log reopen: append 2"
    streamEnd ← log.nextLsn
    match ← log.flushUpTo streamEnd with
    | .ok () => check h true "log reopen: flush"
    | .error _ => check h false "log reopen: flush"
    log.close
  checkEq h streamEnd (2 * recordBytes)
    "log reopen: end after two records"
  -- A new manager starts where the stream ended (recovery
  -- computed this start LSN) and appends continue seamlessly.
  let log ← LogManager.new db kSeg streamEnd 256
  checkEq h (← log.nextLsn) streamEnd "log reopen: resumed next_lsn"
  match ← log.append (encodeLogRecord first) with
  | .ok lsn => checkEq h lsn streamEnd "log reopen: append resumes at end"
  | .error _ => check h false "log reopen: append resumes at end"
  match ← log.flushUpTo (← log.nextLsn) with
  | .ok () => check h true "log reopen: flush after resume"
  | .error _ => check h false "log reopen: flush after resume"
  log.close
  match ← LogReader.open db kSeg with
  | .error _ => check h false "log reopen: reader opens"
  | .ok reader =>
    check h true "log reopen: reader opens"
    checkEq h reader.streamSize (streamEnd + recordBytes)
      "log reopen: stream size after resume"
  cleanup dir

private def rolloverAndPadding (h : Harness) : IO Unit := do
  let (dir, db) ← makeScratch "rollover"
  -- A small append buffer forces the direct-write path to be
  -- irrelevant here and the buffer-drain path to roll segments.
  let log ← LogManager.new db kSeg 0 4096
  let record := pageImageRecord 2 9
  let bytes := encodeLogRecord record
  checkEq h bytes.size 4129 "log rollover: page image record size"
  -- Five records: three fill segment 1 up to 12387, the fourth
  -- does not fit (3997 bytes remain) so the segment is padded
  -- and the record lands at LSN 16384 in segment 2.
  for i in [0:5] do
    let record := pageImageRecord (2 + i.toUInt64) (9 + i.toUInt64)
    match ← log.append (encodeLogRecord record) with
    | .ok _ => check h true s!"log rollover: append {i}"
    | .error _ => check h false s!"log rollover: append {i}"
  checkEq h (← log.nextLsn) (kSeg + 2 * 4129)
    "log rollover: next_lsn after rollover"
  match ← log.flushUpTo (← log.nextLsn) with
  | .ok () => check h true "log rollover: flush"
  | .error _ => check h false "log rollover: flush"
  log.close
  check h (← segmentExists db 1) "log rollover: segment 1 exists"
  check h (← segmentExists db 2) "log rollover: segment 2 exists"
  check h (!(← segmentExists db 3)) "log rollover: no segment 3"
  checkEq h (← segmentFileSize db 1) kSeg
    "log rollover: segment 1 size"
  checkEq h (← segmentFileSize db 2) (2 * 4129)
    "log rollover: segment 2 size"
  match ← LogReader.open db kSeg with
  | .error _ => check h false "log rollover: reader opens"
  | .ok reader =>
    check h true "log rollover: reader opens"
    -- The padding region reads back as zeros.
    match ← reader.readAt 12387 3997 with
    | .error _ => check h false "log rollover: padding reads"
    | .ok pad =>
      check h true "log rollover: padding reads"
      check h (pad.data.all (· == 0)) "log rollover: padding is zero"
    -- A read straddling the boundary stitches the two segments:
    -- 84 bytes of padding tail, then the fourth record's head.
    match ← reader.readAt 16300 200 with
    | .error _ => check h false "log rollover: straddle reads"
    | .ok stitched =>
      check h true "log rollover: straddle reads"
      check h ((stitched.extract 0 84).data.all (· == 0))
        "log rollover: straddle head is padding"
      let fourth := encodeLogRecord (pageImageRecord 5 12)
      checkBytes h (stitched.extract 84 200) (fourth.extract 0 116)
        "log rollover: straddle tail is record 4"
    -- The scanner walks all five records at their true LSNs.
    let scanner ← LogReader.scannerFrom reader 0
    let expected : List (Lsn × PageId) :=
      [(0, 2), (4129, 3), (8258, 4), (16384, 5), (20513, 6)]
    for (wantLsn, wantPage) in expected do
      match ← scanner.next with
      | .ok (some item) =>
        checkEq h item.lsn wantLsn "log rollover: scan lsn"
        checkEq h item.decoded.record.pageId wantPage
          "log rollover: scan page"
      | _ =>
        check h false "log rollover: scan lsn"
        check h false "log rollover: scan page"
    match ← scanner.next with
    | .ok none => check h true "log rollover: scan ends"
    | _ => check h false "log rollover: scan ends"
  cleanup dir

private def midStreamScan (h : Harness) : IO Unit := do
  let (dir, db) ← makeScratch "midscan"
  let log ← LogManager.new db kSeg 0 4096
  for i in [0:5] do
    let record := pageImageRecord (2 + i.toUInt64) (9 + i.toUInt64)
    match ← log.append (encodeLogRecord record) with
    | .ok _ => check h true s!"log midscan: append {i}"
    | .error _ => check h false s!"log midscan: append {i}"
  match ← log.flushUpTo (← log.nextLsn) with
  | .ok () => check h true "log midscan: flush"
  | .error _ => check h false "log midscan: flush"
  log.close
  match ← LogReader.open db kSeg with
  | .error _ => check h false "log midscan: reader opens"
  | .ok reader =>
    check h true "log midscan: reader opens"
    let streamSize := reader.streamSize
    -- Starting mid-stream yields exactly the tail records.
    let scanner ← LogReader.scannerFrom reader 4129
    for want in ([4129, 8258, 16384, 20513] : List Lsn) do
      match ← scanner.next with
      | .ok (some item) =>
        checkEq h item.lsn want "log midscan: tail lsn"
      | _ => check h false "log midscan: tail lsn"
    match ← scanner.next with
    | .ok none => check h true "log midscan: tail scan ends"
    | _ => check h false "log midscan: tail scan ends"
    -- Starting exactly at a segment boundary works too.
    let scanner2 ← LogReader.scannerFrom reader 16384
    match ← scanner2.next with
    | .ok (some item) =>
      checkEq h item.lsn 16384 "log midscan: boundary lsn"
    | _ => check h false "log midscan: boundary lsn"
    -- Starting at the end yields nothing, immediately.
    let scanner3 ← LogReader.scannerFrom reader streamSize
    match ← scanner3.next with
    | .ok none => check h true "log midscan: end scan empty"
    | _ => check h false "log midscan: end scan empty"
    -- Reading past the end of the stream is an error.
    match ← reader.readAt (streamSize - 8) 16 with
    | .ok _ => check h false "log midscan: read past end is Io"
    | .error e =>
      checkEq h e.error Error.io "log midscan: read past end is Io"
  cleanup dir

private def truncationUnlinksWholeSegments (h : Harness) : IO Unit := do
  let (dir, db) ← makeScratch "truncate"
  let log ← LogManager.new db kSeg 0 4096
  for i in [0:9] do
    let record := pageImageRecord (2 + i.toUInt64) (9 + i.toUInt64)
    match ← log.append (encodeLogRecord record) with
    | .ok _ => check h true s!"log truncate: append {i}"
    | .error _ => check h false s!"log truncate: append {i}"
  checkEq h (← log.nextLsn) 45155 "log truncate: next_lsn"
  -- Nothing may be truncated before it is durable: a bound past
  -- the flushed LSN is a no-op (returns the current log start).
  match ← log.truncateBelow 1000000 with
  | .ok start => checkEq h start 0 "log truncate: unflushed no-op"
  | .error _ => check h false "log truncate: unflushed no-op"
  check h (← segmentExists db 1) "log truncate: segment 1 kept"
  match ← log.flushUpTo 45155 with
  | .ok () => check h true "log truncate: flush"
  | .error _ => check h false "log truncate: flush"
  -- Bound inside segment 2: only segment 1 is fully below it.
  match ← log.truncateBelow 20000 with
  | .ok start => checkEq h start 16384 "log truncate: start 16384"
  | .error _ => check h false "log truncate: start 16384"
  checkEq h (← log.logStartLsn) 16384 "log truncate: log_start 16384"
  check h (!(← segmentExists db 1)) "log truncate: segment 1 gone"
  check h (← segmentExists db 2) "log truncate: segment 2 kept"
  -- A bound below the current start changes nothing.
  match ← log.truncateBelow 100 with
  | .ok start => checkEq h start 16384 "log truncate: below start no-op"
  | .error _ => check h false "log truncate: below start no-op"
  -- Bound past the end of segment 2: it goes too; segment 3
  -- (holding the tail) stays.
  match ← log.truncateBelow 1000000 with
  | .ok start => checkEq h start 32768 "log truncate: start 32768"
  | .error _ => check h false "log truncate: start 32768"
  check h (!(← segmentExists db 2)) "log truncate: segment 2 gone"
  check h (← segmentExists db 3) "log truncate: segment 3 kept"
  log.close
  -- The reader sees the truncated stream: first_lsn is the new
  -- start and the surviving records scan from there.
  match ← LogReader.open db kSeg with
  | .error _ => check h false "log truncate: reader opens"
  | .ok reader =>
    check h true "log truncate: reader opens"
    checkEq h reader.firstLsn 32768 "log truncate: reader first_lsn"
    let scanner ← LogReader.scannerFrom reader reader.firstLsn
    for want in ([32768, 36897, 41026] : List Lsn) do
      match ← scanner.next with
      | .ok (some item) =>
        checkEq h item.lsn want "log truncate: surviving lsn"
      | _ => check h false "log truncate: surviving lsn"
    match ← scanner.next with
    | .ok none => check h true "log truncate: scan ends"
    | _ => check h false "log truncate: scan ends"
  cleanup dir

private def oversizedRecordRejected (h : Harness) : IO Unit := do
  let (dir, db) ← makeScratch "oversized"
  let log ← LogManager.new db kSeg 0 4096
  -- A record larger than a whole segment can never be placed.
  let entries : Array FsmSnapshotEntry := (Array.range 3000).map
    fun _ => { freeBytes := 1, garbageBytes := 2, kind := 3, state := 4 }
  let big : LogRecord :=
    { type := .fsmSnapshot, chunkIndex := 0, chunkCount := 1,
      finalChunk := true, fsmFirstPageId := 0, fsmEntries := entries }
  let encoded := encodeLogRecord big
  check h (encoded.size.toUInt64 > kSeg)
    "log oversized: record exceeds segment"
  match ← log.append encoded with
  | .ok _ => check h false "log oversized: append refused"
  | .error e =>
    checkEq h e.error Error.invalidArgument
      "log oversized: append refused"
  -- The rejection is the caller's error, not a sticky one: the
  -- manager keeps working and the stream position is unchanged.
  check h ((← log.stickyError).isNone) "log oversized: no sticky error"
  let commit : LogRecord := { type := .commit, txId := 1 }
  match ← log.append (encodeLogRecord commit) with
  | .ok lsn => checkEq h lsn 0 "log oversized: stream still at 0"
  | .error _ => check h false "log oversized: stream still at 0"
  log.close
  cleanup dir

private def directWriteLargeRecord (h : Harness) : IO Unit := do
  let (dir, db) ← makeScratch "directwrite"
  -- A 64 KiB segment with a 1 KiB append buffer: the 4,129-byte
  -- record exceeds the buffer and takes the direct-write path.
  let log ← LogManager.new db 65536 0 1024
  let record := pageImageRecord 2 9
  let bytes := encodeLogRecord record
  match ← log.append bytes with
  | .ok lsn => checkEq h lsn 0 "log direct: record at 0"
  | .error _ => check h false "log direct: record at 0"
  let commit : LogRecord := { type := .commit, txId := 1 }
  match ← log.append (encodeLogRecord commit) with
  | .ok lsn => checkEq h lsn 4129 "log direct: commit follows"
  | .error _ => check h false "log direct: commit follows"
  match ← log.flushUpTo (← log.nextLsn) with
  | .ok () => check h true "log direct: flush"
  | .error _ => check h false "log direct: flush"
  log.close
  match ← LogReader.open db 65536 with
  | .error _ => check h false "log direct: reader opens"
  | .ok reader =>
    check h true "log direct: reader opens"
    let scanner ← LogReader.scannerFrom reader 0
    match ← scanner.next with
    | .ok (some item) =>
      check h (item.decoded.record.type == .pageImage)
        "log direct: scan page image"
      check h (recordsEqual item.decoded.record record)
        "log direct: scan record equal"
    | _ =>
      check h false "log direct: scan page image"
      check h false "log direct: scan record equal"
    match ← scanner.next with
    | .ok (some item) =>
      check h (item.decoded.record.type == .commit)
        "log direct: scan commit"
    | _ => check h false "log direct: scan commit"
  cleanup dir

private def stickyOnConstructionFailure (h : Harness) : IO Unit := do
  -- The segment directory does not exist: opening the first
  -- segment fails at construction and latches.
  let db := scratchDir ++ "/log-nodir/db"
  let log ← LogManager.new db kSeg 0 4096
  check h ((← log.stickyError).isSome)
    "log sticky-ctor: error latched"
  let commit : LogRecord := { type := .commit, txId := 1 }
  match ← log.append (encodeLogRecord commit) with
  | .ok _ => check h false "log sticky-ctor: append fails"
  | .error e => checkEq h e.error Error.io "log sticky-ctor: append fails"
  match ← log.flushUpTo 0 with
  | .ok _ => check h false "log sticky-ctor: flush fails"
  | .error e => checkEq h e.error Error.io "log sticky-ctor: flush fails"
  log.close

private def stickyOnFlushFailure (h : Harness) : IO Unit := do
  let (dir, db) ← makeScratch "stickyflush"
  let log ← LogManager.new db kSeg 0 128
  let commit : LogRecord := { type := .commit, txId := 1 }
  let bytes := encodeLogRecord commit
  -- The record sits in the append buffer (smaller than the
  -- buffer, nothing written yet).
  match ← log.append bytes with
  | .ok lsn => checkEq h lsn 0 "log sticky-flush: append buffered"
  | .error _ => check h false "log sticky-flush: append buffered"
  -- Cap file sizes at zero: the flush's write must fail.
  match ← capFileSize 0 with
  | .ok () => check h true "log sticky-flush: cap set"
  | .error _ => check h false "log sticky-flush: cap set"
  let flushed ← log.flushUpTo (← log.nextLsn)
  match ← restoreFileSize with
  | .ok () => check h true "log sticky-flush: cap restored"
  | .error _ => check h false "log sticky-flush: cap restored"
  match flushed with
  | .ok _ => check h false "log sticky-flush: flush fails"
  | .error e =>
    checkEq h e.error Error.io "log sticky-flush: flush fails"
    checkEq h e.os_error (some 27) "log sticky-flush: os_error EFBIG"
  -- Everything after the failure reports the sticky error.
  match ← log.append bytes with
  | .ok _ => check h false "log sticky-flush: append now fails"
  | .error e =>
    checkEq h e.error Error.io "log sticky-flush: append now fails"
  match ← log.flushUpTo 0 with
  | .ok _ => check h false "log sticky-flush: flush now fails"
  | .error e =>
    checkEq h e.error Error.io "log sticky-flush: flush now fails"
  checkEq h (← log.flushedLsn) 0 "log sticky-flush: nothing flushed"
  log.close
  cleanup dir

/-- One round of the concurrency scenario; returns false if the
round itself failed (the caller stops, as the C++ main does). -/
private def concurrencyRound (h : Harness) (round : Nat) :
    IO Bool := do
  let failuresBefore ← h.failures.get
  let name := s!"conc{round}"
  let dir := scratchDir ++ "/log-" ++ name
  removeDirAll dir
  IO.FS.createDirAll ⟨dir⟩
  let db := dir ++ "/test.db"
  let log ← LogManager.new db (1024 * 1024) 0 512
  let done ← IO.mkRef false
  let invariantOk ← IO.mkRef true
  -- One fixed record per appender, encoded once.
  let makeRecord : Nat → LogRecord := fun t =>
    { type := .update, txId := (t + 1).toUInt64, prevLsn := 0,
      pageId := 2,
      spans := #[{ offset := 0, before := ByteArray.empty,
                   after := bytesOf "value" }] }
  let mut appenders : Array (Task (Except IO.Error Unit)) := #[]
  for t in [0:4] do
    let bytes := encodeLogRecord (makeRecord t)
    appenders := appenders.push (← IO.asTask (do
      for _ in [0:800] do
        match ← log.append bytes with
        | .ok _ => pure ()
        | .error _ => invariantOk.set false) Task.Priority.dedicated)
  let flusher ← IO.asTask (do
    while !(← done.get) do
      let _ ← log.flushUpTo (← log.nextLsn)
      IO.sleep 1) Task.Priority.dedicated
  let monitor ← IO.asTask (do
    while !(← done.get) do
      let wm ← log.watermarks
      if !(wm.logStart <= wm.flushed && wm.flushed <= wm.written
          && wm.written <= wm.next) then
        invariantOk.set false
      IO.sleep 1) Task.Priority.dedicated
  for t in appenders do
    match ← IO.wait t with
    | .ok () => pure ()
    | .error e =>
      check h false s!"log conc: appender finished ({e})"
  done.set true
  match ← IO.wait flusher with
  | .ok () => pure ()
  | .error e => check h false s!"log conc: flusher finished ({e})"
  match ← IO.wait monitor with
  | .ok () => pure ()
  | .error e => check h false s!"log conc: monitor finished ({e})"
  check h (← invariantOk.get) "log conc: watermark invariant held"
  match ← log.flushUpTo (← log.nextLsn) with
  | .ok () => check h true "log conc: final flush"
  | .error _ => check h false "log conc: final flush"
  let total ← log.nextLsn
  log.close
  -- The stream holds exactly the appended records, at
  -- contiguous LSNs from 0.
  match ← LogReader.open db (1024 * 1024) with
  | .error _ => check h false "log conc: reader opens"
  | .ok reader =>
    check h true "log conc: reader opens"
    let scanner ← LogReader.scannerFrom reader 0
    let mut count : Nat := 0
    let mut expectLsn : Lsn := 0
    let mut scanning := true
    while scanning do
      match ← scanner.next with
      | .ok (some item) =>
        checkEq h item.lsn expectLsn "log conc: contiguous lsn"
        expectLsn := expectLsn + item.decoded.totalLength.toUInt64
        count := count + 1
      | .ok none => scanning := false
      | .error _ =>
        check h false "log conc: scan step"
        scanning := false
    checkEq h count 3200 "log conc: all records present"
    checkEq h expectLsn total "log conc: stream length matches"
  removeDirAll dir
  return (← h.failures.get) == failuresBefore

private def concurrencyWatermarkInvariant (h : Harness) :
    IO Unit := do
  -- Repeated rounds: a race that only sometimes interleaves
  -- badly should still surface.
  let mut round : Nat := 0
  let mut ok := true
  while ok && round < 20 do
    ok ← concurrencyRound h round
    round := round + 1

def run (h : Harness) : IO Unit := do
  codecRoundTrips h
  codecRejects h
  managerAppendFlushScan h
  managerReopenResumes h
  rolloverAndPadding h
  midStreamScan h
  truncationUnlinksWholeSegments h
  oversizedRecordRejected h
  directWriteLargeRecord h
  stickyOnConstructionFailure h
  stickyOnFlushFailure h
  concurrencyWatermarkInvariant h

end Test.LogTest
