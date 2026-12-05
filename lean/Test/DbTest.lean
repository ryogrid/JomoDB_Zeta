/-
Port of `tests/db_test.cpp`: Db::open create path and plain
open path, create/shutdown/reopen identity of the meta and
root pages, corrupt file detection, Options handling, and the
page allocator via DbInner. Check-for-check correspondence
with the C++ file.

Adaptations:
- `DbInner::create(base, Options)` is
  `DbInner.createWithOptions`; `DbInner::open_existing` is
  `DbInner.openExistingWithOptions`.
- The C++ setup sessions that end by handle destruction (no
  shutdown, so no clean-shutdown certificate) end through
  `Db.destroy`, the port's destructor counterpart.
- Raw page reads go through the port's `File` layer; the
  one-byte file edits of `flip_byte` are positioned
  read/modify/write through the same layer.
-/
import JomoDB.Api
import JomoDB.Crc32c
import JomoDB.Config
import JomoDB.File
import JomoDB.Db
import JomoDB.Open
import JomoDB.MetaPage
import JomoDB.Page
import JomoDB.Recovery
import JomoDB.LogManager
import Test.Harness

namespace Test.DbTest

open JomoDB

private def scratchPath (name : String) : IO String :=
  Test.scratchPath "db" name

private def cleanup (base : String) : IO Unit := removeDbFiles base

/-- Asserts a `Result` failed with exactly this error (the C++
`CHECK(!r.has_value() && r.error().error == e)` shape; the ok
payload needs no `Repr`). -/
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

private def expectOk (h : Harness) (r : Except ErrorState α)
    (msg : String) : IO Unit :=
  check h r.isOk msg

private def readRawPage (h : Harness) (dbPath : String)
    (id : PageId) : IO PageImage := do
  match ← File.open dbPath oRdOnly with
  | .error _ =>
    check h false "db: raw page open"
    return zeroPage
  | .ok f =>
    check h true "db: raw page open"
    let out ← match ← f.readAt (id * kPageSize.toUInt64) kPageSize with
      | .ok img => check h true "db: raw page read"; pure img
      | .error _ => check h false "db: raw page read"; pure zeroPage
    f.close
    return out

/-- The meta state an open would load: both copies read raw,
the selection applied. -/
private def readMetaSelection (h : Harness) (dbPath : String) :
    IO MetaSelection := do
  let a ← readRawPage h dbPath kMetaCopyAPageId
  let b ← readRawPage h dbPath kMetaCopyBPageId
  return selectMetaPage a b

private def flipByte (h : Harness) (path : String)
    (offset : UInt64) : IO Unit := do
  match ← File.open path oRdWr with
  | .error _ => check h false "db: flip open"
  | .ok f =>
    check h true "db: flip open"
    match ← f.readAt offset 1 with
    | .error _ => check h false "db: flip read"
    | .ok b =>
      check h true "db: flip read"
      let flipped := ⟨#[b[0]! ^^^ 0xFF]⟩
      match ← f.writeAt offset flipped with
      | .ok () => check h true "db: flip write"
      | .error _ => check h false "db: flip write"
    f.close

private def createShutdownReopenIdentity (h : Harness) :
    IO Unit := do
  let base ← scratchPath "identity"
  cleanup base
  let mut rootBefore : PageImage := zeroPage
  match ← Db.open base with
  | .error _ => check h false "db-identity: create open"
  | .ok db =>
    check h true "db-identity: create open"
    check h (← pathExists base) "db-identity: db file exists"
    check h (← pathExists (base ++ ".wal.0000000001"))
      "db-identity: wal segment exists"
    expectOk h (← db.shutdown) "db-identity: shutdown"
    expectOk h (← db.shutdown) "db-identity: shutdown idempotent"
  let metaA ← readRawPage h base kMetaCopyAPageId
  let metaB ← readRawPage h base kMetaCopyBPageId
  rootBefore ← readRawPage h base kFirstTreePageId
  let selection := selectMetaPage metaA metaB
  check h selection.anyValid "db-identity: any valid"
  check h (selection.aValid && selection.bValid)
    "db-identity: both copies valid"
  if selection.anyValid then
    -- Creation wrote generation 0 to A and 1 to B; the initial
    -- checkpoint published generation 2 to A, and shutdown's
    -- checkpoint + clean-shutdown certificate published 3 to B
    -- and 4 to A (design-mvcc/03 section 6.1).
    check h (selection.newestCopy == .a) "db-identity: newest is A"
    checkEq h selection.metaPage.generation 4
      "db-identity: generation 4"
    checkEq h selection.metaPage.rootPageId kFirstTreePageId
      "db-identity: root page"
    checkEq h selection.metaPage.pageCount 3 "db-identity: page count"
    checkEq h selection.metaPage.nextTxId 1 "db-identity: next tx id"
    check h selection.metaPage.cleanShutdown
      "db-identity: clean shutdown"
  check h (TreePage.verifyChecksum rootBefore)
    "db-identity: root checksum"
  check h (TreePage.type rootBefore == .leaf) "db-identity: root leaf"
  checkEq h (TreePage.level rootBefore) 0 "db-identity: root level"
  checkEq h (TreePage.cellCount rootBefore) 0
    "db-identity: root cell count"
  -- Reopen (the fast path) and shut down again: the root page
  -- is byte-identical and the meta state describes the same
  -- database — only generations and checkpoint LSNs advance.
  match ← Db.open base with
  | .error _ => check h false "db-identity: reopen"
  | .ok db =>
    check h true "db-identity: reopen"
    expectOk h (← db.shutdown) "db-identity: shutdown 2"
  checkBytes h (← readRawPage h base kFirstTreePageId) rootBefore
    "db-identity: root byte-identical"
  let selection2 ← readMetaSelection h base
  check h selection2.anyValid "db-identity: any valid 2"
  check h (selection2.aValid && selection2.bValid)
    "db-identity: both valid 2"
  if selection2.anyValid then
    checkEq h selection2.metaPage.rootPageId kFirstTreePageId
      "db-identity: root page 2"
    checkEq h selection2.metaPage.pageCount 3
      "db-identity: page count 2"
    checkEq h selection2.metaPage.nextTxId 1
      "db-identity: next tx id 2"
    check h selection2.metaPage.cleanShutdown
      "db-identity: clean shutdown 2"
    check h (selection2.metaPage.generation > 4)
      "db-identity: generation advanced"
  cleanup base

private def exactlyOneFileIsCorrupt (h : Harness) : IO Unit := do
  let base ← scratchPath "onefile"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "db-onefile: create"
  | .ok db =>
    check h true "db-onefile: create"
    expectOk h (← db.shutdown) "db-onefile: shutdown"
  -- The WAL side of the pair is the segment set; these
  -- databases hold exactly one segment.
  removeQuiet (base ++ ".wal.0000000001")
  expectErr h (← Db.open base) .corrupt
    "db-onefile: missing wal is Corrupt"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "db-onefile: create 2"
  | .ok db =>
    check h true "db-onefile: create 2"
    expectOk h (← db.shutdown) "db-onefile: shutdown 2"
  removeQuiet base
  expectErr h (← Db.open base) .corrupt
    "db-onefile: missing db is Corrupt"
  cleanup base

private def flippedBytesAreCorrupt (h : Harness) : IO Unit := do
  let base ← scratchPath "flip"
  cleanup base
  -- The setup sessions end by handle destruction, NOT
  -- shutdown(): no clean-shutdown certificate exists, so the
  -- opens below run the full recovery path.
  match ← Db.open base with
  | .error _ => check h false "db-flip: create"
  | .ok db =>
    check h true "db-flip: create"
    db.destroy
  -- A flipped byte in BOTH meta copies (inside the reserved
  -- area; the checksum catches it). With both gone the open
  -- falls to the 03 section 6.5 ladder, which stands on the
  -- last EndCheckpoint in the retained log — corrupt that too
  -- and nothing remains: the open fails with Corrupt.
  flipByte h base 100
  flipByte h base (kPageSize.toUInt64 + 100)  -- in copy B
  match ← LogReader.open base kLogSegmentSize with
  | .error _ => check h false "db-flip: log reader open"
  | .ok reader =>
    check h true "db-flip: log reader open"
    match ← findLastEndCheckpoint reader with
    | .ok (some (lsn, _)) =>
      check h true "db-flip: end checkpoint found"
      flipByte h (base ++ ".wal.0000000001") (lsn + 10)
    | _ => check h false "db-flip: end checkpoint found"
    reader.close
  expectErr h (← Db.open base) .corrupt
    "db-flip: bad meta is Corrupt"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "db-flip: create 2"
  | .ok db =>
    check h true "db-flip: create 2"
    db.destroy
  -- A flipped byte in the root page: the plain open path
  -- verifies the root checksum.
  flipByte h base (kFirstTreePageId * kPageSize.toUInt64 + 8)
  expectErr h (← Db.open base) .corrupt
    "db-flip: bad root is Corrupt"
  cleanup base

private def optionsAndAllocator (h : Harness) : IO Unit := do
  let base ← scratchPath "alloc"
  cleanup base
  expectErr h (← Db.openWithOptions base { frame_count := 0 })
    .invalidArgument "db-alloc: frame_count 0 rejected"
  let made ← pathExists base
  check h (!made) "db-alloc: validation before any file"
  match ← DbInner.createWithOptions base { frame_count := 4 } with
  | .error _ => check h false "db-alloc: inner create"
  | .ok db =>
    check h true "db-alloc: inner create"
    -- Tree pages start at page 2: the root is 2, and allocation
    -- hands out 3, 4, ... — never a meta page.
    checkEq h (← db.rootPageId) kFirstTreePageId "db-alloc: root"
    checkEq h (← db.pageCount) 3 "db-alloc: page count 3"
    match ← db.allocatePage with
    | .ok p => checkEq h p 3 "db-alloc: first allocation is 3"
    | .error _ => check h false "db-alloc: first allocation is 3"
    checkEq h (← db.pageCount) 4 "db-alloc: page count 4"
    checkEq h (← db.metaSnapshot).pageCount 4
      "db-alloc: meta page count 4"
    expectOk h (← db.shutdown) "db-alloc: shutdown"
  -- The allocation is durable in the meta page. Generations:
  -- creation 0 (A) and 1 (B), initial checkpoint 2 (A), the
  -- allocation 3 (B), shutdown's checkpoint + certificate
  -- 4 (A) and 5 (B).
  let selection ← readMetaSelection h base
  check h selection.anyValid "db-alloc: any valid"
  if selection.anyValid then
    checkEq h selection.metaPage.pageCount 4
      "db-alloc: durable page count"
    checkEq h selection.metaPage.generation 5
      "db-alloc: generation 5"
    check h (selection.newestCopy == .b) "db-alloc: newest is B"
  -- Reopening sees the grown page count. Page 3 was allocated
  -- but never published, so the open-time FSM rebuild has
  -- reclaimed it as Free and the first allocation reuses it;
  -- the next allocation extends again.
  match ← DbInner.openExistingWithOptions base Options.defaults with
  | .error _ => check h false "db-alloc: inner reopen"
  | .ok db =>
    check h true "db-alloc: inner reopen"
    checkEq h (← db.pageCount) 4 "db-alloc: reopened page count"
    match ← db.allocatePage with
    | .ok p => checkEq h p 3 "db-alloc: reuse of page 3"
    | .error _ => check h false "db-alloc: reuse of page 3"
    checkEq h (← db.pageCount) 4 "db-alloc: count unmoved by reuse"
    match ← db.allocatePage with
    | .ok p => checkEq h p 4 "db-alloc: extension to page 4"
    | .error _ => check h false "db-alloc: extension to page 4"
    checkEq h (← db.pageCount) 5 "db-alloc: page count 5"
    expectOk h (← db.shutdown) "db-alloc: shutdown 2"
  cleanup base

private def storeU32At (img : ByteArray) (off : Nat) (v : UInt32) :
    ByteArray :=
  (Array.range 4).foldl
    (fun out i =>
      out.set! (off + i) ((v >>> (8 * i.toUInt32)) &&& 0xFF).toUInt8)
    img

private def storeU64At (img : ByteArray) (off : Nat) (v : UInt64) :
    ByteArray :=
  (Array.range 8).foldl
    (fun out i =>
      out.set! (off + i) ((v >>> (8 * i.toUInt64)) &&& 0xFF).toUInt8)
    img

/-- A format-1 database file is rejected at open with
Error::Corrupt — no migration (03 section 6.1). The file below
is a well-formed v1 database (its meta page's checksum is valid
under the v1 rules): rejection must come from the format
checks, not from incidental corruption. -/
private def v1MetaImage : ByteArray :=
  let img := (bytesOf "JomoDB01").copySlice 0 zeroPage 0 8
  let img := storeU32At img 8 1      -- format version 1
  let img := storeU32At img 12 4096
  let img := storeU64At img 16 1     -- root at page 1 (v1)
  let img := storeU64At img 24 2     -- page count (v1)
  let img := storeU64At img 32 1     -- next tx ID (v1)
  let crc := (Crc32c.fresh.updateRange img 0 4084).value
  storeU32At img 4084 crc

private def version1FileIsRejected (h : Harness) : IO Unit := do
  let base ← scratchPath "v1"
  cleanup base
  match ← File.open base (oRdWr ||| oCreat) with
  | .error _ => check h false "db-v1: file open"
  | .ok file =>
    check h true "db-v1: file open"
    match ← file.writeAt 0 v1MetaImage with
    | .ok () => check h true "db-v1: meta written"
    | .error _ => check h false "db-v1: meta written"
    let root := TreePage.sealChecksum
      (TreePage.init .leaf 0 { stored := ByteArray.empty })
    match ← file.writeAt kPageSize.toUInt64 root with
    | .ok () => check h true "db-v1: root written"
    | .error _ => check h false "db-v1: root written"
    file.close
  match ← File.open (base ++ ".wal") (oRdWr ||| oCreat) with
  | .error _ => check h false "db-v1: wal open"
  | .ok wal =>
    check h true "db-v1: wal open"
    wal.close
  expectErr h (← Db.open base) .corrupt "db-v1: rejected as Corrupt"
  cleanup base

def run (h : Harness) : IO Unit := do
  createShutdownReopenIdentity h
  exactlyOneFileIsCorrupt h
  flippedBytesAreCorrupt h
  optionsAndAllocator h
  version1FileIsRejected h

end Test.DbTest
