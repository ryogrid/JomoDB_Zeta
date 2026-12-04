/-
Port of `tests/page_test.cpp`: page format encode/decode
round-trips, compaction, and checksum behaviour (09 Phase 1
acceptance). Check-for-check correspondence with the C++ file.

Adaptation: the C++ `TreePage` is a mutable view over a caller
image; the port's page layer is pure functions over the image, so
an insert threads the image through (`Option PageImage`, `none`
for the C++ `false`). The scenario structure and every assertion
are unchanged.
-/
import JomoDB.Api
import JomoDB.Crc32c
import JomoDB.Page
import JomoDB.MetaPage
import Test.Harness

namespace Test.PageTest

open JomoDB

/-- The page-layer write form of a cell whose key and value are
stored whole (no overflow chains — chain heads 0, totals equal
to the stored spans), with the given creator/deleter. -/
private def wholeCell (key value : ByteArray) (creator : TxId := 0)
    (deleter : TxId := 0) : TreePage.LeafCellData :=
  { key, value,
    keyLength := key.size.toUInt64, valueLength := value.size.toUInt64,
    creator, deleter }

private def storeU32At (img : PageImage) (off : Nat) (v : UInt32) :
    PageImage :=
  storeU32 img off v

private def storeU64At (img : PageImage) (off : Nat) (v : UInt64) :
    PageImage :=
  storeU64 img off v

/-- One counted insert: the C++ `CHECK(page.insert_leaf_cell(...))`
plus the image threading the pure page layer needs. -/
private def insertLeaf (h : Harness) (img : PageImage) (pos : Nat)
    (cell : TreePage.LeafCellData) (msg : String) : IO PageImage := do
  match TreePage.insertLeafCell img pos cell with
  | some img' => check h true msg; return img'
  | none => check h false msg; return img

private def insertInternal (h : Harness) (img : PageImage) (pos : Nat)
    (key : KeyDescriptor) (child : PageId) (msg : String) :
    IO PageImage := do
  match TreePage.insertInternalCell img pos key child with
  | some img' => check h true msg; return img'
  | none => check h false msg; return img

private def setLeftmost (h : Harness) (img : PageImage)
    (child : PageId) (msg : String) : IO PageImage := do
  match TreePage.setLeftmostChild img child with
  | some img' => check h true msg; return img'
  | none => check h false msg; return img

private def metaRoundTrip (h : Harness) : IO Unit := do
  let m : MetaPage :=
    { generation := 11, rootPageId := 7, pageCount := 42,
      nextTxId := 9, lastCheckpointLsn := 1000, redoStartLsn := 900,
      logStartLsn := 800, logSegmentSize := kLogSegmentSize,
      fsmSnapshotLsn := 950, createdWithVersion := 3,
      cleanShutdown := true, logEndAtShutdown := 1234 }
  let image := encodeMetaPage m
  match decodeMetaPage image with
  | .error _ => check h false "page: meta decodes"
  | .ok decoded =>
    check h true "page: meta decodes"
    checkEq h decoded.generation 11 "page: meta generation"
    checkEq h decoded.rootPageId 7 "page: meta root_page_id"
    checkEq h decoded.pageCount 42 "page: meta page_count"
    checkEq h decoded.nextTxId 9 "page: meta next_tx_id"
    checkEq h decoded.lastCheckpointLsn 1000
      "page: meta last_checkpoint_lsn"
    checkEq h decoded.redoStartLsn 900 "page: meta redo_start_lsn"
    checkEq h decoded.logStartLsn 800 "page: meta log_start_lsn"
    checkEq h decoded.logSegmentSize kLogSegmentSize
      "page: meta log_segment_size"
    checkEq h decoded.fsmSnapshotLsn 950 "page: meta fsm_snapshot_lsn"
    checkEq h decoded.createdWithVersion 3
      "page: meta created_with_version"
    check h decoded.cleanShutdown "page: meta clean_shutdown"
    checkEq h decoded.logEndAtShutdown 1234
      "page: meta log_end_at_shutdown"
  -- A flipped byte anywhere in the covered range breaks the checksum.
  let flipped := image.set! 100 (image[100]! ^^^ 0xFF)
  match decodeMetaPage flipped with
  | .ok _ => check h false "page: flipped meta rejected"
  | .error e =>
    check h true "page: flipped meta rejected"
    checkEq h e.error Error.corrupt "page: flipped meta is Corrupt"
  -- So does a corrupted magic (the checksum catches it first).
  let badMagic := image.set! 0 88  -- 'X'
  match decodeMetaPage badMagic with
  | .ok _ => check h false "page: bad-magic meta rejected"
  | .error _ => check h true "page: bad-magic meta rejected"

/-- A format-1 meta page (the old single-copy layout: magic
"JomoDB01", version 1, root/page_count/next_tx_id at the old
offsets, checksum over [0, 4084)) must not decode: format 2
rejects version 1 rather than migrating it (03 section 6.1). -/
private def metaV1IsRejected (h : Harness) : IO Unit := do
  let mut image := zeroPage
  image := copyRange (bytesOf "JomoDB01") 0 image 0 8
  image := storeU32At image 8 1       -- format version 1
  image := storeU32At image 12 4096   -- page size
  image := storeU64At image 16 1      -- root page ID (old offset)
  image := storeU64At image 24 2      -- page count (old offset)
  image := storeU64At image 32 1      -- next tx ID (old offset)
  let crc := crc32c (image.extract 0 4084)
  image := storeU32At image 4084 crc
  match decodeMetaPage image with
  | .ok _ => check h false "page: v1 meta rejected"
  | .error e =>
    check h true "page: v1 meta rejected"
    checkEq h e.error Error.corrupt "page: v1 meta is Corrupt"

private def metaImageWith (generation : UInt64) (root : PageId) :
    PageImage :=
  encodeMetaPage
    { generation, rootPageId := root, pageCount := 42, nextTxId := 9,
      logSegmentSize := kLogSegmentSize }

/-- Copy selection (03 section 6.5, rung 1): of two valid copies
the higher generation wins; a torn copy loses to the surviving
one whatever its generation; two torn copies are both-invalid. -/
private def metaCopySelection (h : Harness) : IO Unit := do
  do
    let selection := selectMetaPage (metaImageWith 5 7)
      (metaImageWith 3 8)
    check h selection.anyValid "page: select 5/3 any valid"
    check h (selection.aValid && selection.bValid)
      "page: select 5/3 both valid"
    check h (selection.newestCopy == .a) "page: select 5/3 newest A"
    checkEq h selection.metaPage.generation 5
      "page: select 5/3 generation"
    checkEq h selection.metaPage.rootPageId 7 "page: select 5/3 root"
  do
    let selection := selectMetaPage (metaImageWith 3 7)
      (metaImageWith 5 8)
    check h (selection.newestCopy == .b) "page: select 3/5 newest B"
    checkEq h selection.metaPage.generation 5
      "page: select 3/5 generation"
    checkEq h selection.metaPage.rootPageId 8 "page: select 3/5 root"
  do
    -- Copy B torn (a flipped byte in its covered range): copy
    -- A wins despite holding the older generation.
    let tornB0 := metaImageWith 9 8
    let tornB := tornB0.set! 200 (tornB0[200]! ^^^ 0xFF)
    let selection := selectMetaPage (metaImageWith 3 7) tornB
    check h selection.anyValid "page: select torn-B any valid"
    check h (selection.aValid && !selection.bValid)
      "page: select torn-B validity"
    check h (selection.newestCopy == .a) "page: select torn-B newest A"
    checkEq h selection.metaPage.generation 3
      "page: select torn-B generation"
  do
    let tornA0 := metaImageWith 9 7
    let tornA := tornA0.set! 200 (tornA0[200]! ^^^ 0xFF)
    let tornB0 := metaImageWith 10 8
    let tornB := tornB0.set! 300 (tornB0[300]! ^^^ 0xFF)
    let selection := selectMetaPage tornA tornB
    check h selection.bothInvalid "page: select both torn invalid"
    check h (!selection.aValid && !selection.bValid)
      "page: select both torn validity"
  do
    -- The publish sequence itself: creation leaves A at
    -- generation 0 and B at generation 1; each publish writes
    -- the alternate copy with generation + 1, and selection
    -- tracks the latest throughout.
    let mut a := metaImageWith 0 7
    let mut b := metaImageWith 1 7
    check h ((selectMetaPage a b).newestCopy == .b)
      "page: publish seq gen1 is B"
    a := metaImageWith 2 7
    let s2 := selectMetaPage a b
    check h (s2.newestCopy == .a && s2.metaPage.generation == 2)
      "page: publish seq gen2 is A"
    b := metaImageWith 3 7
    let s3 := selectMetaPage a b
    check h (s3.newestCopy == .b && s3.metaPage.generation == 3)
      "page: publish seq gen3 is B"

private def leafRoundTrip (h : Harness) : IO Unit := do
  let hk := bytesOf "m"
  let mut img := TreePage.init .leaf 0
    { stored := hk, totalLength := hk.size.toUInt64, chainHead := 0 }
  check h (TreePage.type img == .leaf) "page: leaf type"
  checkEq h (TreePage.level img) 0 "page: leaf level"
  checkEq h (TreePage.cellCount img) 0 "page: leaf cell count 0"
  checkEq h (TreePage.highKeyLength img) 1 "page: leaf high key length"
  checkEq h (stringOf (TreePage.highKey img)) "m" "page: leaf high key"
  checkEq h (TreePage.contentStart img) kPageSize
    "page: leaf content start"
  -- Insert in sorted slot order (the page layer inserts at the
  -- caller's position): b, then a before it, then c after.
  let kb := bytesOf "b"; let vb := bytesOf "two"
  let ka := bytesOf "a"; let va := bytesOf "one"
  let kc := bytesOf "c"; let vc := bytesOf "three"
  img ← insertLeaf h img 0 (wholeCell kb vb 7) "page: insert b"
  img ← insertLeaf h img 0 (wholeCell ka va 7) "page: insert a"
  img ← insertLeaf h img 2 (wholeCell kc vc 9 11) "page: insert c"
  checkEq h (TreePage.cellCount img) 3 "page: leaf cell count 3"
  checkEq h (stringOf (TreePage.leafCell img 0).key) "a"
    "page: cell 0 key"
  checkEq h (stringOf (TreePage.leafCell img 0).value) "one"
    "page: cell 0 value"
  checkEq h (stringOf (TreePage.leafCell img 1).key) "b"
    "page: cell 1 key"
  checkEq h (stringOf (TreePage.leafCell img 1).value) "two"
    "page: cell 1 value"
  checkEq h (stringOf (TreePage.leafCell img 2).key) "c"
    "page: cell 2 key"
  checkEq h (stringOf (TreePage.leafCell img 2).value) "three"
    "page: cell 2 value"
  -- The version fields round-trip: totals, chain heads (0 =
  -- stored whole), creator, deleter.
  checkEq h (TreePage.leafCell img 0).keyLength 1 "page: cell 0 key len"
  checkEq h (TreePage.leafCell img 0).valueLength 3
    "page: cell 0 value len"
  checkEq h (TreePage.leafCell img 0).keyChainHead 0
    "page: cell 0 key chain"
  checkEq h (TreePage.leafCell img 0).valueChainHead 0
    "page: cell 0 value chain"
  checkEq h (TreePage.leafCell img 0).creator 7 "page: cell 0 creator"
  checkEq h (TreePage.leafCell img 0).deleter 0 "page: cell 0 deleter"
  checkEq h (TreePage.leafCell img 2).creator 9 "page: cell 2 creator"
  checkEq h (TreePage.leafCell img 2).deleter 11 "page: cell 2 deleter"
  -- The deleter can be set and cleared in place (the delete
  -- mark of design-mvcc/01 section 5.3 and its undo).
  img := TreePage.setLeafDeleter img 0 13
  checkEq h (TreePage.leafCell img 0).deleter 13 "page: deleter set"
  img := TreePage.setLeafDeleter img 0 0
  checkEq h (TreePage.leafCell img 0).deleter 0 "page: deleter cleared"
  -- The version chain head (design-mvcc/01 section 3.4's
  -- spill-batch link) round-trips through the cell codec and
  -- can be moved in place, without disturbing the cell's
  -- other fields.
  checkEq h (TreePage.leafCell img 0).versionChainHead 0
    "page: version chain head 0"
  img := TreePage.setLeafVersionChainHead img 0 42
  checkEq h (TreePage.leafCell img 0).versionChainHead 42
    "page: version chain head set"
  checkEq h (TreePage.leafCell img 0).creator 7
    "page: creator undisturbed"
  img := TreePage.setLeafVersionChainHead img 0 0
  checkEq h (TreePage.leafCell img 0).versionChainHead 0
    "page: version chain head cleared"
  -- Free space: 4096 - header(64) - high key(1) - 3 slots(6)
  -- - contents ((56+1+3) + (56+1+3) + (56+1+5) = 182).
  checkEq h (TreePage.freeSpace img) (4096 - 64 - 1 - 6 - 182)
    "page: leaf free space"
  -- An empty value is legal and distinct from absence.
  let kd := bytesOf "d"
  img ← insertLeaf h img 3 (wholeCell kd ByteArray.empty)
    "page: insert d empty value"
  checkEq h (TreePage.cellCount img) 4 "page: leaf cell count 4"
  check h (TreePage.leafCell img 3).value.isEmpty
    "page: cell 3 value empty"
  -- Header fields round-trip.
  img := TreePage.setPageLsn img 12345
  img := TreePage.setRightLink img 77
  checkEq h (TreePage.pageLsn img) 12345 "page: page lsn"
  checkEq h (TreePage.rightLink img) 77 "page: right link"

private def leafCapacityBoundary (h : Harness) : IO Unit := do
  -- Worst legal case: a 1,024-byte high key, a 1,024-byte key
  -- and a 1,926-byte value fill the page exactly (the 56-byte
  -- versioned fixed part of design-mvcc/01 section 3.1 leaves
  -- 4096 - 64 - 1024 - 2 - 56 - 1024 = 1926 for the value);
  -- one byte more does not fit.
  let hk := filled 1024 0x68  -- 'h'
  let mut img := TreePage.init .leaf 0
    { stored := hk, totalLength := hk.size.toUInt64, chainHead := 0 }
  let key := filled 1024 0x6B  -- 'k'
  let value := filled 1926 0x76  -- 'v'
  img ← insertLeaf h img 0 (wholeCell key value) "page: exact fill fits"
  checkEq h (TreePage.freeSpace img) 0 "page: exact fill free space 0"
  let key2 := filled 1024 0x78  -- 'x'
  match TreePage.insertLeafCell img 1 (wholeCell key2 value) with
  | some _ => check h false "page: one byte more does not fit"
  | none => check h true "page: one byte more does not fit"
  -- The same insert with a 1,927-byte value fails on an empty page.
  let img2 := TreePage.init .leaf 0
    { stored := hk, totalLength := hk.size.toUInt64, chainHead := 0 }
  let value2 := filled 1927 0x76
  match TreePage.insertLeafCell img2 0 (wholeCell key value2) with
  | some _ => check h false "page: 1927-byte value does not fit"
  | none => check h true "page: 1927-byte value does not fit"

private def eraseAndCompact (h : Harness) : IO Unit := do
  let mut img := TreePage.init .leaf 0 { stored := ByteArray.empty }
  let keys := "abcd"
  let mut i : Nat := 0
  for c in keys.toList do
    let k := bytesOf (String.ofList [c])
    let v := filled 900 (0x30 + i.toUInt8)  -- '0' + i
    img ← insertLeaf h img i (wholeCell k v) s!"page: insert {c}"
    i := i + 1
  -- Erase b and c: their content bytes become holes (957 bytes
  -- each) inside the content region; the free gap does not grow.
  img := TreePage.eraseCell img 1  -- b
  img := TreePage.eraseCell img 1  -- c (shifted into slot 1)
  checkEq h (TreePage.cellCount img) 2 "page: count after erases"
  checkEq h (stringOf (TreePage.leafCell img 0).key) "a"
    "page: cell 0 is a"
  checkEq h (stringOf (TreePage.leafCell img 1).key) "d"
    "page: cell 1 is d"
  checkEq h (TreePage.liveContentBytes img) (2 * (56 + 1 + 900))
    "page: live content bytes"
  let gapBefore := TreePage.freeSpace img
  checkEq h gapBefore (4096 - 64 - 2 * 2 - 4 * (56 + 1 + 900))
    "page: gap before compacting insert"
  -- A 500-byte value does not fit in the gap (holes do not count)
  -- but fits after compaction reclaims the holes.
  let ke := bytesOf "e"
  let big := filled 500 0x7A  -- 'z'
  check h (big.size + 56 + 1 + kSlotSize > gapBefore)
    "page: big value exceeds the gap"
  img ← insertLeaf h img 2 (wholeCell ke big)
    "page: insert e after compaction"
  checkEq h (TreePage.cellCount img) 3 "page: count after e"
  checkEq h (stringOf (TreePage.leafCell img 0).key) "a"
    "page: cell 0 still a"
  checkEq h (stringOf (TreePage.leafCell img 1).key) "d"
    "page: cell 1 still d"
  checkEq h (TreePage.leafCell img 1).value.size 900
    "page: cell 1 value size"
  checkEq h (stringOf (TreePage.leafCell img 2).key) "e"
    "page: cell 2 is e"
  checkEq h (TreePage.leafCell img 2).value.size 500
    "page: cell 2 value size"
  -- After compaction the contents are contiguous.
  checkEq h (TreePage.contentStart img)
    (kPageSize - TreePage.liveContentBytes img)
    "page: contents contiguous after compaction"

private def internalRoundTrip (h : Harness) : IO Unit := do
  let mut img := TreePage.init .internal 1 { stored := ByteArray.empty }
  check h (TreePage.type img == .internal) "page: internal type"
  checkEq h (TreePage.level img) 1 "page: internal level"
  img ← setLeftmost h img 5 "page: set leftmost 5"
  checkEq h (TreePage.cellCount img) 1 "page: internal count 1"
  checkEq h (TreePage.internalCell img 0).child 5
    "page: leftmost child 5"
  check h (TreePage.internalCell img 0).key.isEmpty
    "page: pseudo-cell key empty"
  let kk := bytesOf "k"; let ka := bytesOf "a"
  img ← insertInternal h img 1
    { stored := kk, totalLength := kk.size.toUInt64, chainHead := 0 } 9
    "page: insert separator k"
  img ← insertInternal h img 1
    { stored := ka, totalLength := ka.size.toUInt64, chainHead := 0 } 7
    "page: insert separator a"  -- shifts "k" to slot 2
  checkEq h (TreePage.cellCount img) 3 "page: internal count 3"
  checkEq h (TreePage.internalCell img 0).child 5
    "page: slot 0 child 5"
  checkEq h (stringOf (TreePage.internalCell img 1).key) "a"
    "page: slot 1 key a"
  checkEq h (TreePage.internalCell img 1).child 7 "page: slot 1 child 7"
  checkEq h (stringOf (TreePage.internalCell img 2).key) "k"
    "page: slot 2 key k"
  checkEq h (TreePage.internalCell img 2).child 9 "page: slot 2 child 9"
  -- The leftmost child can be re-pointed in place.
  img ← setLeftmost h img 6 "page: re-point leftmost 6"
  checkEq h (TreePage.internalCell img 0).child 6
    "page: leftmost child 6"
  checkEq h (TreePage.cellCount img) 3 "page: internal count still 3"

private def checksumBehaviour (h : Harness) : IO Unit := do
  let mut img := TreePage.init .leaf 0 { stored := ByteArray.empty }
  let k := bytesOf "key"; let v := bytesOf "value"
  img ← insertLeaf h img 0 (wholeCell k v) "page: checksum insert"
  img := TreePage.sealChecksum img
  check h (TreePage.verifyChecksum img) "page: checksum verifies"
  -- A flipped byte in the cell area is caught.
  let flipped := img.set! (kPageSize - 1) (img[kPageSize - 1]! ^^^ 1)
  check h (!TreePage.verifyChecksum flipped)
    "page: flipped cell byte caught"
  -- And one in the header.
  let flippedHeader := img.set! 8 (img[8]! ^^^ 1)
  check h (!TreePage.verifyChecksum flippedHeader)
    "page: flipped header byte caught"

def run (h : Harness) : IO Unit := do
  checkEq h (crc32c (bytesOf "123456789")) 0xE3069283
    "page: crc32c test vector"
  metaRoundTrip h
  metaV1IsRejected h
  metaCopySelection h
  leafRoundTrip h
  leafCapacityBoundary h
  eraseAndCompact h
  internalRoundTrip h
  checksumBehaviour h

end Test.PageTest
