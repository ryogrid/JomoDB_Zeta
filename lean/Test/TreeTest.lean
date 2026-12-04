/-
Port of `tests/tree_test.cpp`: the B-link tree of
design-mvcc/01 section 3 and design-mvcc/06, driven directly
over a DbInner with a no-WAL stamping sink — scripted
split/height/erase scenarios, the boundary sizes of the
storage format, chained-key splits, the version-chain spill,
and a randomized model test (MT19937-64, seeds 1, 7, 12345)
against a sorted-array model. The invariant checker is the
shared `Test.TreeChecker` (the C++ `tree_checker.hpp`).
Check-for-check correspondence with the C++ file.

Adaptations:
- Keys and values are `ByteArray`; the C++ `std::string`
  keys are their UTF-8 bytes, `pattern_value` bytes are the
  same sequence in a `ByteArray`.
- The model is a sorted `Array (ByteArray × ByteArray)`
  (the C++ `std::map<std::string, Bytes>`), ordered by the
  same byte-lexicographic comparison the checker uses.
- The C++ StampSink stamps the frame image in place through
  a mutable span; the port's stamp reads the guard image,
  sets the page LSN from the same counter, and writes it
  back before marking dirty — the same observable state.
- The height-rand shuffle uses this suite's MT19937-64
  (seed 42) instead of `std::mt19937` + `std::shuffle`;
  the permutation is not asserted, only the resulting
  tree's level and contents are.
-/
import JomoDB.Page
import JomoDB.Tree
import JomoDB.Open
import Test.Harness
import Test.TreeChecker

deriving instance Repr for ByteArray

namespace Test.TreeTest

open JomoDB
open Test.TreeChecker (bytesLt checkTree fetchCopy)

private def scratchPath (name : String) : IO String :=
  Test.scratchPath "tree" name

private def cleanup (base : String) : IO Unit := removeDbFiles base

/-- The C++ suite's `pattern_value`: byte i is
(i * 31 + seed * 17) & 0xFF. -/
private def pattern (n seed : Nat) : ByteArray :=
  ⟨(Array.range n).map fun i => ((i * 31 + seed * 17) &&& 0xFF).toUInt8⟩

/-- Zero-padded decimal: `pad 3 7 = "007"` — the C++ tests'
`%0Nd` key formats. -/
private def pad (width n : Nat) : String :=
  let s := toString n
  (String.ofList (List.replicate (width - s.length) '0')) ++ s

-- ------------------------------------------------------------------
-- Fixture + stamping sink
-- ------------------------------------------------------------------

private def stamp (counter : IO.Ref UInt64) (g : PageGuard) :
    IO (Result Unit) := do
  let n ← counter.modifyGet fun c => (c + 1, c + 1)
  let img ← g.bytes
  g.setBytes (TreePage.setPageLsn img n)
  g.markDirty
  return .ok ()

private structure Fixture where
  inner : DbInner
  sink : PageChangeSink
  base : String

private def makeSink (counter : IO.Ref UInt64) : PageChangeSink where
  dataPageChanged := fun g _ => stamp counter g
  structuralPageChanged := fun g _ => stamp counter g
  pageCreated := fun g => stamp counter g

private def createFixture (h : Harness) (name : String)
    (frames : UInt64) : IO (Option Fixture) := do
  let base ← scratchPath name
  cleanup base
  match ← DbInner.createWithOptions base { frame_count := frames } with
  | .error _ => check h false s!"tree: create {name}"; return none
  | .ok inner =>
    check h true s!"tree: create {name}"
    let counter ← IO.mkRef (0 : UInt64)
    return some { inner, sink := makeSink counter, base }

private def openFixture (h : Harness) (base : String)
    (frames : UInt64) : IO (Option Fixture) := do
  match ← DbInner.openExistingWithOptions base
      { frame_count := frames } with
  | .error _ => check h false "tree: reopen"; return none
  | .ok inner =>
    check h true "tree: reopen"
    let counter ← IO.mkRef (0 : UInt64)
    return some { inner, sink := makeSink counter, base }

private def dispose (h : Harness) (fx : Fixture) : IO Unit := do
  match ← fx.inner.shutdown with
  | .ok () => check h true "tree: fixture shutdown"
  | .error _ => check h false "tree: fixture shutdown"
  cleanup fx.base

private def checkPut (h : Harness) (fx : Fixture) (tree : Tree)
    (k v : ByteArray) : IO Unit := do
  match ← tree.put k v 1 fx.sink with
  | .ok () => check h true "tree: put ok"
  | .error _ => check h false "tree: put ok"

private def checkErase (h : Harness) (fx : Fixture) (tree : Tree)
    (k : ByteArray) : IO Unit := do
  match ← tree.erase k 1 fx.sink with
  | .ok () => check h true "tree: erase ok"
  | .error _ => check h false "tree: erase ok"

-- ------------------------------------------------------------------
-- Model (sorted array) + comparison helpers
-- ------------------------------------------------------------------

private abbrev Model := Array (ByteArray × ByteArray)

private def modelGet (m : Model) (k : ByteArray) : Option ByteArray :=
  (m.find? fun e => e.1 == k).map Prod.snd

private def modelPut (m : Model) (k v : ByteArray) : Model :=
  match m.findIdx? (fun e => e.1 == k) with
  | some i => m.set! i (k, v)
  | none =>
    let pos := (m.findIdx? (fun e => bytesLt k e.1)).getD m.size
    m.extract 0 pos ++ #[(k, v)] ++ m.extract pos m.size

private def modelErase (m : Model) (k : ByteArray) : Model × Bool :=
  match m.findIdx? (fun e => e.1 == k) with
  | some i => (m.extract 0 i ++ m.extract (i + 1) m.size, true)
  | none => (m, false)

private def checkGet (h : Harness) (tree : Tree) (model : Model)
    (key : ByteArray) : IO Unit := do
  match modelGet model key with
  | none =>
    checkErr h (← tree.getLatest key) Error.notFound
      "tree: get missing is NotFound"
  | some v =>
    match ← tree.getLatest key with
    | .ok got =>
      check h true "tree: get present"
      checkBytes h got v "tree: get value"
    | .error _ => check h false "tree: get present"

private def checkScan (h : Harness) (tree : Tree) (model : Model)
    (start finish : ByteArray) : IO Unit := do
  let expected := model.filter fun e =>
    (start.isEmpty || !bytesLt e.1 start) &&
      (finish.isEmpty || bytesLt e.1 finish)
  match ← tree.scanLatest start finish with
  | .error _ => check h false "tree: scan ok"
  | .ok got =>
    check h true "tree: scan ok"
    checkEq h got.size expected.size "tree: scan size"
    if got.size == expected.size then
      for i in [0:got.size] do
        checkBytes h got[i]!.key expected[i]!.1 "tree: scan key"
        checkBytes h got[i]!.value expected[i]!.2 "tree: scan value"

private def checkFull (h : Harness) (tree : Tree) (model : Model) :
    IO Unit :=
  checkScan h tree model ByteArray.empty ByteArray.empty

-- ------------------------------------------------------------------
-- MT19937-64 (the C++ suite's generator, bit for bit)
-- ------------------------------------------------------------------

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

-- ------------------------------------------------------------------
-- Scripted scenarios
-- ------------------------------------------------------------------

private def singleLeafCrudAndValidation (h : Harness) : IO Unit := do
  match ← createFixture h "crud" 16 with
  | none => return
  | some fx =>
    let tree := Tree.new fx.inner.treeDb
    let mut model : Model := #[]
    checkGet h tree model (bytesOf "a")
    checkErr h (← tree.erase (bytesOf "a") 1 fx.sink) Error.notFound
      "tree-crud: erase missing is NotFound"
    checkPut h fx tree (bytesOf "a") (bytesOf "1")
    model := modelPut model (bytesOf "a") (bytesOf "1")
    -- An empty value.
    checkPut h fx tree (bytesOf "b") ByteArray.empty
    model := modelPut model (bytesOf "b") ByteArray.empty
    checkGet h tree model (bytesOf "a")
    checkGet h tree model (bytesOf "b")
    -- Overwrite.
    checkPut h fx tree (bytesOf "a") (bytesOf "22")
    model := modelPut model (bytesOf "a") (bytesOf "22")
    checkGet h tree model (bytesOf "a")
    checkErase h fx tree (bytesOf "a")
    model := (modelErase model (bytesOf "a")).1
    checkGet h tree model (bytesOf "a")
    checkErr h (← tree.erase (bytesOf "a") 1 fx.sink) Error.notFound
      "tree-crud: erase again is NotFound"
    -- Validation: the empty key is the one argument error at
    -- this layer; a 1,025-byte key, a non-UTF-8 key, and a
    -- value past the old in-page maximum all store fine.
    checkErr h (← tree.put ByteArray.empty (bytesOf "v") 1 fx.sink)
      Error.invalidArgument "tree-crud: empty key put refused"
    checkErr h (← tree.getLatest ByteArray.empty)
      Error.invalidArgument "tree-crud: empty key get refused"
    let bigKey := filled 1025 'k'.toNat.toUInt8
    checkPut h fx tree bigKey (bytesOf "v")
    model := modelPut model bigKey (bytesOf "v")
    let badUtf8 : ByteArray := ⟨#[0xFF, 0xFE]⟩
    checkPut h fx tree badUtf8 (bytesOf "v")
    model := modelPut model badUtf8 (bytesOf "v")
    let bigValue := pattern 4026 1
    checkPut h fx tree (bytesOf "ok") bigValue
    model := modelPut model (bytesOf "ok") bigValue
    match ← tree.scanLatest ByteArray.empty badUtf8 with
    | .ok _ => check h true "tree-crud: scan to non-UTF8 bound ok"
    | .error _ => check h false "tree-crud: scan to non-UTF8 bound ok"
    checkFull h tree model
    checkTree h fx.inner "tree-crud: invariant checker"
    dispose h fx

private def leafSplitAndRootInstall (h : Harness) : IO Unit := do
  match ← createFixture h "split" 8 with
  | none => return
  | some fx =>
    let tree := Tree.new fx.inner.treeDb
    let mut model : Model := #[]
    for i in [0:200] do
      let k := bytesOf ("k" ++ pad 3 i)
      let v := pattern 64 i
      checkPut h fx tree k v
      model := modelPut model k v
    -- The root must have been replaced by an internal node.
    let root ← fx.inner.rootPageId
    check h (root != kFirstTreePageId) "tree-split: root replaced"
    match ← fetchCopy fx.inner root with
    | none => check h false "tree-split: fetch root"
    | some img =>
      check h true "tree-split: fetch root"
      check h (TreePage.type img == .internal)
        "tree-split: root is internal"
      checkEq h (TreePage.level img) 1 "tree-split: root level 1"
    checkTree h fx.inner "tree-split: invariant checker"
    checkFull h tree model
    for i in [0:200] do
      if i % 7 == 0 then
        checkGet h tree model (bytesOf ("k" ++ pad 3 i))
    -- Range scans across leaf boundaries.
    checkScan h tree model (bytesOf "k050") (bytesOf "k060")
    checkScan h tree model (bytesOf "k199") ByteArray.empty
    checkScan h tree model ByteArray.empty (bytesOf "k003")
    checkScan h tree model (bytesOf "k060") (bytesOf "k060")
    checkScan h tree model (bytesOf "k070") (bytesOf "k060")
    dispose h fx

private def threeLevelGrowth (h : Harness) : IO Unit := do
  match ← createFixture h "height" 8 with
  | none => return
  | some fx =>
    let tree := Tree.new fx.inner.treeDb
    let mut model : Model := #[]
    for i in [0:5000] do
      let k := bytesOf ("n" ++ pad 5 i)
      let v := pattern 200 i
      checkPut h fx tree k v
      model := modelPut model k v
    match ← fetchCopy fx.inner (← fx.inner.rootPageId) with
    | none => check h false "tree-height: fetch root"
    | some img =>
      check h true "tree-height: fetch root"
      checkEq h (TreePage.level img) 2 "tree-height: root level 2"
    checkTree h fx.inner "tree-height: invariant checker"
    checkFull h tree model
    for i in [0:5000] do
      if i % 97 == 0 then
        checkGet h tree model (bytesOf ("n" ++ pad 5 i))
    dispose h fx
  -- Random insertion order into a fresh tree.
  match ← createFixture h "height-rand" 8 with
  | none => return
  | some fx =>
    let tree := Tree.new fx.inner.treeDb
    let mut model : Model := #[]
    let rng ← rngNew 42
    let orderRef ← IO.mkRef (Array.range 4000)
    for i in [0:4000] do
      let idx := 3999 - i
      if idx > 0 then
        let j := ((← rngNext rng) % (idx + 1).toUInt64).toNat
        let order ← orderRef.get
        orderRef.set ((order.set! idx order[j]!).set! j order[idx]!)
    let order ← orderRef.get
    for idx in order do
      let k := bytesOf ("s" ++ pad 5 idx)
      let v := pattern 300 idx
      checkPut h fx tree k v
      model := modelPut model k v
    match ← fetchCopy fx.inner (← fx.inner.rootPageId) with
    | none => check h false "tree-height-rand: fetch root"
    | some img =>
      check h true "tree-height-rand: fetch root"
      checkEq h (TreePage.level img) 2 "tree-height-rand: root level 2"
    checkTree h fx.inner "tree-height-rand: invariant checker"
    checkFull h tree model
    dispose h fx

private def eraseEmptiesLeafNoMerge (h : Harness) : IO Unit := do
  match ← createFixture h "erase" 8 with
  | none => return
  | some fx =>
    let tree := Tree.new fx.inner.treeDb
    let mut model : Model := #[]
    for i in [0:60] do
      let k := bytesOf ("a" ++ pad 2 i)
      let v := pattern 300 i
      checkPut h fx tree k v
      model := modelPut model k v
    -- Erase a contiguous run long enough to fully delete at
    -- least one whole leaf.
    for i in [10:50] do
      let k := bytesOf ("a" ++ pad 2 i)
      checkErase h fx tree k
      model := (modelErase model k).1
    checkTree h fx.inner "tree-erase: invariant checker"
    checkFull h tree model
    checkGet h tree model (bytesOf "a25")  -- inside the erased run
    checkGet h tree model (bytesOf "a05")  -- neighbours survive
    checkGet h tree model (bytesOf "a55")
    -- Walk the leaf level: a fully-deleted leaf is still
    -- linked (deletes mark versions; leaves are never merged).
    let mut id ← fx.inner.rootPageId
    let mut atLeaf := false
    while !atLeaf do
      match ← fetchCopy fx.inner id with
      | none =>
        check h false "tree-erase: fetch while descending"
        atLeaf := true
      | some img =>
        if TreePage.type img == .leaf then
          atLeaf := true
        else
          id := (TreePage.internalCell img 0).child
    let mut deadLeaves : Nat := 0
    let mut cur := id
    while cur != kNoPage do
      match ← fetchCopy fx.inner cur with
      | none =>
        check h false "tree-erase: fetch leaf"
        cur := kNoPage
      | some img =>
        let mut allDead := TreePage.cellCount img != 0
        for i in [0:TreePage.cellCount img] do
          if (TreePage.leafCell img i).deleter == 0 then
            allDead := false
        if allDead then deadLeaves := deadLeaves + 1
        cur := TreePage.rightLink img
    check h (deadLeaves >= 1)
      "tree-erase: a fully-deleted leaf remains linked"
    dispose h fx

private def boundarySizes (h : Harness) : IO Unit := do
  match ← createFixture h "bounds" 8 with
  | none => return
  | some fx =>
    let tree := Tree.new fx.inner.treeDb
    let mut model : Model := #[]
    let key1024 := filled 1024 'K'.toNat.toUInt8
    let v1934 := pattern 1934 3
    checkPut h fx tree key1024 v1934  -- the guaranteed limit
    model := modelPut model key1024 v1934
    let v3973 := pattern 3973 4
    checkPut h fx tree (bytesOf "x") v3973  -- in-page max
    model := modelPut model (bytesOf "x") v3973
    let key1024b := filled 1024 'L'.toNat.toUInt8
    let v1935 := pattern 1935 5
    checkPut h fx tree key1024b v1935  -- chained, fits anywhere
    model := modelPut model key1024b v1935
    let v3974 := pattern 3974 6
    checkPut h fx tree (bytesOf "y") v3974  -- past the in-page max
    model := modelPut model (bytesOf "y") v3974
    -- Force many splits around the boundary entries.
    for i in [0:300] do
      let k := bytesOf ("m" ++ pad 3 i)
      let v := pattern 100 i
      checkPut h fx tree k v
      model := modelPut model k v
    checkTree h fx.inner "tree-bounds: invariant checker"
    checkFull h tree model
    checkGet h tree model (bytesOf "x")
    checkGet h tree model key1024
    dispose h fx
  -- Overwrite that only fits by splitting the (root) leaf.
  match ← createFixture h "bounds2" 8 with
  | none => return
  | some fx =>
    let tree := Tree.new fx.inner.treeDb
    let mut model : Model := #[]
    for i in [0:15] do
      let k := bytesOf ("o" ++ pad 2 i)
      let v := pattern 200 i
      checkPut h fx tree k v
      model := modelPut model k v
    checkEq h (← fx.inner.rootPageId) kFirstTreePageId
      "tree-bounds2: still a single leaf"
    -- A maximum INLINE value (1,024 bytes): a larger one
    -- would be chained and the cell would not grow at all.
    let big := pattern 1024 9
    checkPut h fx tree (bytesOf "o00") big
    model := modelPut model (bytesOf "o00") big
    check h ((← fx.inner.rootPageId) != kFirstTreePageId)
      "tree-bounds2: the overwrite split the root"
    checkTree h fx.inner "tree-bounds2: invariant checker"
    checkFull h tree model
    dispose h fx

/-- The C++ `padded_key(first, len)`: one `first` byte then
`len - 1` bytes of 'x'. -/
private def paddedKey (first : UInt8) (len : Nat) : ByteArray :=
  ⟨#[first]⟩ ++ filled (len - 1) 'x'.toNat.toUInt8

private def internalSplitByteBoundary (h : Harness) : IO Unit := do
  match ← createFixture h "ibound" 64 with
  | none => return
  | some fx =>
    let tree := Tree.new fx.inner.treeDb
    let mut model : Model := #[]
    for i in [0:200] do
      let k := paddedKey ('a'.toNat + (i % 26)).toUInt8 1020 ++
        bytesOf (toString (1000 + i))  -- 1,024 bytes in all
      let v := pattern 60 i
      checkPut h fx tree k v
      model := modelPut model k v
    match ← fetchCopy fx.inner (← fx.inner.rootPageId) with
    | none => check h false "tree-ibound: fetch root"
    | some img =>
      check h true "tree-ibound: fetch root"
      check h (TreePage.type img == .internal)
        "tree-ibound: root is internal"
      checkEq h (TreePage.level img) 2 "tree-ibound: root level 2"
    checkTree h fx.inner "tree-ibound: invariant checker"
    checkFull h tree model
    dispose h fx

private def leafSplitChainFallback (h : Harness) : IO Unit := do
  match ← createFixture h "chain" 16 with
  | none => return
  | some fx =>
    let tree := Tree.new fx.inner.treeDb
    let mut model : Model := #[]
    -- 60 keys of 2,000 bytes sharing a 1,900-byte prefix.
    let sharedPrefix := filled 1900 'p'.toNat.toUInt8
    for i in [0:60] do
      let k := sharedPrefix ++ bytesOf (toString (1000 + i)) ++
        filled 96 'q'.toNat.toUInt8
      let v := pattern 50 i
      checkPut h fx tree k v
      model := modelPut model k v
    checkTree h fx.inner "tree-chain: invariant checker"
    checkFull h tree model
    dispose h fx

private def splitValueTooLarge (h : Harness) : IO Unit := do
  match ← createFixture h "toolarge" 16 with
  | none => return
  | some fx =>
    let tree := Tree.new fx.inner.treeDb
    let mut model : Model := #[]
    for i in [0:30] do
      let k := bytesOf "a" ++ bytesOf (toString (1000 + i)) ++
        filled 27 'x'.toNat.toUInt8
      let v := pattern 30 i
      checkPut h fx tree k v
      model := modelPut model k v
    checkPut h fx tree (bytesOf "n") ByteArray.empty
    model := modelPut model (bytesOf "n") ByteArray.empty
    let big := pattern 200000 7
    checkPut h fx tree (bytesOf "m") big
    model := modelPut model (bytesOf "m") big
    checkTree h fx.inner "tree-toolarge: invariant checker"
    checkFull h tree model
    dispose h fx

private def chainSpillsInsteadOfFailing (h : Harness) : IO Unit := do
  match ← createFixture h "chainbig" 16 with
  | none => return
  | some fx =>
    let tree := Tree.new fx.inner.treeDb
    let mut model : Model := #[]
    let key := filled 1024 'K'.toNat.toUInt8
    let v := pattern 100 21
    checkPut h fx tree key v
    checkErase h fx tree key
    checkPut h fx tree key v
    checkErase h fx tree key
    checkPut h fx tree key v
    checkErase h fx tree key
    -- The chain holds three marked versions: the head in the
    -- leaf, the two older ones in spill batches behind it.
    let seenRef ← IO.mkRef (0, (0 : PageId))
    match ← tree.visitChain key fun ch =>
        seenRef.set (ch.size,
          if ch.isEmpty then 0 else ch[ch.size - 1]!.versionChainHead) with
    | .ok () => check h true "tree-chainbig: visit chain"
    | .error _ => check h false "tree-chainbig: visit chain"
    let (chainN, tailLink) ← seenRef.get
    checkEq h chainN 1 "tree-chainbig: only the head stays in the leaf"
    check h (tailLink != 0) "tree-chainbig: the rest spilled into batches"
    -- A fourth version is placed without error.
    let v4 := pattern 100 23
    checkPut h fx tree key v4
    model := modelPut model key v4
    match ← tree.getLatest key with
    | .ok got => checkBytes h got v4 "tree-chainbig: latest value"
    | .error _ => check h false "tree-chainbig: latest value"
    checkFull h tree model
    checkTree h fx.inner "tree-chainbig: invariant checker"
    dispose h fx

private def fragments : Array ByteArray :=
  #[bytesOf "a", bytesOf "b", bytesOf "c", bytesOf "d", bytesOf "e",
    bytesOf "k", bytesOf "x", bytesOf "0", bytesOf "1", bytesOf "aa",
    bytesOf "ab", bytesOf "zz", bytesOf "key", bytesOf "-", bytesOf "_",
    bytesOf "é", bytesOf "あ", bytesOf "𝄞"]

private def randomKey (rng : Rng) : IO ByteArray := do
  if (← rngNext rng) % 100 < 3 then
    -- A long key near the 1,024-byte cap.
    return filled (900 + ((← rngNext rng) % 125).toNat)
      'q'.toNat.toUInt8
  let parts := 1 + ((← rngNext rng) % 5).toNat
  let mut key := ByteArray.empty
  for _ in [0:parts] do
    key := key ++ fragments[((← rngNext rng) % 18).toNat]!
  return key

private def randomSize (rng : Rng) (roll : UInt64) : IO UInt64 := do
  if roll < 70 then
    return (← rngNext rng) % 65
  else if roll < 90 then
    return 65 + (← rngNext rng) % 536
  else if roll < 97 then
    return 601 + (← rngNext rng) % 1334
  else
    return 1934  -- exactly the guaranteed limit

private def randomValue (rng : Rng) : IO ByteArray := do
  let roll := (← rngNext rng) % 100
  let n ← randomSize rng roll
  return pattern n.toNat ((← rngNext rng) % 251).toNat

/-- A scan bound: empty (unbounded) with probability 1/4,
else a random key — the C++ `(rng() % 4 == 0) ? "" :
random_key(rng)`. -/
private def randomBound (rng : Rng) : IO ByteArray := do
  if (← rngNext rng) % 4 == 0 then
    return ByteArray.empty
  else
    randomKey rng

private def randomModelTest (h : Harness) (seed : UInt64) :
    IO Unit := do
  match ← createFixture h "random" 4 with  -- tiny pool: evictions
  | none => return
  | some fx =>
    let tree := Tree.new fx.inner.treeDb
    let rng ← rngNew seed
    let mut model : Model := #[]
    for op in [0:4000] do
      let roll := (← rngNext rng) % 100
      if roll < 45 then
        let key ← randomKey rng
        let mut value ← randomValue rng
        -- The cap keeps the random workload's chains short
        -- enough that the in-leaf accounting this loop tracks
        -- stays the whole story (a put itself can no longer
        -- fail for chain size — the spill moves old versions
        -- out of the leaf).
        let bytesRef ← IO.mkRef 0
        match ← tree.visitChain key fun ch => do
            let mut s := 0
            for v in ch do
              s := s + (kLeafCellOverhead + key.size + v.value.size)
            bytesRef.set s with
        | .ok () => check h true "tree-random: visit chain"
        | .error _ => check h false "tree-random: visit chain"
        let chainBytes ← bytesRef.get
        if chainBytes + kLeafCellOverhead + key.size + value.size >
            3500 then
          value := pattern 32 7
        match ← tree.put key value 1 fx.sink with
        | .ok () =>
          check h true "tree-random: put ok"
          model := modelPut model key value
        | .error _ => check h false "tree-random: put ok"
      else if roll < 65 then
        checkGet h tree model (← randomKey rng)
      else if roll < 80 then
        let key ← randomKey rng
        let (m', existed) := modelErase model key
        match ← tree.erase key 1 fx.sink with
        | .ok () =>
          check h existed "tree-random: erase outcome matches model"
          model := m'
        | .error e =>
          check h (!existed) "tree-random: erase outcome matches model"
          checkEq h e.error Error.notFound
            "tree-random: erase missing is NotFound"
          model := m'
      else
        let start ← randomBound rng
        let finish ← randomBound rng
        checkScan h tree model start finish
      if op % 200 == 199 then
        checkFull h tree model
        checkTree h fx.inner "tree-random: invariant checker (batch)"
    checkFull h tree model
    checkTree h fx.inner "tree-random: invariant checker (final)"
    -- Close, reopen with the same tiny pool, and compare again.
    match ← fx.inner.shutdown with
    | .ok () => check h true "tree-random: shutdown before reopen"
    | .error _ => check h false "tree-random: shutdown before reopen"
    match ← openFixture h fx.base 4 with
    | none => return
    | some fx2 =>
      let tree2 := Tree.new fx2.inner.treeDb
      checkFull h tree2 model
      checkTree h fx2.inner "tree-random: invariant checker (reopened)"
      dispose h fx2

def run (h : Harness) : IO Unit := do
  singleLeafCrudAndValidation h
  leafSplitAndRootInstall h
  threeLevelGrowth h
  eraseEmptiesLeafNoMerge h
  boundarySizes h
  internalSplitByteBoundary h
  leafSplitChainFallback h
  splitValueTooLarge h
  chainSpillsInsteadOfFailing h
  randomModelTest h 1
  randomModelTest h 7
  randomModelTest h 12345

end Test.TreeTest
