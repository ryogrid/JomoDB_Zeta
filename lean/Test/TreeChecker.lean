/-
Port of `tests/tree_checker.hpp`: the tree invariant checker
shared between the tree suite and (in the C++ tree) the
concurrency suite: I1–I4, uniform leaf depth, and the
right-link chain of each level visiting exactly the nodes the
DFS found, in order, with high keys matching successor low
bounds. The checker fetches pages through the buffer pool
directly, so it may only run when no transaction is active.

With overflow storage (design-mvcc/06), the strings a page
denotes are not always the bytes it stores: leaf keys,
separators and high keys are compared as FULL strings,
materialised through their overflow chains, and separators are
validated under the relaxed invariant of 06 section 4.1
(max(left) < S <= min(right)) — which is exactly what the
routed-bound structure below checks, since a child's key range
is [separator_before, separator_after) in full strings and a
page's high key must equal its successor's low bound.

Adaptations:
- Keys are `ByteArray` throughout the port, so the checker's
  strings are byte arrays and its comparisons are the
  byte-lexicographic order the C++ `std::string` order denotes.
- The C++ checker's mutable members (ok / why / the level map)
  are `IO.Ref`s on the port's checker value; `run` returns the
  final `ok`, and `why` keeps the first failure's message.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.BufferPool
import JomoDB.OverflowChain
import JomoDB.Db
import Test.Harness

namespace Test.TreeChecker

open JomoDB

/-- Byte-lexicographic comparison (the order `std::string`'s
`operator<` denotes: unsigned byte order, shorter-is-less on a
common prefix). -/
def bytesCmp (a b : ByteArray) : Ordering := Id.run do
  let n := min a.size b.size
  for i in [0:n] do
    let x := a[i]!
    let y := b[i]!
    if x != y then
      return if x < y then .lt else .gt
  if a.size < b.size then return .lt
  if a.size > b.size then return .gt
  return .eq

def bytesLt (a b : ByteArray) : Bool := bytesCmp a b == .lt

def bytesGt (a b : ByteArray) : Bool := bytesCmp a b == .gt

/-- Fetches a copy of page `id` through the pool (the C++
`fetch_copy`): `none` when the fetch fails. -/
def fetchCopy (inner : DbInner) (id : PageId) :
    IO (Option PageImage) := do
  match ← inner.pool.fetch id .read with
  | .error _ => return none
  | .ok g =>
    let bytes ← g.bytes
    g.release
    return some bytes

/-- The invariant checker (C++ `jomodb_test::InvariantChecker`). -/
structure InvariantChecker where
  inner : DbInner
  chains : OverflowChains
  okRef : IO.Ref Bool
  whyRef : IO.Ref String
  levelPagesRef : IO.Ref (Array (UInt16 × Array PageId))
  lowOfRef : IO.Ref (Std.HashMap PageId (Option ByteArray))
  leafDepthRef : IO.Ref Int

namespace InvariantChecker

def new (inner : DbInner) : IO InvariantChecker := do
  return { inner, chains := ⟨inner.chainDb⟩,
           okRef := ← IO.mkRef true, whyRef := ← IO.mkRef "",
           levelPagesRef := ← IO.mkRef #[],
           lowOfRef := ← IO.mkRef ∅, leafDepthRef := ← IO.mkRef (-1) }

def ok (c : InvariantChecker) : IO Bool := c.okRef.get

def why (c : InvariantChecker) : IO String := c.whyRef.get

private def fail (c : InvariantChecker) (m : String) : IO Unit := do
  if ← c.okRef.get then
    c.okRef.set false
    c.whyRef.set m

/-- The full string a descriptor denotes, or `none` when its
chain cannot be read (a checker failure, reported by the
caller through `fail`). -/
private def fullString (c : InvariantChecker)
    (d : KeyDescriptor) : IO (Option ByteArray) := do
  if d.totalLength == 0 then return some ByteArray.empty
  match ← c.chains.materialise d with
  | .error _ => return none
  | .ok bytes => return some bytes

private def inRange (k : ByteArray) (low high : Option ByteArray) :
    Bool :=
  (match low with
   | some l => !bytesLt k l
   | none => true) &&
  (match high with
   | some h => bytesLt k h
   | none => true)

private def recordPage (c : InvariantChecker) (level : UInt16)
    (id : PageId) (low : Option ByteArray) : IO Unit := do
  let pages ← c.levelPagesRef.get
  match pages.findIdx? (fun p => p.1 == level) with
  | some i =>
    c.levelPagesRef.set (pages.modify i fun p => (p.1, p.2.push id))
  | none =>
    c.levelPagesRef.set (pages.push (level, #[id]))
  c.lowOfRef.modify (·.insert id low)

private partial def dfs (c : InvariantChecker) (id : PageId)
    (low high : Option ByteArray) (expectLevel : UInt16)
    (depth : Int) : IO Unit := do
  if !(← c.okRef.get) then return
  let img ← match ← fetchCopy c.inner id with
    | none => c.fail "fetch failed during check"; return
    | some img => pure img
  if TreePage.level img != expectLevel then
    c.fail "level mismatch"
    return
  let hk ← match ← c.fullString (TreePage.highKeyDescriptor img) with
    | none => c.fail "high key chain unreadable"; return
    | some hk => pure hk
  match high with
  | some h =>
    if hk != h then
      c.fail "page high key != routed high bound"
      return
  | none =>
    if !hk.isEmpty then
      c.fail "rightmost page carries a high key"
      return
  c.recordPage (TreePage.level img) id low
  if TreePage.type img == .leaf then
    let leafDepth ← c.leafDepthRef.get
    if leafDepth < 0 then
      c.leafDepthRef.set depth
    else if leafDepth != depth then
      c.fail "non-uniform leaf depth"
      return
    let mut prev : ByteArray := ByteArray.empty
    let mut prevKeyLength : UInt64 := 0
    let mut prevKeyHead : PageId := 0
    for i in [0:TreePage.cellCount img] do
      let cell := TreePage.leafCell img i
      let k ← match ← c.fullString
          { stored := cell.key, totalLength := cell.keyLength,
            chainHead := cell.keyChainHead } with
        | none => c.fail "leaf key chain unreadable"; return
        | some k => pure k
      -- Non-decreasing, not strictly increasing: a key's
      -- version chain occupies consecutive slots with equal
      -- keys (design-mvcc/01 section 3.1), which the
      -- non-decreasing check also keeps consecutive (an equal
      -- key can never reappear after a larger one).
      if i > 0 && bytesGt prev k then
        c.fail "leaf keys not non-decreasing"
        return
      -- All version cells of one key carry the SAME key
      -- descriptor (design-mvcc/06 section 3.2): equal full
      -- keys in a run must agree on total length and chain
      -- head.
      if i > 0 && prev == k &&
          (cell.keyLength != prevKeyLength ||
           cell.keyChainHead != prevKeyHead) then
        c.fail "version cells of a key disagree on the key descriptor"
        return
      if !inRange k low high then
        c.fail "leaf key outside [low, high)"
        return
      prev := k
      prevKeyLength := cell.keyLength
      prevKeyHead := cell.keyChainHead
    return
  if expectLevel == 0 || TreePage.cellCount img == 0 then
    c.fail "internal page with level 0 or no cells"
    return
  let mut prevSep : ByteArray := ByteArray.empty
  for i in [1:TreePage.cellCount img] do
    let cell := TreePage.internalCell img i
    let k ← match ← c.fullString cell.descriptor with
      | none => c.fail "separator chain unreadable"; return
      | some k => pure k
    if i > 1 && !bytesLt prevSep k then
      c.fail "separators not strictly increasing"
      return
    prevSep := k
  for i in [0:TreePage.cellCount img] do
    let cell := TreePage.internalCell img i
    let mut clow := low
    if i > 0 then
      match ← c.fullString (TreePage.internalCell img i).descriptor with
      | none => c.fail "separator chain unreadable"; return
      | some s => clow := some s
    let mut chigh := high
    if i + 1 < TreePage.cellCount img then
      match ← c.fullString
          (TreePage.internalCell img (i + 1)).descriptor with
      | none => c.fail "separator chain unreadable"; return
      | some s => chigh := some s
    c.dfs cell.child clow chigh (expectLevel - 1) (depth + 1)
    if !(← c.okRef.get) then return

def run (c : InvariantChecker) : IO Bool := do
  let root ← c.inner.rootPageId
  let rootImg ← match ← fetchCopy c.inner root with
    | none => c.fail "cannot fetch root"; return false
    | some img => pure img
  c.dfs root none none (TreePage.level rootImg) 0
  if !(← c.okRef.get) then return false
  let levelPages ← c.levelPagesRef.get
  let sorted := levelPages.qsort (fun a b => a.1 < b.1)
  for (level, pages) in sorted do
    let mut chain : Array PageId := #[]
    let mut cur := pages[0]!
    let mut cycle := false
    while cur != kNoPage do
      chain := chain.push cur
      let cimg ← match ← fetchCopy c.inner cur with
        | none => c.fail "chain fetch failed"; return false
        | some img => pure img
      if TreePage.level cimg != level then
        c.fail "right-link chain crosses levels"
        return false
      cur := TreePage.rightLink cimg
      if chain.size > pages.size then
        cycle := true
        break
    if cycle then
      c.fail "right-link cycle"
      return false
    if chain != pages then
      c.fail "right-link chain != DFS order"
      return false
    let lowOf ← c.lowOfRef.get
    for i in [0:chain.size - 1] do
      let cimg ← match ← fetchCopy c.inner chain[i]! with
        | none => return false
        | some img => pure img
      let succLow := lowOf.get? chain[i + 1]!
      let hk ← c.fullString (TreePage.highKeyDescriptor cimg)
      match succLow, hk with
      | some (some l), some h =>
        if h != l then
          c.fail "high key != successor low bound"
          return false
      | _, _ =>
        c.fail "high key != successor low bound"
        return false
  return ← c.okRef.get

end InvariantChecker

/-- Runs the checker over `inner` as one harness check, with
the failure message carrying the checker's reason (the C++
suites' `check_tree` / checker-FAIL discipline). -/
def checkTree (h : Harness) (inner : DbInner) (msg : String) :
    IO Unit := do
  let checker ← InvariantChecker.new inner
  let ok ← checker.run
  if ok then
    check h true msg
  else
    check h false s!"{msg}: {← checker.why}"

end Test.TreeChecker
