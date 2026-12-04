/-
B-link tree — port of `src/tree/tree.hpp` / `src/tree/tree.cpp`
(03-b-link-tree.md): point lookup, insert, erase and range scan
over the buffer pool, following the latch protocol of 03 sections
3 and 6 (coupled descent, shared latches on ancestors, the
exclusive latch only on the target leaf or the separator-posting
node, root changes only through the DbInner root latch).

Leaf cells are MVCC versions (design-mvcc/01 section 3): all
versions of a key are consecutive cells in one leaf, newest
first, each carrying its creator/deleter transaction IDs. The
in-leaf cells are only the newest SEGMENT of the key's logical
chain: when a group-growing operation would push the segment
past the placement budget of 01 section 3.4, the segment's
oldest versions spill into an overflow batch (a version chain),
linked from the segment's oldest cell. This layer owns the
chain mechanics — locating a key's chain, inserting a version
at its head, rewriting a version's value in place, marking and
unmarking the head's deleter field, removing a version (in the
leaf, or in a batch, by the batch copy of 01 section 3.4) — and
reports every page change through a PageChangeSink for
physiological WAL logging. Visibility (which version a snapshot
sees) is the version store's business (Phase 6); the writer's-
view rules of 01 section 5.3 are applied by the transaction
layer, which holds the key lock that makes the chain head
stable. The two exceptions are `put` / `erase` below: the
latest-state convenience form the tree's own test suite drives
(a single fictitious writer, so the writer's view collapses to
"the head is mine or committed").

Keys and values past the inline thresholds live in overflow
chains (design-mvcc/06; `JomoDB/OverflowChain.lean`): a long
key stores a 64-byte prefix in its cells plus a shared key
chain, a long value a per-version value chain, and separators
are shortened prefixes under the relaxed invariant of 06
section 4.1. Every comparison in this layer goes through the
chain module's descriptor primitive, so a prefix comparison
never decides what only the full string can (06 section 4.4).

Operations validate their arguments exactly as the public API
will (07-public-api.md): keys are non-empty arbitrary byte
strings (06 section 9 — no UTF-8 condition); the configured
size limits are the transaction layer's to enforce, since they
are configuration, not format.

Lean notes (PORTING.md has the entry): the C++ class holds a
`DbInner&`; DbInner lands in Phase 9, so the operations take a
`Tree` value wrapping `TreeDb` — the slice of DbInner this
layer consumes, supplied as injected function values on the
buffer pool's WAL-hook pattern (the pool itself is reached
through the `ChainDb` the tree's `OverflowChains` is built
over). The C++ `TreePage` mutable view becomes image values
threaded through the Page layer's pure functions: a mutation
is computed from the guard's current image and written back
with `PageGuard.setBytes` before any point at which the C++
would observe it (a sink report, a re-read through the guard,
handing the guard on). The C++ guards are RAII; here
`PageGuard.release` is called explicitly at exactly the points
where the C++ guard would be destroyed, reset, or moved from
and destroyed — including the split functions, which consume
their guard as the C++ by-value parameters do.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.BufferPool
import JomoDB.OverflowChain
import JomoDB.PageDiff

namespace JomoDB

/-- A key parameter of the public API shape (07-public-api.md;
02 section 4): non-empty unless `allowEmpty` (the open scan
bounds of decision D6). Keys are arbitrary byte strings
(design-mvcc/06 section 9 — no UTF-8 condition, no format
length cap; the configured limits are enforced by the
transaction layer). Shared by the tree layer and the
transaction layer, which must reject the same arguments before
taking any lock. C++ `validate_key_arg`. -/
def validateKeyArg (key : ByteArray) (allowEmpty : Bool) :
    Result Unit :=
  if key.isEmpty && !allowEmpty then
    .error { error := .invalidArgument }
  else
    .ok ()

-- ------------------------------------------------------------------
-- The DbInner slice this layer consumes
-- ------------------------------------------------------------------

/-- The DbInner services the tree operations consume, as
injected function values (the buffer pool's WAL-hook pattern):
the chain layer's slice (`ChainDb`, through which the pool is
also reached), the single-page allocator, the root pointer
under its latch, the operation-epoch ticket scope, the
quarantine bookkeeping of 05 section 5.3, and the closed flag.
The C++ class holds a `DbInner&`; DbInner lands in Phase 9 and
will supply this record from its own state — the allocator is
`DbInner::allocate_page`, the root pair its `root_page_id` /
`swap_root_page_id`, the ticket scope its `begin_op_ticket`
(the RAII ticket becomes a scope combinator: every public tree
operation runs its whole body inside it, and operations nest
freely, as the C++ tickets do — with the raw begin/end pair
beside it for the one holder that outlives a call, the scan
stream), the quarantine pair its
`op_tickets_issued` / `note_page_quarantined`. -/
structure TreeDb where
  /-- The chain layer's DbInner slice; the tree's
  `OverflowChains` is built over it, and the buffer pool is
  `chainDb.pool` (the C++ `DbInner::pool` member). -/
  chainDb : ChainDb
  /-- `DbInner::allocate_page`: the lowest Free page the FSM
  knows about first, else the freshly extended range's next
  PageID. The caller formats the page itself via
  `BufferPool.newPage`. -/
  allocatePage : IO (Result PageId)
  /-- `DbInner::root_page_id`: the in-memory root PageID,
  copied out under the root latch's shared lock. -/
  rootPageId : IO PageId
  /-- `DbInner::swap_root_page_id`: under the root latch's
  exclusive lock, if the current root is still `expected`,
  swap it to the new root and rewrite the meta page; `ok
  false` when the root had already changed (the prepared root
  page is then unreachable, exactly as 03 section 5
  prescribes). -/
  swapRootPageId : PageId → PageId → IO (Result Bool)
  /-- `DbInner::begin_op_ticket` as a scope: the ticket is
  taken before the wrapped operation runs and returned on
  every exit path (design-mvcc/05 section 5.3). -/
  withOpTicket : {α : Type} → IO α → IO α
  /-- `DbInner::begin_op_ticket` in its raw begin/end form:
  takes the numbered ticket a LONG-LIVED operation holds
  across calls. The one such holder is the scan stream of
  design-mvcc/08 section 5.1, whose version-batch walk is
  spread over its whole life, so the scope combinator above
  cannot express it; the returned number is the ticket's
  identity, and `endOpTicket` returns it. Phase 9's DbInner
  implements the scope over this same pair. -/
  beginOpTicket : IO UInt64
  /-- Returns a ticket taken by `beginOpTicket` (the C++
  `OpTicket`'s destructor, and its assignment from a
  default ticket). -/
  endOpTicket : UInt64 → IO Unit
  /-- `DbInner::op_tickets_issued`: the epoch counter's
  current value — the release point a batch copy records for
  the old batch's pages. -/
  opTicketsIssued : IO UInt64
  /-- `DbInner::note_page_quarantined`: records a page as
  quarantined with the given release point (05 section 5.3). -/
  notePageQuarantined : PageId → UInt64 → IO Unit
  /-- `DbInner::is_closed`. -/
  isClosed : IO Bool

/-- The B-link tree (C++ `Tree`): a thin handle over the
`TreeDb` services plus the one `OverflowChains` instance this
tree's cells reference — exposed (as the C++ exposes it)
because the transaction layer and the version store create,
read and free chains through the same instance. -/
structure Tree where
  db : TreeDb
  chains : OverflowChains

namespace Tree

/-- Builds the tree over a `TreeDb` slice, constructing its
`OverflowChains` over the same slice's `ChainDb` (the C++
constructor's `chains_(inner)`). -/
def new (db : TreeDb) : Tree := { db, chains := ⟨db.chainDb⟩ }

/-- One version of a key, copied out of its leaf: the value
bytes stored in the cell (the whole value when
`valueChainHead` is 0, empty when the value lives in its
overflow chain), the value's total length and chain head, and
the creator/deleter IDs the visibility rules resolve through
the status table. C++ `Tree::VersionInfo`. -/
structure VersionInfo where
  value : ByteArray := ByteArray.empty
  valueLength : UInt64 := 0
  valueChainHead : PageId := 0
  creator : TxId := 0
  deleter : TxId := 0
  /-- The spill-batch link of 01 section 3.4, copied from the
  cell: meaningful only on the LAST `VersionInfo` of an in-leaf
  segment (the group's oldest cell), where it names the newest
  spill batch; 0 elsewhere and when the group has never
  spilled. The version store continues an undecided visibility
  walk from it. -/
  versionChainHead : PageId := 0
  deriving DecidableEq, Inhabited

namespace VersionInfo

/-- The version's value representation in owned form. -/
def valueData (v : VersionInfo) : ValueData :=
  { stored := v.value, totalLength := v.valueLength,
    chainHead := v.valueChainHead }

end VersionInfo

/-- Visits the version chain of a key (newest first) under the
leaf's read latch: the chain is copied out and handed to the
visitor while the latch is held, which is the evaluation point
design-mvcc/01 section 5.1 prescribes. An absent key visits an
empty chain. C++ `Tree::ChainVisitor`. -/
abbrev ChainVisitor := Array VersionInfo → IO Unit

/-- The chain-walking range scan's visitor: called once per key
with the key and its whole version chain (newest first), under
the leaf's read latch, in ascending key order; returns `false`
to stop the scan early. C++ `Tree::ScanChainsVisitor` (the key
is a byte string, as everywhere in the port). -/
abbrev ScanChainsVisitor :=
  ByteArray → Array VersionInfo → IO Bool

/-- The chain head's state, read under the leaf's read latch:
whether a chain exists, its head's creator/deleter, the head's
value representation (stored bytes plus chain head — the caller
materialises through the tree's chains when it needs the
bytes), and the key's own descriptor fields (total length,
chain head, stored prefix), which the insert path needs to
reuse the key's existing chain for a new version and to convert
an inline head (design-mvcc/06 sections 3.2 and 3.4). C++
`Tree::HeadState`. -/
structure HeadState where
  «exists» : Bool := false
  creator : TxId := 0
  deleter : TxId := 0
  value : Option ValueData := none
  keyLength : UInt64 := 0
  keyChainHead : PageId := 0
  keyStored : ByteArray := ByteArray.empty
  deriving DecidableEq, Inhabited

/-- The outcome of `unlinkEmptyLeaf`: whether the splice
happened, and the overflow chain heads the splice orphaned —
the erased separator's key chain, and the unlinked leaf's
high-key chain WHEN NO PREDECESSOR ADOPTED IT (a predecessor
takes over the leaf's high key and its chain with its extended
range; only the tree's leftmost leaf leaves its high-key chain
behind). The caller (vacuum) frees the orphans only after the
splice's records are logged, per 06 section 5.4's
reference-removal-first order; the tree itself frees nothing
here. C++ `Tree::UnlinkResult`. -/
structure UnlinkResult where
  unlinked : Bool := false
  separatorChainHead : PageId := kNoPage
  highKeyChainHead : PageId := kNoPage
  deriving DecidableEq, Inhabited

/-- A leaf cell as owned data, used by the split machinery
(C++ `Tree::LeafData`): the stored key/value bytes, their
total lengths, the chain heads, and the creator/deleter IDs —
the cell's full format state (design-mvcc/06 section 3.1). -/
structure LeafData where
  key : ByteArray := ByteArray.empty
  value : ByteArray := ByteArray.empty
  keyLength : UInt64 := 0
  valueLength : UInt64 := 0
  keyChainHead : PageId := 0
  valueChainHead : PageId := 0
  creator : TxId := 0
  deleter : TxId := 0
  /-- The group's spill-batch link (01 section 3.4): only the
  group's oldest cell's value is meaningful, and the split
  machinery carries it with the cell, so the link follows the
  segment wherever a split lands it. -/
  versionChainHead : PageId := 0
  deriving DecidableEq, Inhabited

/-- A separator cell as owned data (design-mvcc/06 section
4.2): the stored separator bytes, the separator string's total
length, its chain head, and the child it routes to. C++
`Tree::SepData`. -/
structure SepData where
  key : ByteArray := ByteArray.empty
  keyLength : UInt64 := 0
  keyChainHead : PageId := 0
  child : PageId := 0
  deriving DecidableEq, Inhabited

namespace SepData

/-- The separator as a key descriptor. -/
def descriptor (s : SepData) : KeyDescriptor :=
  { stored := s.key, totalLength := s.keyLength,
    chainHead := s.keyChainHead }

end SepData

-- ------------------------------------------------------------------
-- Byte-string helpers (tree.cpp, file-local). Keys are compared
-- as raw byte strings (02 section 4): lexicographic over
-- unsigned bytes.
-- ------------------------------------------------------------------

/-- `memcmp` ordering over two byte strings: the first
differing byte decides (as unsigned bytes), then the shorter
string sorts first. The C++ `compare_bytes`. -/
private def compareBytes (a b : ByteArray) : Int := Id.run do
  let n := min a.size b.size
  for i in [0:n] do
    if a[i]! != b[i]! then
      return if a[i]! < b[i]! then -1 else 1
  if a.size < b.size then return -1
  if a.size > b.size then return 1
  return 0

/-- Inserts `x` at position `i` of the array (the C++
`std::vector::insert` the split and posting code uses). -/
private def insertAt (arr : Array α) (i : Nat) (x : α) : Array α :=
  (arr.extract 0 i).push x ++ arr.extract i arr.size

-- ------------------------------------------------------------------
-- Page reading helpers (call with the page's guard held). Every
-- key comparison goes through the overflow module's descriptor
-- primitive (design-mvcc/06 section 4.4), so these helpers can
-- fail (a chain walk can hit a damaged page) and return Result
-- values.
-- ------------------------------------------------------------------

/-- The descriptor a leaf cell's key fields form. -/
private def leafKeyDescriptor (cell : TreePage.LeafCell) :
    KeyDescriptor :=
  { stored := cell.key, totalLength := cell.keyLength,
    chainHead := cell.keyChainHead }

/-- Descriptor identity: same total length, same chain head,
same stored bytes. Two cells carry the same key iff their
descriptors are identical — a chain head names one key's one
chain (design-mvcc/06 section 3.2), and a complete descriptor
is its string. Chain runs inside a leaf are recognised by
identity, which never walks a chain; only the search that
lands on the run pays for full comparisons. -/
private def sameKeyDescriptor (a b : KeyDescriptor) : Bool :=
  a.totalLength == b.totalLength && a.chainHead == b.chainHead &&
    a.stored == b.stored

/-- First slot whose cell key is >= `key` (binary search over
slots, comparing full keys through the descriptor primitive). -/
private def leafLowerBound (chains : OverflowChains)
    (img : ByteArray) (key : ByteArray) : IO (Result Nat) := do
  let mut lo := 0
  let mut hi := TreePage.cellCount img
  while lo < hi do
    let mid := lo + (hi - lo) / 2
    match ← chains.compareBytes
        (leafKeyDescriptor (TreePage.leafCell img mid)) key with
    | .error e => return .error e
    | .ok cmp =>
      if cmp < 0 then lo := mid + 1 else hi := mid
  return .ok lo

/-- The child to descend to for `key` (03 section 3): the first
separator strictly greater than `key` selects the child stored
in the slot just before it; slot 0's pseudo-cell covers "before
the first separator". With no key (scan from the beginning) it
is always the leftmost child. Separator comparisons are
full-string comparisons through the descriptor primitive
(design-mvcc/06 section 4.4): a separator is a shortened
prefix, so the stored bytes alone cannot decide routing when
the target shares the prefix. -/
private def childForKey (chains : OverflowChains)
    (img : ByteArray) (key : ByteArray) (hasKey : Bool) :
    IO (Result PageId) := do
  let count := TreePage.cellCount img
  if !hasKey then
    return .ok (TreePage.internalCell img 0).child
  let mut lo := 1
  let mut hi := count
  while lo < hi do
    let mid := lo + (hi - lo) / 2
    match ← chains.compareBytes
        (TreePage.internalCell img mid).descriptor key with
    | .error e => return .error e
    | .ok cmp =>
      if cmp <= 0 then lo := mid + 1 else hi := mid
  return .ok (TreePage.internalCell img (lo - 1)).child

/-- All of a leaf page's cells as owned data, in slot order. -/
private def readLeafCells (img : ByteArray) :
    Array LeafData := Id.run do
  let mut cells : Array LeafData := #[]
  for i in [0:TreePage.cellCount img] do
    let cell := TreePage.leafCell img i
    cells := cells.push
      { key := cell.key, value := cell.value,
        keyLength := cell.keyLength,
        valueLength := cell.valueLength,
        keyChainHead := cell.keyChainHead,
        valueChainHead := cell.valueChainHead,
        creator := cell.creator, deleter := cell.deleter,
        versionChainHead := cell.versionChainHead }
  return cells

/-- The page-layer write form of a `LeafData`. -/
private def pageCellOf (cell : LeafData) : TreePage.LeafCellData :=
  { key := cell.key, value := cell.value,
    keyLength := cell.keyLength, valueLength := cell.valueLength,
    keyChainHead := cell.keyChainHead,
    valueChainHead := cell.valueChainHead,
    creator := cell.creator, deleter := cell.deleter,
    versionChainHead := cell.versionChainHead }

/-- The slot range [begin, stop) of `key`'s version chain in
`img` (design-mvcc/01 section 3.1: all versions of a key are
consecutive slots, newest first). `begin` is the lower-bound
slot — the chain head's position, and the position a new head
inserts at; the chain is empty when begin == stop. The run past
begin is recognised by descriptor identity (see
`sameKeyDescriptor`), after one full comparison confirms the
lower-bound slot really holds `key`. -/
private def chainRange (chains : OverflowChains)
    (img : ByteArray) (key : ByteArray) :
    IO (Result (Nat × Nat)) := do
  match ← leafLowerBound chains img key with
  | .error e => return .error e
  | .ok begin =>
    let mut stop := begin
    if stop < TreePage.cellCount img then
      let head := leafKeyDescriptor (TreePage.leafCell img stop)
      match ← chains.compareBytes head key with
      | .error e => return .error e
      | .ok cmp =>
        if cmp == 0 then
          stop := stop + 1
          while stop < TreePage.cellCount img &&
              sameKeyDescriptor
                (leafKeyDescriptor (TreePage.leafCell img stop))
                head do
            stop := stop + 1
    return .ok (begin, stop)

/-- The chain's cells in slots [begin, stop), newest first, as
owned version records. -/
private def readChainCells (img : ByteArray) (begin stop : Nat) :
    Array VersionInfo := Id.run do
  let mut chain : Array VersionInfo := #[]
  for i in [begin:stop] do
    let cell := TreePage.leafCell img i
    chain := chain.push
      { value := cell.value, valueLength := cell.valueLength,
        valueChainHead := cell.valueChainHead,
        creator := cell.creator, deleter := cell.deleter,
        versionChainHead := cell.versionChainHead }
  return chain

/-- A page's separator cells (slots 1..) as owned data. -/
private def readSeparators (img : ByteArray) :
    Array SepData := Id.run do
  let mut seps : Array SepData := #[]
  for i in [1:TreePage.cellCount img] do
    let cell := TreePage.internalCell img i
    seps := seps.push
      { key := cell.key, keyLength := cell.keyLength,
        keyChainHead := cell.keyChainHead, child := cell.child }
  return seps

/-- The descriptor a `LeafData`'s key fields form. -/
private def descriptorOf (cell : LeafData) : KeyDescriptor :=
  { stored := cell.key, totalLength := cell.keyLength,
    chainHead := cell.keyChainHead }

-- ------------------------------------------------------------------
-- Split-point choice.
--
-- 03 section 5 splits the merged sequence at the midpoint by
-- count. A page, however, has a byte budget that also depends
-- on the high key the page will carry, and cell sizes vary, so
-- the count midpoint is adjusted to the nearest position (by
-- count) at which both halves actually fit their pages.
-- Separator and high-key charges use STORED sizes
-- (design-mvcc/06 sections 4.2 and 4.3): a derived separator
-- stores at most kKeyPrefixBytes however long the keys it
-- separates are, which is what makes a two-way split position
-- essentially always findable now. NOTES (design-silent): if
-- no two-way position fits, the split falls back to
-- partitioning the sequence into a chain of three or more
-- pages (see partitionLeaf / partitionInternal below). A
-- partition always exists for leaves: a split may never divide
-- one key's in-leaf segment (01 section 3.1), but the spill
-- budget of 01 section 3.4 bounds every segment to the low
-- mark plus one maximum cell — strictly below a leaf's minimum
-- content capacity — so every group fits a leaf alone and the
-- partition search cannot fail. (A single cell always fits: 06
-- section 3.1.)
-- ------------------------------------------------------------------

private def leafCellTotalData (cell : LeafData) : Nat :=
  kSlotSize + kLeafCellOverhead + cell.key.size + cell.value.size

/-- The same accounting for a cell read straight off a page
(the spill rule of 01 section 3.4 counts a group exactly as
the fit accounting does: slot + fixed part + stored key +
stored value). -/
private def leafCellTotalCell (cell : TreePage.LeafCell) : Nat :=
  kSlotSize + kLeafCellOverhead + cell.key.size + cell.value.size

private def leafHalfFits (cells : Array LeafData)
    (begin stop : Nat) (highKeyStoredLen : Nat) : Bool := Id.run do
  let mut used := kHeaderSize + highKeyStoredLen
  for i in [begin:stop] do
    used := used + leafCellTotalData cells[i]!
  decide (used <= kPageSize)

/-- The stored size a page's high key is charged when it
becomes the derived separator between cells[p - 1] and
cells[p]: the separator is a prefix of cells[p]'s key
(design-mvcc/06 section 4.3), so its stored size is at most the
stored size of that key's descriptor — and never more than
kKeyPrefixBytes, however the key is stored. -/
private def derivedSeparatorStored (rightFirst : LeafData) : Nat :=
  min rightFirst.keyLength.toNat kKeyPrefixBytes

/-- Split position p: left = cells[0, p), right = cells[p,
size). The left page's high key becomes the separator derived
at the boundary; the right page keeps the old high key. A
position inside a version chain (cells[p - 1] and cells[p]
denoting the same key) is never a candidate (design-mvcc/01
section 3.1: a key's versions move between pages only as a
whole group). -/
private def chooseLeafSplit (cells : Array LeafData)
    (oldHighStoredLen : Nat) : Option Nat := Id.run do
  let m := cells.size
  let mut best : Option Nat := none
  let mut bestDist := 0
  for p in [1:m] do
    if sameKeyDescriptor (descriptorOf cells[p - 1]!)
        (descriptorOf cells[p]!) then
      continue  -- inside a chain
    if !leafHalfFits cells 0 p
        (derivedSeparatorStored cells[p]!) then
      continue
    if !leafHalfFits cells p m oldHighStoredLen then
      continue
    let dist := if 2 * p >= m then 2 * p - m else m - 2 * p
    if best.isNone || dist < bestDist then
      best := some p
      bestDist := dist
  return best

private def sepCellTotal (sep : SepData) : Nat :=
  kSlotSize + kInternalCellOverhead + sep.key.size

private def internalHalfFits (seps : Array SepData)
    (begin stop : Nat) (highKeyStoredLen : Nat) : Bool := Id.run do
  -- kSlotSize + kInternalCellOverhead is the slot-0 pseudo-cell
  -- (its slot and its content), matching TreePage's accounting.
  let mut used := kHeaderSize + highKeyStoredLen + kSlotSize +
    kInternalCellOverhead
  for i in [begin:stop] do
    used := used + sepCellTotal seps[i]!
  decide (used <= kPageSize)

/-- Midpoint index `mid`: seps[mid] moves up (it is dropped
from both halves); left = seps[0, mid) under a high key
denoting seps[mid]'s string, right = seps(mid, size) under the
old high key, with seps[mid].child as the right page's
leftmost child. -/
private def chooseInternalSplit (seps : Array SepData)
    (oldHighStoredLen : Nat) : Option Nat := Id.run do
  let m := seps.size
  let mut best : Option Nat := none
  let mut bestDist := 0
  for mid in [0:m] do
    if !internalHalfFits seps 0 mid seps[mid]!.key.size then
      continue
    if !internalHalfFits seps (mid + 1) m oldHighStoredLen then
      continue
    let dist := if 2 * mid >= m then 2 * mid - m else m - 2 * mid
    if best.isNone || dist < bestDist then
      best := some mid
      bestDist := dist
  return best

-- ------------------------------------------------------------------
-- Multi-page split fallback. Rarely, no two-way split position
-- fits (a page can hold version cells that cannot be separated
-- into two pages once the high keys they would carry are
-- accounted for). The merged sequence is then partitioned into
-- a chain of pages by a right-to-left feasibility DP whose
-- reconstruction greedily takes the longest feasible group at
-- each step; that greedy choice is not guaranteed to use the
-- fewest pages. Group [begin, stop) carries the separator
-- derived at its right boundary (or the old high key for the
-- last group). Returns the group start indices, beginning with
-- 0 and ending with the sequence length, or none if no
-- partition exists at all.
-- ------------------------------------------------------------------

private def partitionLeaf (cells : Array LeafData)
    (oldHighStoredLen : Nat) : Option (Array Nat) := Id.run do
  let m := cells.size
  let mut prefixSums : Array Nat := #[0]
  for i in [0:m] do
    prefixSums := prefixSums.push (prefixSums[i]! + leafCellTotalData cells[i]!)
  let groupFits : Nat → Nat → Bool := fun begin stop =>
    -- A group boundary must fall on a chain boundary
    -- (design-mvcc/01 section 3.1), as in chooseLeafSplit.
    if stop < m && sameKeyDescriptor (descriptorOf cells[stop - 1]!)
        (descriptorOf cells[stop]!) then
      false
    else
      let hk := if stop < m then derivedSeparatorStored cells[stop]!
                else oldHighStoredLen
      kHeaderSize + hk + (prefixSums[stop]! - prefixSums[begin]!) <= kPageSize
  let mut feasible : Array Bool := Array.replicate (m + 1) false
  feasible := feasible.set! m true
  for i in [0:m] do
    let s := m - 1 - i
    let mut f := false
    for stop in [s + 1:m + 1] do
      if groupFits s stop && feasible[stop]! then
        f := true
        break
    feasible := feasible.set! s f
  if !feasible[0]! then return none
  let mut starts : Array Nat := #[0]
  let mut i := 0
  while i < m do
    let mut chosen := m
    let mut e := m
    while e > i do
      if groupFits i e && feasible[e]! then
        chosen := e
        break
      e := e - 1
    starts := starts.push chosen
    i := chosen
  return some starts

/-- The same partition for internal nodes, in separator space:
a group is a run of separators kept together; the separator
after a group (its cut) moves up instead of being kept.
Returns group start indices with a final sentinel of
seps.size + 1: group g holds seps[starts[g], starts[g + 1] -
1), the cut separator between groups g and g + 1 is
seps[starts[g + 1] - 1], and group g + 1's leftmost child is
that separator's child. -/
private def partitionInternal (seps : Array SepData)
    (oldHighStoredLen : Nat) : Option (Array Nat) := Id.run do
  let m := seps.size
  let mut prefixSums : Array Nat := #[0]
  for i in [0:m] do
    prefixSums := prefixSums.push (prefixSums[i]! + sepCellTotal seps[i]!)
  let groupFits : Nat → Nat → Bool := fun begin stop =>
    -- Group holds seps[begin, stop); `stop` is the cut index (or
    -- m). Its high key denotes the cut separator's string (or
    -- the old high key), charged at that descriptor's stored
    -- size.
    let hk := if stop < m then seps[stop]!.key.size
              else oldHighStoredLen
    kHeaderSize + hk + kSlotSize + kInternalCellOverhead +
      (prefixSums[stop]! - prefixSums[begin]!) <= kPageSize
  -- feasible[s]: seps[s, m) can be partitioned; the group
  -- starting at s ends at a cut e (seps[e] moves up) and
  -- continues at e + 1.
  let mut feasible : Array Bool := Array.replicate (m + 1) false
  feasible := feasible.set! m true
  for i in [0:m] do
    let s := m - 1 - i
    let mut f := false
    for e in [s:m + 1] do
      if groupFits s e && (e == m || feasible[e + 1]!) then
        f := true
        break
    feasible := feasible.set! s f
  if !feasible[0]! then return none
  let mut starts : Array Nat := #[0]
  let mut s := 0
  while s < m do
    let mut chosen := m
    let mut e := m + 1
    while e > s do
      e := e - 1
      if groupFits s e && (e == m || feasible[e + 1]!) then
        chosen := e
        break
    if chosen == m then
      starts := starts.push (m + 1)  -- sentinel
      s := m
    else
      starts := starts.push (chosen + 1)
      s := chosen + 1
  if starts[starts.size - 1]! != m + 1 then
    starts := starts.push (m + 1)
  return some starts

/-- The before-image of a page the caller is about to modify,
copied out under its write latch (design-mvcc/03 section 2.3's
capture mechanism): after the modification the tree hands the
snapshot and the live guard to the PageChangeSink, which diffs
the two images into the WAL record's spans. A guard's `bytes`
is already an owned copy in this port, so the snapshot is the
image read. -/
private def snapshotOf (guard : PageGuard) : IO PageImage :=
  guard.bytes

-- ------------------------------------------------------------------
-- Descent (03 section 3)
-- ------------------------------------------------------------------

/-- The common descent of 03 section 3, generalized: it stops
at the first page whose level is `stopLevel` (0 = leaf) after
the move-right rule has settled, coupled throughout, with the
final page latched in `leafMode` (reached shared, then
re-fetched exclusively if `leafMode` asks for it, re-checking
the high key). Ancestors are always latched shared. The C++
loop's `parent` guard — the page we came from, held while the
next page is being fetched and released once it is latched —
is the recursion's `parent` parameter; releasing it is the
C++'s `parent = PageGuard{}` at the top of each iteration. -/
private partial def locateLoop (t : Tree) (key : ByteArray)
    (hasKey : Bool) (stopLevel : UInt16) (leafMode : LatchMode)
    (pageId : PageId) (parent : Option PageGuard)
    (mode : LatchMode) : IO (Result PageGuard) := do
  match ← t.db.chainDb.pool.fetch pageId mode with
  | .error e =>
    match parent with
    | some p => p.release
    | none => pure ()
    return .error e
  | .ok page =>
    -- The child is latched: release the parent.
    match parent with
    | some p => p.release
    | none => pure ()
    let view ← page.bytes
    if TreePage.level view < stopLevel then
      -- The tree is shorter than the level the caller asked
      -- for: structural corruption (cannot occur through the
      -- tree's own operations).
      page.release
      return .error { error := .corrupt }
    if hasKey && TreePage.highKeyTotalLength view != 0 then
      -- The move-right rule, decided on the FULL high key
      -- (design-mvcc/06 section 4.4): the stored prefix alone
      -- cannot decide when the target shares it.
      match ← t.chains.compareBytes
          (TreePage.highKeyDescriptor view) key with
      | .error e =>
        page.release
        return .error e
      | .ok cmp =>
        if cmp <= 0 then  -- key >= high key: move right
          return ← locateLoop t key hasKey stopLevel leafMode
            (TreePage.rightLink view) (some page) mode
    if TreePage.level view == stopLevel then
      if mode == leafMode then
        return .ok page
      -- The target page was reached shared but the caller needs
      -- it exclusively: release and re-fetch the same page in
      -- write mode, then loop to re-check the high key — a
      -- split may have moved the key's range right while the
      -- page was unlatched.
      page.release
      return ← locateLoop t key hasKey stopLevel leafMode pageId
        none leafMode
    match ← childForKey t.chains view key hasKey with
    | .error e =>
      page.release
      return .error e
    | .ok child =>
      return ← locateLoop t key hasKey stopLevel leafMode child
        (some page) mode

private def locate (t : Tree) (key : ByteArray) (hasKey : Bool)
    (stopLevel : UInt16) (leafMode : LatchMode) :
    IO (Result PageGuard) := do
  let root ← t.db.rootPageId  -- root latch: copy + release
  locateLoop t key hasKey stopLevel leafMode root none .read

-- ------------------------------------------------------------------
-- Chain reads (03 section 4, design-mvcc/01 section 5.1)
-- ------------------------------------------------------------------

/-- Visits the version chain of `key` (newest first) under the
leaf's read latch: the chain is copied out and handed to
`visit` while the latch is held, which is the evaluation point
design-mvcc/01 section 5.1 prescribes. An absent key visits an
empty chain. -/
def visitChain (t : Tree) (key : ByteArray)
    (visit : ChainVisitor) : IO (Result Unit) :=
  -- Every public tree operation holds an operation-epoch ticket
  -- for its whole duration (design-mvcc/05 section 5.3): while
  -- any ticket taken before a vacuum splice is outstanding, the
  -- spliced-out page stays Quarantined and its PageID cannot be
  -- reused under this operation's feet. Operations nest freely
  -- (scanLatest over scanChains simply holds two).
  t.db.withOpTicket do
    match validateKeyArg key false with
    | .error e => return .error e
    | .ok () => pure ()
    if ← t.db.isClosed then
      return .error { error := .dbClosed }
    match ← locate t key true 0 .read with
    | .error e => return .error e
    | .ok guard =>
      let view ← guard.bytes
      match ← chainRange t.chains view key with
      | .error e =>
        guard.release
        return .error e
      | .ok (begin, stop) =>
        -- The evaluation point of 01 section 5.1: the chain is
        -- copied out and evaluated while the read latch is held.
        visit (readChainCells view begin stop)
        guard.release
        return .ok ()

/-- The chain head's state, read under the leaf's read latch.
The transaction layer reads this under the key's exclusive
lock, which makes the head stable for it (design-mvcc/01
section 5.3): it decides the write-set entry from the answer,
then applies the matching writer primitive. -/
def headState (t : Tree) (key : ByteArray) :
    IO (Result HeadState) :=
  t.db.withOpTicket do
    match validateKeyArg key false with
    | .error e => return .error e
    | .ok () => pure ()
    if ← t.db.isClosed then
      return .error { error := .dbClosed }
    match ← locate t key true 0 .read with
    | .error e => return .error e
    | .ok guard =>
      let view ← guard.bytes
      match ← chainRange t.chains view key with
      | .error e =>
        guard.release
        return .error e
      | .ok (begin, stop) =>
        let mut out : HeadState := {}
        if begin < stop then
          let head := TreePage.leafCell view begin
          out :=
            { «exists» := true, creator := head.creator,
              deleter := head.deleter,
              value := some
                { stored := head.value,
                  totalLength := head.valueLength,
                  chainHead := head.valueChainHead },
              keyLength := head.keyLength,
              keyChainHead := head.keyChainHead,
              keyStored := head.key }
        guard.release
        return .ok out

-- ------------------------------------------------------------------
-- Version spill and batch compensation (design-mvcc/01
-- section 3.4)
-- ------------------------------------------------------------------

/-- The spill of 01 section 3.4, evaluated by `insertVersion`
and `rewriteVersionValue` on the write-latched leaf `guard`
BEFORE their own change: when the group of slots [begin, stop)
— plus the pending change of `growth` bytes (the incoming
cell's total for an insert; the target cell's size delta for a
rewrite) — would exceed the high mark, the group's oldest
versions move into one new batch until the group is at most
the low mark or nothing spillable remains. `protectedSlot` is
the one slot that may never spill (a rewrite's head: `begin`
for a rewrite, `stop` — no slot — for an insert, whose incoming
cell becomes the head). The batch is published through `sink`
before the leaf is touched (the chain-staging rule); the leaf
change itself is NOT reported here — it rides the caller's own
data-page report, whose before-image predates the spill. The
result's first component names the first slot still in the
leaf: slots [result, stop) were moved, and the leaf's cells
have shifted accordingly (the caller re-derives positions);
the second is the new batch's head, 0 when no spill happened.
An insert whose spill emptied the segment (first component ==
begin) needs the batch head, because no cell remains to hold
the link and the incoming cell must carry it instead. A write
failure frees the partial batch and fails the whole operation:
no spill has happened. -/
private def spillGroupIfNeeded (t : Tree) (guard : PageGuard)
    (begin stop protectedSlot : Nat) (growth : Int)
    (sink : PageChangeSink) : IO (Result (Nat × PageId)) := do
  let img ← guard.bytes
  let mut groupBytes : Nat := 0
  for i in [begin:stop] do
    groupBytes := groupBytes +
      leafCellTotalCell (TreePage.leafCell img i)
  if (groupBytes : Int) + growth <= (kVersionSpillHighBytes : Int) then
    return .ok (stop, 0)  -- the pending change fits: no spill
  -- Choose the spill suffix: the group's oldest versions,
  -- taken from the tail until the group is at most the low
  -- mark or nothing spillable remains. The protected slot (a
  -- rewrite's head) is never taken; for an insert the caller
  -- passes `stop`, which no suffix slot equals.
  let mut s := stop
  let mut remaining := groupBytes
  while remaining > kVersionSpillLowBytes && s > begin &&
      s - 1 != protectedSlot do
    s := s - 1
    remaining := remaining -
      leafCellTotalCell (TreePage.leafCell img s)
  if s == stop then
    return .ok (stop, 0)  -- nothing spillable: the change proceeds
  -- Build the batch from the suffix's cells, in their chain
  -- order (newest first), each cell becoming one record with
  -- its content untouched — creator, deleter and value
  -- representation carry over verbatim (01 section 9,
  -- invariant 7).
  let mut records : Array VersionRecord := #[]
  for i in [s:stop] do
    let cell := TreePage.leafCell img i
    records := records.push
      { creator := cell.creator, deleter := cell.deleter,
        value :=
          { stored := cell.value,
            totalLength := cell.valueLength,
            chainHead := cell.valueChainHead } }
  let previous := (TreePage.leafCell img (stop - 1)).versionChainHead
  let wr ← t.chains.writeBatch sink.pageCreated records previous
  match wr.result with
  | .error e =>
    -- A write failure partway: the partial batch was never
    -- referenced by any record, so it is freed like a partial
    -- value chain (06 section 5.3) and the whole operation
    -- fails with the original error — no spill has happened.
    match wr.headOut with
    | some h => let _ ← t.chains.freeChain h
    | none => pure ()
    return .error e
  | .ok batchHead =>
    -- The batch is published; only now does the leaf change:
    -- the spilled cells leave, and the group's new oldest cell
    -- takes the batch link. The caller reports the leaf change
    -- with its own data record (the before-image predates the
    -- spill), so the physiological diff covers spill and
    -- operation together.
    let mut img := img
    for _ in [s:stop] do
      img := TreePage.eraseCell img s  -- each erase shifts the
                                      -- next suffix cell into s
    if s > begin then
      img := TreePage.setLeafVersionChainHead img (s - 1) batchHead
    -- When s == begin every existing version spilled: no cell
    -- remains to hold the link, and the caller — an insert, the
    -- only operation that can empty the segment — sets it on
    -- the incoming cell instead, from the returned batch head.
    guard.setBytes img
    return .ok (s, batchHead)

/-- The batch copy of 01 section 3.4, shared by the three
compensation primitives: the target version sits in the batch
`batchHead`, whose inbound link is held either by the leaf
guard's group tail cell at `leafTailSlot` (when `inboundBatch`
is 0) or by the first page of the newer batch `inboundBatch`.
`apply` transforms the batch's records into the copy's records
and reports whether the target was there (the C++
`BatchTransform`'s `found` out-parameter is the result's
second component). The copy is published by PageImage through
`sink`; the inbound link is switched by a system PageRewrite
(the sink's `pageRewrite` — of the leaf guard, whose tail
field is set first, or of the inbound batch's first page,
fetched and latched here); and the old batch's pages are
quarantined through the operation epoch (05 section 5.3). An
emptied copy is not written at all: the inbound link takes the
old batch's previous-batch value instead. Returns `false` when
no record of the batch matches — the target is not in this
batch after all. The leaf guard is NOT consumed. -/
private def batchCopyCompensate (t : Tree) (leafGuard : PageGuard)
    (leafTailSlot : Nat) (inboundBatch batchHead : PageId)
    (apply : Array VersionRecord → Array VersionRecord × Bool)
    (sink : PageChangeSink) : IO (Result Bool) := do
  match ← t.chains.readBatch batchHead with
  | .error e => return .error e
  | .ok batch =>
    let (copy, found) := apply batch.records
    if !found then return .ok false
    -- Publish the copy before any record names it (the
    -- chain-staging rule). An emptied copy is not written: the
    -- inbound link takes the old batch's previous-batch value,
    -- unlinking the batch altogether.
    let mut newLink := batch.previousBatchHead
    if !copy.isEmpty then
      let wr ← t.chains.writeBatch sink.pageCreated copy
        batch.previousBatchHead
      match wr.result with
      | .error e =>
        match wr.headOut with
        | some h => let _ ← t.chains.freeChain h
        | none => pure ()
        return .error e
      | .ok head => newLink := head
    -- Switch the inbound link by a system PageRewrite of the
    -- page that holds it (03 section 2.6): the leaf's tail
    -- field, or the newer batch's previous-batch field. No FPI
    -- precedes a PageRewrite — it is a post-image (06 section
    -- 5.1) — and the sink's report is what makes the caller
    -- close this nested top action with its dummy CLR.
    if inboundBatch == 0 then
      let img ← leafGuard.bytes
      leafGuard.setBytes
        (TreePage.setLeafVersionChainHead img leafTailSlot newLink)
      match ← sink.pageRewrite leafGuard with
      | .error e => return .error e
      | .ok () => pure ()
    else
      match ← t.db.chainDb.pool.fetch inboundBatch .write with
      | .error e => return .error e
      | .ok guard =>
        let img ← guard.bytes
        guard.setBytes (OverflowPage.setPreviousBatchHead img newLink)
        let reported ← sink.pageRewrite guard
        guard.release
        match reported with
        | .error e => return .error e
        | .ok () => pure ()
    -- The old batch leaves the chain. Its pages are NOT freed
    -- here: a reader may be streaming them at this moment,
    -- holding only an operation ticket (01 section 5.2), so
    -- they pass through the operation-epoch quarantine (05
    -- section 5.3) and become reusable only once every ticket
    -- taken before this moment has returned.
    let releaseAfter ← t.db.opTicketsIssued
    for pageId in batch.pages do
      t.db.notePageQuarantined pageId releaseAfter
    return .ok true

/-- Searches the batch list behind the group whose tail cell
(at `tailSlot` in the leaf image `view`) carries the version
chain head, newest batch first, for a record `pred` accepts,
and compensates it by batch copy (see `batchCopyCompensate`).
Returns `true` when a record was compensated, `false` when no
batch record matches. The leaf guard is NOT consumed. -/
private def compensateInBatches (t : Tree) (leafGuard : PageGuard)
    (view : ByteArray) (tailSlot : Nat)
    (pred : VersionRecord → Bool)
    (apply : Array VersionRecord → Array VersionRecord × Bool)
    (sink : PageChangeSink) : IO (Result Bool) := do
  let mut head :=
    (TreePage.leafCell view tailSlot).versionChainHead
  let mut inbound : PageId := 0  -- 0: the leaf itself holds the link
  while head != 0 do
    match ← t.chains.readBatch head with
    | .error e => return .error e
    | .ok batch =>
      if batch.records.any pred then
        return ← batchCopyCompensate t leafGuard tailSlot inbound
          head apply sink
      inbound := head
      head := batch.previousBatchHead
  return .ok false

-- ------------------------------------------------------------------
-- Separator derivation (design-mvcc/06 section 4.3)
-- ------------------------------------------------------------------

/-- Derives the separator between the adjacent keys A (the left
page's greatest key) and B (the right page's least key): the
shortest prefix of B that is still greater than A — B's bytes
up to one past the first position where A and B differ
(design-mvcc/06 section 4.3). The result denotes a string S
with A < S <= B. When S is longer than the stored prefix, the
separator gets its own key chain holding S's bytes past the
prefix; the chain is written (and published through `sink`)
before any page is rebuilt, so a failure here leaves the tree
untouched. -/
private def deriveSeparator (t : Tree) (sink : PageChangeSink)
    (leftLast rightFirst : LeafData) : IO (Result SepData) := do
  let a := descriptorOf leftLast
  let b := descriptorOf rightFirst
  match ← t.chains.firstDifference a b with
  | .error e => return .error e
  | .ok diff =>
    let sLen := diff + 1  -- <= b.totalLength
    let storedLen := min sLen kKeyPrefixBytes
    -- B's stored bytes always cover S's stored prefix: they
    -- hold B's first min(total, 64) bytes at least (more when B
    -- is an inline key), and S is a prefix of B.
    let mut sep : SepData :=
      { key := b.stored.extract 0 storedLen,
        keyLength := sLen.toUInt64, keyChainHead := 0, child := 0 }
    if sLen > kKeyPrefixBytes then
      let wr ← t.chains.writeChainCopy sink.pageCreated
        kChainKindKey b kKeyPrefixBytes (sLen - kKeyPrefixBytes)
      match wr.result with
      | .error e => return .error e
      | .ok head => sep := { sep with keyChainHead := head }
    return .ok sep

/-- A second, independently owned representation of the string
`source` denotes, for a split page's high key: the descriptor
a page header carries must own its chain (design-mvcc/06
section 4.2's exactly-one-owner rule), so a chained string is
copied into a fresh chain; an unchained one copies for free.
The C++ wraps the result in a file-local `OwnedDescriptor`
struct; a `KeyDescriptor` here is already owned (its stored
bytes are a `ByteArray` value), so the descriptor itself is
the owned form and this returns one directly. -/
private def copyForHighKey (t : Tree) (sink : PageChangeSink)
    (source : KeyDescriptor) : IO (Result KeyDescriptor) := do
  if source.chainHead == 0 then
    return .ok source
  let wr ← t.chains.writeChainCopy sink.pageCreated kChainKindKey
    source source.stored.size
    (source.totalLength.toNat - source.stored.size)
  match wr.result with
  | .error e => return .error e
  | .ok head => return .ok { source with chainHead := head }

-- ------------------------------------------------------------------
-- Root installation (03 section 5, step 4)
-- ------------------------------------------------------------------

/-- Prepares a new root above `splitPage` and installs it via
the root latch. Returns `ok true` if installed, `ok false` if
the root changed meanwhile (the prepared page is then
unreachable, exactly as 03 section 5 prescribes). -/
private def installRoot (t : Tree) (separator : SepData)
    (newPage splitPage : PageId) (splitLevel : UInt16)
    (sink : PageChangeSink) : IO (Result Bool) := do
  match ← t.db.allocatePage with
  | .error e => return .error e
  | .ok rootId =>
    match ← t.db.chainDb.pool.newPage rootId .write with
    | .error e => return .error e
    | .ok guard =>
      let mut img := TreePage.init .internal (splitLevel + 1) (default : KeyDescriptor)
      let mut bad := false
      match TreePage.setLeftmostChild img splitPage with
      | none => bad := true
      | some img1 =>
        img := img1
        match TreePage.insertInternalCell img 1
            separator.descriptor newPage with
        | none => bad := true
        | some img2 => img := img2
      if bad then
        guard.release
        return .error { error := .corrupt }
      guard.setBytes img
      match ← sink.pageCreated guard with
      | .error e =>
        guard.release
        return .error e
      | .ok () => pure ()
      guard.release  -- the root latch is held only for the swap
      t.db.swapRootPageId splitPage rootId

-- ------------------------------------------------------------------
-- Leaf mutations and split machinery (03 section 5). These are
-- mutually recursive (a split posts a separator, whose posting
-- can split an internal node, whose split posts again), and
-- each consumes its page guard exactly as the C++ by-value
-- `PageGuard` parameters do: the guard is released on every
-- exit, by the function itself or by the split machinery it
-- hands the guard to.
-- ------------------------------------------------------------------

mutual

/-- The leaf mutation the writer primitives share, on an
already write-latched leaf whose before-image `before` was
snapshotted before any modification: places a new cell for
`key` at its chain-head position (the lower-bound slot),
splitting with the merged sequence when it does not fit.
Consumes the guard. -/
partial def insertHere (t : Tree) (guard : PageGuard)
    (before : PageImage) (key : ByteArray) (cell : LeafData)
    (sink : PageChangeSink) : IO (Result Unit) := do
  let img ← guard.bytes
  match ← leafLowerBound t.chains img key with
  | .error e =>
    guard.release
    return .error e
  | .ok pos =>
    match TreePage.insertLeafCell img pos (pageCellOf cell) with
    | some img' =>
      guard.setBytes img'
      let reported ← sink.dataPageChanged guard before
      guard.release
      return reported
    | none =>
      -- Does not fit even after compaction: split with the
      -- merged sequence (the new cell inserted in key order,
      -- at the head of its chain).
      let merged := insertAt (readLeafCells img) pos cell
      splitLeaf t guard merged before sink

/-- The second shared leaf mutation: replaces the value of the
cell at `slot`, in place when the page can hold the result and
by a merged split otherwise. Consumes the guard. -/
partial def rewriteHere (t : Tree) (guard : PageGuard)
    (before : PageImage) (slot : Nat) (value : ValueData)
    (sink : PageChangeSink) : IO (Result Unit) := do
  let img ← guard.bytes
  -- In place if the page holds the result once the old cell is
  -- removed (03 section 5, step 2); otherwise split with the
  -- merged sequence. Sizes are the STORED sizes: a chained
  -- value occupies no cell bytes however long it is
  -- (design-mvcc/06 section 3.1). (The C++ computes the fit in
  -- size_t; on a well-formed page the running total never
  -- underflows, and the Int computation here agrees — a total
  -- that would underflow is damage, and both computations then
  -- take the split path.)
  let old := TreePage.leafCell img slot
  let oldTotal := kLeafCellOverhead + old.key.size + old.value.size
  let newTotal := kLeafCellOverhead + old.key.size + value.stored.size
  let usedAfter : Int := (kHeaderSize : Int) +
    (TreePage.highKeyLength img : Int) +
    (kSlotSize : Int) * (TreePage.cellCount img : Int) +
    (TreePage.liveContentBytes img : Int) - (oldTotal : Int) +
    (newTotal : Int)
  if 0 <= usedAfter && usedAfter <= (kPageSize : Int) then
    let cell : LeafData :=
      { key := old.key, value := value.stored,
        keyLength := old.keyLength,
        valueLength := value.totalLength,
        keyChainHead := old.keyChainHead,
        valueChainHead := value.chainHead,
        creator := old.creator, deleter := old.deleter,
        -- The batch link rides along untouched: when the
        -- rewritten cell is the group's oldest, the segment's
        -- spill history stays linked (01 section 3.4).
        versionChainHead := old.versionChainHead }
    let img1 := TreePage.eraseCell img slot
    match TreePage.insertLeafCell img1 slot (pageCellOf cell) with
    | none =>
      guard.release
      return .error { error := .corrupt }
    | some img2 =>
      guard.setBytes img2
      let reported ← sink.dataPageChanged guard before
      guard.release
      return reported
  else
    let merged := readLeafCells img
    let merged := merged.set! slot
      { merged[slot]! with
        value := value.stored,
        valueLength := value.totalLength,
        valueChainHead := value.chainHead }
    splitLeaf t guard merged before sink

/-- Splits the write-latched leaf `leaf` so that it holds the
merged cell sequence `merged` (its current cells plus the
triggering cell, in key order), then posts the separator.
`leaf` is consumed (both split pages are unlatched before the
posting re-descent begins). `leafBefore` is the leaf's
before-image, snapshotted by the caller before any
modification. -/
partial def splitLeaf (t : Tree) (leaf : PageGuard)
    (merged : Array LeafData) (leafBefore : PageImage)
    (sink : PageChangeSink) : IO (Result Unit) := do
  let view ← leaf.bytes
  let oldHigh := TreePage.highKeyDescriptor view
  let oldRight := TreePage.rightLink view
  let leafId := leaf.pageId
  match chooseLeafSplit merged oldHigh.stored.size with
  | none =>
    -- No two-way split position fits: partition the merged
    -- sequence into a chain of pages instead.
    match partitionLeaf merged oldHigh.stored.size with
    | none =>
      -- No partition exists. By the spill budget's arithmetic
      -- (01 section 3.4) every group fits a leaf alone, so a
      -- partition always exists; reaching here means the page
      -- contents contradict the format — an internal invariant
      -- failure, reported as Corrupt. (Error::BufferFull names
      -- buffer-pool exhaustion only, 06 section 6.1.)
      leaf.release
      return .error { error := .corrupt }
    | some starts =>
      splitLeafChain t leaf merged starts oldHigh oldRight
        leafBefore sink
  | some p =>
    -- The separator and the left page's own high-key
    -- representation are derived (and their chains written)
    -- before any page is rebuilt: a failure leaves the tree
    -- untouched, and the pages below only copy descriptors.
    match ← deriveSeparator t sink merged[p - 1]! merged[p]! with
    | .error e =>
      leaf.release
      return .error e
    | .ok separator =>
      match ← copyForHighKey t sink separator.descriptor with
      | .error e =>
        leaf.release
        return .error e
      | .ok leftHigh =>
        match ← t.db.allocatePage with
        | .error e =>
          leaf.release
          return .error e
        | .ok siblingId =>
          match ← t.db.chainDb.pool.newPage siblingId .write with
          | .error e =>
            leaf.release
            return .error e
          | .ok sibling =>
            -- The right sibling: upper half, the old high key
            -- and right link. (Two pages latched: leaf +
            -- sibling, left to right.)
            let mut simg := TreePage.init .leaf 0 oldHigh
            simg := TreePage.setRightLink simg oldRight
            let mut bad := false
            for i in [p:merged.size] do
              if bad then break
              match TreePage.insertLeafCell simg (i - p)
                  (pageCellOf merged[i]!) with
              | some next => simg := next
              | none => bad := true
            if bad then
              sibling.release
              leaf.release
              return .error { error := .corrupt }
            sibling.setBytes simg
            match ← sink.pageCreated sibling with
            | .error e =>
              sibling.release
              leaf.release
              return .error e
            | .ok () => pure ()
            -- The leaf keeps the lower half; its high key is
            -- the derived separator (its own representation of
            -- it).
            let mut limg := TreePage.init .leaf 0 leftHigh
            limg := TreePage.setRightLink limg siblingId
            let mut bad2 := false
            for i in [0:p] do
              if bad2 then break
              match TreePage.insertLeafCell limg i
                  (pageCellOf merged[i]!) with
              | some next => limg := next
              | none => bad2 := true
            if bad2 then
              sibling.release
              leaf.release
              return .error { error := .corrupt }
            leaf.setBytes limg
            match ← sink.structuralPageChanged leaf leafBefore with
            | .error e =>
              sibling.release
              leaf.release
              return .error e
            | .ok () => pure ()
            -- Both pages are published through the right link
            -- before the separator exists; unlatch both, then
            -- post the separator by re-descent.
            sibling.release
            leaf.release
            postSeparator t separator siblingId leafId 0 sink

/-- The multi-page form of `splitLeaf`, used when no two-way
split position fits: `merged` is partitioned into the groups
delimited by `starts` (group g = merged[starts[g],
starts[g + 1])), one page per group, chained by right links,
with one separator posted per new page. Consumes the guard. -/
partial def splitLeafChain (t : Tree) (leaf : PageGuard)
    (merged : Array LeafData) (starts : Array Nat)
    (oldHigh : KeyDescriptor) (oldRight : PageId)
    (leafBefore : PageImage) (sink : PageChangeSink) :
    IO (Result Unit) := do
  let leafId := leaf.pageId
  let groups := starts.size - 1
  -- A chain partition has at least two groups by construction;
  -- anything less would read past the merged sequence below.
  if groups < 2 then
    leaf.release
    return .error { error := .corrupt }
  -- Derive every boundary separator (and every group's
  -- high-key copy of it) before any page is rebuilt, as in
  -- splitLeaf.
  let mut separators : Array SepData := #[]
  let mut highs : Array KeyDescriptor := #[]
  for g in [0:groups - 1] do
    match ← deriveSeparator t sink merged[starts[g + 1]! - 1]!
        merged[starts[g + 1]!]! with
    | .error e =>
      leaf.release
      return .error e
    | .ok sep =>
      match ← copyForHighKey t sink sep.descriptor with
      | .error e =>
        leaf.release
        return .error e
      | .ok high =>
        separators := separators.push sep
        highs := highs.push high
  -- Allocate every sibling first (the allocator takes no pool
  -- pins), so each page can be built with its right link known.
  let mut ids : Array PageId := #[leafId]
  for _ in [1:groups] do
    match ← t.db.allocatePage with
    | .error e =>
      leaf.release
      return .error e
    | .ok id => ids := ids.push id
  -- Build the siblings one guard at a time (pins: the leaf plus
  -- one sibling). A failure here leaves the leaf untouched and
  -- the built siblings unreachable.
  for g in [1:groups] do
    match ← t.db.chainDb.pool.newPage ids[g]! .write with
    | .error e =>
      leaf.release
      return .error e
    | .ok guard =>
      let last := g + 1 == groups
      let mut img := TreePage.init .leaf 0
        (if last then oldHigh else highs[g]!)
      img := TreePage.setRightLink img
        (if last then oldRight else ids[g + 1]!)
      let mut bad := false
      for i in [starts[g]!:starts[g + 1]!] do
        if bad then break
        match TreePage.insertLeafCell img (i - starts[g]!)
            (pageCellOf merged[i]!) with
        | some next => img := next
        | none => bad := true
      if bad then
        guard.release
        leaf.release
        return .error { error := .corrupt }
      guard.setBytes img
      match ← sink.pageCreated guard with
      | .error e =>
        guard.release
        leaf.release
        return .error e
      | .ok () => pure ()
      guard.release
  -- The leaf keeps group 0.
  let mut limg := TreePage.init .leaf 0 highs[0]!
  limg := TreePage.setRightLink limg ids[1]!
  let mut bad := false
  for i in [0:starts[1]!] do
    if bad then break
    match TreePage.insertLeafCell limg i (pageCellOf merged[i]!) with
    | some next => limg := next
    | none => bad := true
  if bad then
    leaf.release
    return .error { error := .corrupt }
  leaf.setBytes limg
  match ← sink.structuralPageChanged leaf leafBefore with
  | .error e =>
    leaf.release
    return .error e
  | .ok () => pure ()
  leaf.release
  -- Post one separator per new sibling, in key order.
  for g in [1:groups] do
    match ← postSeparator t separators[g - 1]! ids[g]! leafId 0
        sink with
    | .error e => return .error e
    | .ok () => pure ()
  return .ok ()

/-- Splits the write-latched internal node `node` at `level`
so that it holds the merged separator sequence `merged`, then
posts the separator that moves up. `nodeBefore` is the node's
before-image from `postSeparator`. Consumes the guard. -/
partial def splitInternal (t : Tree) (node : PageGuard)
    (merged : Array SepData) (leftmostChild : PageId)
    (level : UInt16) (nodeBefore : PageImage)
    (sink : PageChangeSink) : IO (Result Unit) := do
  let view ← node.bytes
  let oldHigh := TreePage.highKeyDescriptor view
  let oldRight := TreePage.rightLink view
  let nodeId := node.pageId
  match chooseInternalSplit merged oldHigh.stored.size with
  | none =>
    match partitionInternal merged oldHigh.stored.size with
    | none =>
      node.release
      return .error { error := .corrupt }
    | some starts =>
      splitInternalChain t node merged leftmostChild level starts
        oldHigh oldRight nodeBefore sink
  | some m =>
    -- The separator at the midpoint moves up to the parent
    -- verbatim — its descriptor (chain included) changes owner,
    -- per design-mvcc/06 section 4.2 — while the node's own high
    -- key, which denotes the same string, gets a fresh copy.
    let up := merged[m]!
    match ← copyForHighKey t sink up.descriptor with
    | .error e =>
      node.release
      return .error e
    | .ok leftHigh =>
      match ← t.db.allocatePage with
      | .error e =>
        node.release
        return .error e
      | .ok siblingId =>
        match ← t.db.chainDb.pool.newPage siblingId .write with
        | .error e =>
          node.release
          return .error e
        | .ok sibling =>
          -- The right sibling: separators after the one that
          -- moves up; its leftmost child is the moved-up
          -- separator's child.
          let mut simg := TreePage.init .internal level oldHigh
          simg := TreePage.setRightLink simg oldRight
          let mut bad := false
          match TreePage.setLeftmostChild simg merged[m]!.child with
          | none => bad := true
          | some img1 =>
            simg := img1
            for i in [m + 1:merged.size] do
              if bad then break
              match TreePage.insertInternalCell simg (i - m)
                  merged[i]!.descriptor merged[i]!.child with
              | some next => simg := next
              | none => bad := true
          if bad then
            sibling.release
            node.release
            return .error { error := .corrupt }
          sibling.setBytes simg
          match ← sink.pageCreated sibling with
          | .error e =>
            sibling.release
            node.release
            return .error e
          | .ok () => pure ()
          -- The node keeps the separators before the moved-up
          -- one; its high key denotes the moved-up separator's
          -- string.
          let mut nimg := TreePage.init .internal level leftHigh
          nimg := TreePage.setRightLink nimg siblingId
          let mut bad2 := false
          match TreePage.setLeftmostChild nimg leftmostChild with
          | none => bad2 := true
          | some img1 =>
            nimg := img1
            for i in [0:m] do
              if bad2 then break
              match TreePage.insertInternalCell nimg (i + 1)
                  merged[i]!.descriptor merged[i]!.child with
              | some next => nimg := next
              | none => bad2 := true
          if bad2 then
            sibling.release
            node.release
            return .error { error := .corrupt }
          node.setBytes nimg
          match ← sink.structuralPageChanged node nodeBefore with
          | .error e =>
            sibling.release
            node.release
            return .error e
          | .ok () => pure ()
          sibling.release
          node.release
          postSeparator t up siblingId nodeId level sink

/-- The multi-page form of `splitInternal`: `starts` delimits
separator groups as in the partition function (group g =
merged[starts[g], starts[g + 1] - 1); the separator at
starts[g + 1] - 1 moves up between groups g and g + 1).
Consumes the guard. -/
partial def splitInternalChain (t : Tree) (node : PageGuard)
    (merged : Array SepData) (leftmostChild : PageId)
    (level : UInt16) (starts : Array Nat)
    (oldHigh : KeyDescriptor) (oldRight : PageId)
    (nodeBefore : PageImage) (sink : PageChangeSink) :
    IO (Result Unit) := do
  let nodeId := node.pageId
  let groups := starts.size - 1
  -- A chain partition has at least two groups by construction;
  -- anything less would read past the merged sequence below.
  if groups < 2 then
    node.release
    return .error { error := .corrupt }
  -- Every group's high key denotes its cut separator's string
  -- (the last group's is the old high key): write the copies
  -- before any page is rebuilt, as in splitInternal. The cut
  -- separators themselves move up verbatim later.
  let mut highs : Array KeyDescriptor := #[]
  for g in [0:groups - 1] do
    match ← copyForHighKey t sink
        merged[starts[g + 1]! - 1]!.descriptor with
    | .error e =>
      node.release
      return .error e
    | .ok high => highs := highs.push high
  let mut ids : Array PageId := #[nodeId]
  for _ in [1:groups] do
    match ← t.db.allocatePage with
    | .error e =>
      node.release
      return .error e
    | .ok id => ids := ids.push id
  -- Sibling group g: leftmost child is the child of the cut
  -- separator before it (merged[starts[g] - 1]); its separators
  -- are merged[starts[g], starts[g + 1] - 1); its high key is
  -- the next cut separator's string, or the old high key for
  -- the last group.
  for g in [1:groups] do
    match ← t.db.chainDb.pool.newPage ids[g]! .write with
    | .error e =>
      node.release
      return .error e
    | .ok guard =>
      let last := g + 1 == groups
      let mut img := TreePage.init .internal level
        (if last then oldHigh else highs[g]!)
      img := TreePage.setRightLink img
        (if last then oldRight else ids[g + 1]!)
      let mut bad := false
      match TreePage.setLeftmostChild img
          merged[starts[g]! - 1]!.child with
      | none => bad := true
      | some img1 =>
        img := img1
        let groupEnd := starts[g + 1]! - 1
        for i in [starts[g]!:groupEnd] do
          if bad then break
          match TreePage.insertInternalCell img
              (i - starts[g]! + 1) merged[i]!.descriptor
              merged[i]!.child with
          | some next => img := next
          | none => bad := true
      if bad then
        guard.release
        node.release
        return .error { error := .corrupt }
      guard.setBytes img
      match ← sink.pageCreated guard with
      | .error e =>
        guard.release
        node.release
        return .error e
      | .ok () => pure ()
      guard.release
  -- The node keeps group 0 under the first cut separator's
  -- string.
  let mut nimg := TreePage.init .internal level highs[0]!
  nimg := TreePage.setRightLink nimg ids[1]!
  let mut bad := false
  match TreePage.setLeftmostChild nimg leftmostChild with
  | none => bad := true
  | some img1 =>
    nimg := img1
    let groupEnd := starts[1]! - 1
    for i in [0:groupEnd] do
      if bad then break
      match TreePage.insertInternalCell nimg (i + 1)
          merged[i]!.descriptor merged[i]!.child with
      | some next => nimg := next
      | none => bad := true
  if bad then
    node.release
    return .error { error := .corrupt }
  node.setBytes nimg
  match ← sink.structuralPageChanged node nodeBefore with
  | .error e =>
    node.release
    return .error e
  | .ok () => pure ()
  node.release
  -- Post each cut separator, in key order; each points at the
  -- page of the group that follows it.
  for g in [0:groups - 1] do
    match ← postSeparator t merged[starts[g + 1]! - 1]!
        ids[g + 1]! nodeId level sink with
    | .error e => return .error e
    | .ok () => pure ()
  return .ok ()

/-- Posts the separator (splitKey -> newPage) for the node
`splitPage` that split at `splitLevel` (03 section 5, step 4):
by root installation if that node is still the root, otherwise
by a coupled re-descent to its parent. The separator arrives
as a full descriptor (design-mvcc/06 section 4.3): its stored
bytes and, when it is chained, a chain the poster takes
ownership of. -/
partial def postSeparator (t : Tree) (separator : SepData)
    (newPage splitPage : PageId) (splitLevel : UInt16)
    (sink : PageChangeSink) : IO (Result Unit) := do
  if (← t.db.rootPageId) == splitPage then
    match ← installRoot t separator newPage splitPage splitLevel
        sink with
    | .error e => return .error e
    | .ok true => return .ok ()
    | .ok false => pure ()  -- the root changed meanwhile: post
                            -- by the normal re-descent below
  let targetLevel := splitLevel + 1
  -- The re-descent compares full keys: materialise the
  -- separator string (a complete separator is its stored bytes;
  -- a chained one streams its chain).
  match ← t.chains.materialise separator.descriptor with
  | .error e => return .error e
  | .ok full =>
    match ← locate t full true targetLevel .write with
    | .error e => return .error e
    | .ok guard =>
      let before ← snapshotOf guard
      let view := before
      let mut seps := readSeparators view
      let leftmost := (TreePage.internalCell view 0).child
      let mut idx := 0
      let mut err : Option ErrorState := none
      while idx < seps.size do
        match ← t.chains.compare seps[idx]!.descriptor
            separator.descriptor with
        | .error e =>
          err := some e
          break
        | .ok cmp =>
          if cmp > 0 then break
          idx := idx + 1
      match err with
      | some e =>
        guard.release
        return .error e
      | none => pure ()
      match TreePage.insertInternalCell view (idx + 1)
          separator.descriptor newPage with
      | some img' =>
        guard.setBytes img'
        let reported ← sink.structuralPageChanged guard before
        guard.release
        return reported
      | none =>
        let entry : SepData := { separator with child := newPage }
        seps := insertAt seps idx entry
        splitInternal t guard seps leftmost targetLevel before sink

end

-- ------------------------------------------------------------------
-- Writer primitives (design-mvcc/01 section 5.3). Each descends
-- to the leaf in write mode, snapshots it, and reports every
-- modified page to `sink` (the transaction layer's
-- physiological WAL capture). The caller holds the key's
-- exclusive lock; the primitives trust the head state the
-- caller derived from `headState` and re-derive the chain
-- position under the write latch.
-- ------------------------------------------------------------------

/-- Inserts a new version cell at the head of `key`'s chain
with creator `creator` (the chain's previous head, if any,
becomes the next link, untouched). The version's value is
given in representation form (design-mvcc/06 section 3.1):
stored bytes plus the value chain head the caller already
created (0 for an inline value). `keyChainHead` is the key's
overflow chain when the caller created one for a brand-new
long key; when the key already has cells in the tree, their
chain head wins and this argument is ignored (all version
cells of a key share one key descriptor, 06 section 3.2).
Splits if the leaf cannot hold the cell; a split point is
never chosen inside a chain (01 section 3.1). If the insert
would grow the group past the spill budget, the spill of 01
section 3.4 runs first, inside the same latch hold: the
group's oldest versions move into one new batch (published
through `sink` before the leaf change, per the chain-staging
rule), and the insert then proceeds against the reduced
segment. -/
def insertVersion (t : Tree) (key : ByteArray) (value : ValueData)
    (keyChainHead : PageId) (creator : TxId)
    (sink : PageChangeSink) : IO (Result Unit) :=
  t.db.withOpTicket do
    match validateKeyArg key false with
    | .error e => return .error e
    | .ok () => pure ()
    if ← t.db.isClosed then
      return .error { error := .dbClosed }
    match ← locate t key true 0 .write with
    | .error e => return .error e
    | .ok guard =>
      let view ← guard.bytes
      match ← chainRange t.chains view key with
      | .error e =>
        guard.release
        return .error e
      | .ok (begin, stop) =>
        let before := view
        let mut cell : LeafData :=
          { value := value.stored, valueLength := value.totalLength,
            valueChainHead := value.chainHead, creator := creator }
        if begin < stop then
          -- The key already has cells here: every version cell
          -- of a key carries the same key descriptor
          -- (design-mvcc/06 section 3.2), so the new cell adopts
          -- the existing cells' stored prefix and chain head,
          -- whatever the caller passed.
          let head := TreePage.leafCell view begin
          cell :=
            { cell with
              key := head.key,
              keyLength := head.keyLength,
              keyChainHead := head.keyChainHead }
          -- The spill rule of 01 section 3.4, evaluated before
          -- this insert is applied: if the group plus the
          -- incoming cell would exceed the high mark, the
          -- group's oldest versions spill into one new batch
          -- first. Every existing version is spillable — the
          -- incoming cell becomes the head — so the protected
          -- slot is `stop`, which no existing slot equals.
          let growth : Int := (kSlotSize : Int) +
            (kLeafCellOverhead : Int) + (cell.key.size : Int) +
            (cell.value.size : Int)
          match ← spillGroupIfNeeded t guard begin stop stop growth
              sink with
          | .error e =>
            guard.release
            return .error e
          | .ok (spilledThrough, batchHead) =>
            if spilledThrough == begin then
              -- Every existing version spilled: no cell remains
              -- to hold the batch link, so the incoming cell —
              -- the segment's oldest cell once inserted —
              -- carries it.
              cell := { cell with versionChainHead := batchHead }
        else if key.size > kKeyInlineMax then
          -- A brand-new long key: the cell stores the 64-byte
          -- prefix; the caller created the key chain holding
          -- the rest and passes its head.
          cell :=
            { cell with
              key := key.extract 0 kKeyPrefixBytes,
              keyLength := key.size.toUInt64,
              keyChainHead := keyChainHead }
        else
          cell :=
            { cell with
              key := key,
              keyLength := key.size.toUInt64, keyChainHead := 0 }
        insertHere t guard before key cell sink

/-- Rewrites the value representation of the version whose
creator is `creator`, in place when the version sits in the
leaf (the cell keeps its slot; the chain does not grow). This
is both the forward in-place overwrite of 01 section 5.3
(creator = the writer itself) and the undo of such an
overwrite (the caller passes the representation to restore —
including the conversion undo of 06 section 3.4, which restores
an inline representation over a chained one). Splits if the
rewritten cell outgrows the leaf; spills first (01 section
3.4) if the rewrite would grow the group past the budget. A
version that sits in a spill batch — an undo target a later
insert spilled — is rewritten by the batch copy of 01 section
3.4 instead. `Error.corrupt` if no version of the chain, in
leaf or batch, names `creator` — an internal invariant,
unreachable when the caller holds the key lock (or, in
recovery, walks the chain in undo order). -/
def rewriteVersionValue (t : Tree) (key : ByteArray)
    (creator : TxId) (value : ValueData) (sink : PageChangeSink) :
    IO (Result Unit) :=
  t.db.withOpTicket do
    match validateKeyArg key false with
    | .error e => return .error e
    | .ok () => pure ()
    if ← t.db.isClosed then
      return .error { error := .dbClosed }
    match ← locate t key true 0 .write with
    | .error e => return .error e
    | .ok guard =>
      let view ← guard.bytes
      match ← chainRange t.chains view key with
      | .error e =>
        guard.release
        return .error e
      | .ok (begin, stop) =>
        let mut slot := stop  -- not found
        for i in [begin:stop] do
          if (TreePage.leafCell view i).creator == creator then
            slot := i
            break
        -- The batch transform shared by both batch paths below:
        -- rewrite the value of every record naming `creator`.
        let apply : Array VersionRecord →
            Array VersionRecord × Bool := fun records =>
          (records.map fun r =>
            if r.creator == creator then { r with value := value }
            else r,
           records.any fun r => r.creator == creator)
        let pred : VersionRecord → Bool :=
          fun r => r.creator == creator
        if slot == stop then
          -- Not in the leaf: the version may sit in a spill
          -- batch — an undo target a later insert spilled (01
          -- section 4.3, rule 2). Rewrite it by batch copy. (The
          -- forward callers always name the head, which is
          -- always in the leaf, so this path is undo-only in
          -- practice.)
          if begin == stop then
            guard.release
            return .error { error := .corrupt }
          match ← compensateInBatches t guard view (stop - 1) pred
              apply sink with
          | .error e =>
            guard.release
            return .error e
          | .ok false =>
            -- The caller (the key lock's holder, or recovery
            -- walking a chain in undo order) guarantees the
            -- version exists somewhere in the logical chain.
            guard.release
            return .error { error := .corrupt }
          | .ok true =>
            guard.release
            return .ok ()
        let before := view
        -- The spill rule, evaluated before the rewrite is
        -- applied (01 section 3.4): the growth is the target
        -- cell's size delta, and the protected slot is the
        -- group's head — every other version, the target
        -- included, is spillable.
        let oldCell := TreePage.leafCell view slot
        let newTotal : Int := (kSlotSize : Int) +
          (kLeafCellOverhead : Int) + (oldCell.key.size : Int) +
          (value.stored.size : Int)
        let growth : Int := newTotal -
          (leafCellTotalCell oldCell : Int)
        match ← spillGroupIfNeeded t guard begin stop begin growth
            sink with
        | .error e =>
          guard.release
          return .error e
        | .ok (spilledThrough, _) =>
          if slot >= spilledThrough then
            -- The spill moved the target itself into the batch
            -- it just wrote (now the group's newest batch):
            -- apply the rewrite there, by batch copy. The copy's
            -- link switch reports the leaf whole — the spill's
            -- leaf change and the switch ride that one
            -- PageRewrite, and the caller's chain bookkeeping
            -- closes the nested top action as for any batch
            -- copy.
            let after ← guard.bytes
            match ← compensateInBatches t guard after
                (spilledThrough - 1) pred apply sink with
            | .error e =>
              guard.release
              return .error e
            | .ok false =>
              guard.release
              return .error { error := .corrupt }
            | .ok true =>
              guard.release
              return .ok ()
          rewriteHere t guard before slot value sink

/-- Sets the chain head's deleter field to `deleter` (01
section 5.3's Delete: it only ever marks). The head is always
an in-leaf cell (01 section 3.1), so this never reaches into a
batch. `Error.notFound` if the key has no chain. -/
def markHeadDeleted (t : Tree) (key : ByteArray) (deleter : TxId)
    (sink : PageChangeSink) : IO (Result Unit) :=
  t.db.withOpTicket do
    match validateKeyArg key false with
    | .error e => return .error e
    | .ok () => pure ()
    if ← t.db.isClosed then
      return .error { error := .dbClosed }
    match ← locate t key true 0 .write with
    | .error e => return .error e
    | .ok guard =>
      let view ← guard.bytes
      match ← chainRange t.chains view key with
      | .error e =>
        guard.release
        return .error e
      | .ok (begin, stop) =>
        if begin == stop then
          guard.release
          return .error { error := .notFound }
        let before := view
        guard.setBytes (TreePage.setLeafDeleter view begin deleter)
        let reported ← sink.dataPageChanged guard before
        guard.release
        return reported

/-- Removes the version whose creator is `creator`, wherever
it sits in the logical chain (the undo of an insert: runtime
rollback and recovery). A version in the leaf is removed
physiologically; a version in a spill batch is removed by the
batch copy of 01 section 3.4. Returns `false` — changing
nothing — if no version of the chain names `creator`: the
desired stop state already holds (the forward insert never
landed, or an earlier undo removed it), which is completion,
not an error. -/
def eraseVersion (t : Tree) (key : ByteArray) (creator : TxId)
    (sink : PageChangeSink) : IO (Result Bool) :=
  t.db.withOpTicket do
    match validateKeyArg key false with
    | .error e => return .error e
    | .ok () => pure ()
    if ← t.db.isClosed then
      return .error { error := .dbClosed }
    match ← locate t key true 0 .write with
    | .error e => return .error e
    | .ok guard =>
      let view ← guard.bytes
      match ← chainRange t.chains view key with
      | .error e =>
        guard.release
        return .error e
      | .ok (begin, stop) =>
        let mut slot := stop  -- not found
        for i in [begin:stop] do
          if (TreePage.leafCell view i).creator == creator then
            slot := i
            break
        if slot == stop then
          -- Not in the leaf: the version may sit in a spill
          -- batch — the aborting transaction's own earlier
          -- version, spilled by a later insert (01 section
          -- 4.3, rule 2). Remove it by batch copy. No group at
          -- all means no batch either (the head is always
          -- in-leaf).
          if begin == stop then
            guard.release
            return .ok false
          let r ← compensateInBatches t guard view (stop - 1)
            (fun r => r.creator == creator)
            (fun records =>
              (records.filter fun r => r.creator != creator,
               records.any fun r => r.creator == creator))
            sink
          guard.release
          return r
        let before := view
        if stop - begin == 1 &&
            (TreePage.leafCell view slot).versionChainHead != 0 then
          -- The version is the group's ONLY in-leaf cell and a
          -- batch tail survives behind it: removing it outright
          -- would leave the chain with no in-leaf head, which
          -- the format forbids (01 section 3.1 — the head is
          -- always in the leaf). Promote the newest batch record
          -- into the leaf in its place, by batch copy: the copy
          -- keeps the source batch's strictly older records and
          -- is published first; then the leaf — target gone,
          -- promoted cell in, tail link switched to the copy —
          -- is reported whole by PageRewrite (or, when the
          -- promoted cell outgrows the page, by a split). The
          -- source batch's pages are quarantined like any
          -- copied-from batch (05 section 5.3).
          let target := TreePage.leafCell view slot
          match ← t.chains.readBatch target.versionChainHead with
          | .error e =>
            guard.release
            return .error e
          | .ok batch =>
            let promoted := batch.records[0]!
            let rest := batch.records.extract 1 batch.records.size
            let mut newLink := batch.previousBatchHead
            if !rest.isEmpty then
              let wr ← t.chains.writeBatch sink.pageCreated rest
                batch.previousBatchHead
              match wr.result with
              | .error e =>
                match wr.headOut with
                | some h => let _ ← t.chains.freeChain h
                | none => pure ()
                guard.release
                return .error e
              | .ok head => newLink := head
            let cell : LeafData :=
              { key := target.key, value := promoted.value.stored,
                keyLength := target.keyLength,
                valueLength := promoted.value.totalLength,
                keyChainHead := target.keyChainHead,
                valueChainHead := promoted.value.chainHead,
                creator := promoted.creator,
                deleter := promoted.deleter,
                versionChainHead := newLink }
            -- The promoted cell can be larger than the erased
            -- one (a chained-value target replaced by an
            -- inline-value record), so the swap goes in place
            -- only when the page holds the result; otherwise
            -- the merged sequence — target already replaced by
            -- the promoted cell — goes through the split
            -- machinery, like a rewrite that outgrows its leaf.
            let oldTotal := kLeafCellOverhead + target.key.size +
              target.value.size
            let newTotal := kLeafCellOverhead + cell.key.size +
              cell.value.size
            let usedAfter : Int := (kHeaderSize : Int) +
              (TreePage.highKeyLength view : Int) +
              (kSlotSize : Int) * (TreePage.cellCount view : Int) +
              (TreePage.liveContentBytes view : Int) -
              (oldTotal : Int) + (newTotal : Int)
            if 0 <= usedAfter && usedAfter <= (kPageSize : Int) then
              let img1 := TreePage.eraseCell view slot
              match TreePage.insertLeafCell img1 slot
                  (pageCellOf cell) with
              | none =>
                guard.release
                return .error { error := .corrupt }
              | some img2 =>
                guard.setBytes img2
                match ← sink.pageRewrite guard with
                | .error e =>
                  guard.release
                  return .error e
                | .ok () => pure ()
                let releaseAfter ← t.db.opTicketsIssued
                for pageId in batch.pages do
                  t.db.notePageQuarantined pageId releaseAfter
                guard.release
                return .ok true
            else
              let merged := readLeafCells view
              let merged := merged.set! slot cell
              match ← splitLeaf t guard merged before sink with
              | .error e => return .error e
              | .ok () => pure ()
              -- splitLeaf consumed the guard.
              let releaseAfter ← t.db.opTicketsIssued
              for pageId in batch.pages do
                t.db.notePageQuarantined pageId releaseAfter
              return .ok true
        -- The ordinary in-leaf removal.
        let link := (TreePage.leafCell view slot).versionChainHead
        let mut img := TreePage.eraseCell view slot
        if slot == stop - 1 && link != 0 then
          -- The erased cell was the group's tail and carried
          -- the batch link: the link moves to the new tail, so
          -- the logical chain survives the removal (01 section
          -- 3.4).
          img := TreePage.setLeafVersionChainHead img (slot - 1)
            link
        guard.setBytes img
        let reported ← sink.dataPageChanged guard before
        guard.release
        return reported.map fun () => true

/-- Clears the deleter field of the version that names
`deleter`, in the leaf or in a batch (the undo of a Delete
mark; a batch-resident mark is cleared by batch copy). Returns
`false`, changing nothing, if no version names it. -/
def clearDeleter (t : Tree) (key : ByteArray) (deleter : TxId)
    (sink : PageChangeSink) : IO (Result Bool) :=
  t.db.withOpTicket do
    match validateKeyArg key false with
    | .error e => return .error e
    | .ok () => pure ()
    if ← t.db.isClosed then
      return .error { error := .dbClosed }
    match ← locate t key true 0 .write with
    | .error e => return .error e
    | .ok guard =>
      let view ← guard.bytes
      match ← chainRange t.chains view key with
      | .error e =>
        guard.release
        return .error e
      | .ok (begin, stop) =>
        let mut slot := stop  -- not found
        for i in [begin:stop] do
          if (TreePage.leafCell view i).deleter == deleter then
            slot := i
            break
        if slot == stop then
          -- Not in the leaf: the marked version may sit in a
          -- spill batch (a later insert spilled it after the
          -- mark). Clear the mark there, by batch copy.
          if begin == stop then
            guard.release
            return .ok false
          let r ← compensateInBatches t guard view (stop - 1)
            (fun r => r.deleter == deleter)
            (fun records =>
              (records.map fun r =>
                if r.deleter == deleter then { r with deleter := 0 }
                else r,
               records.any fun r => r.deleter == deleter))
            sink
          guard.release
          return r
        let before := view
        guard.setBytes (TreePage.setLeafDeleter view slot 0)
        let reported ← sink.dataPageChanged guard before
        guard.release
        return reported.map fun () => true

-- ------------------------------------------------------------------
-- Latest-state convenience form (the tree suite's single
-- writer). The head-of-chain view with no status table: a key
-- is present iff its head's deleter is 0, with the head's
-- value. This is what the tree's own test suite (and the
-- concurrency suite's post-recovery comparison) drives; the
-- database's real read path is the version store's snapshot
-- evaluation.
-- ------------------------------------------------------------------

/-- The writer's view of 01 section 5.3 for a single writer
`self` (which must hold the key lock, or be the only writer):
overwrite own live head in place; otherwise insert a new head
version with creator `self`. -/
def put (t : Tree) (key : ByteArray) (value : ByteArray)
    (self : TxId) (sink : PageChangeSink) : IO (Result Unit) :=
  t.db.withOpTicket do
    match validateKeyArg key false with
    | .error e => return .error e
    | .ok () => pure ()
    if ← t.db.isClosed then
      return .error { error := .dbClosed }
    -- The representation decisions (design-mvcc/06 sections 3.2
    -- to 3.4) are taken from the head state, exactly as the
    -- transaction layer takes them; this convenience form's
    -- single fictitious writer makes the head stable between
    -- the read and the primitives, the assumption the class
    -- comment states. Chains this call creates are tracked so a
    -- failure can free the ones nothing ended up referencing.
    match ← headState t key with
    | .error e => return .error e
    | .ok hs =>
      let mut created : Array PageId := #[]    -- unreferenced
                                              -- until installed
      let mut detached : Array PageId := #[]   -- unreferenced by
                                              -- a success
      let freeAll : Array PageId → IO Unit := fun heads => do
        for h in heads do
          let _ ← t.chains.freeChain h  -- freeing never fails
                                        -- the operation (06 5.3)
      -- The new version's value representation: a chain for a
      -- value past the inline threshold, the bytes otherwise.
      let mut newValue : ValueData :=
        { stored := value, totalLength := value.size.toUInt64,
          chainHead := 0 }
      if value.size > kValueInlineMax then
        let wr ← t.chains.writeChain sink.pageCreated
          kChainKindValue value
        match wr.headOut with
        | some h => created := created.push h
        | none => pure ()
        match wr.result with
        | .error e =>
          freeAll created
          return .error e
        | .ok head =>
          newValue :=
            { stored := ByteArray.empty,
              totalLength := value.size.toUInt64, chainHead := head }
      if hs.«exists» && hs.creator == self && hs.deleter == 0 then
        -- Own live version: overwrite in place (01 section
        -- 5.3); the chain does not grow. The superseded
        -- representation's chain (if any) is detached by the
        -- rewrite and freed once it lands.
        match hs.value with
        | some v =>
          if v.chainHead != 0 then
            detached := detached.push v.chainHead
        | none => pure ()
        match ← rewriteVersionValue t key self newValue sink with
        | .error e =>
          freeAll created
          return .error e
        | .ok () =>
          freeAll detached
          return .ok ()
      -- Insert path: a new head version is created. First the
      -- conversion of 06 section 3.4: the current head, if it
      -- holds its (non-empty) value inline, moves it into a
      -- chain — after this insert only the newest version may
      -- hold a value inline.
      match hs.value with
      | some v =>
        if v.chainHead == 0 && v.totalLength > 0 then
          let wr ← t.chains.writeChain sink.pageCreated
            kChainKindValue v.stored
          match wr.headOut with
          | some h => created := created.push h
          | none => pure ()
          match wr.result with
          | .error e =>
            freeAll created
            return .error e
          | .ok convHead =>
            let chained : ValueData :=
              { stored := ByteArray.empty,
                totalLength := v.totalLength, chainHead := convHead }
            match ← rewriteVersionValue t key hs.creator chained
                sink with
            | .error e =>
              freeAll created
              return .error e
            | .ok () =>
              -- The conversion chain is referenced by the head
              -- cell now.
              created := created.filter (· != convHead)
      | none => pure ()
      -- A brand-new long key gets its key chain (06 section
      -- 3.2); an existing key's chain is reused by
      -- insertVersion.
      let mut keyChain : PageId := 0
      if !hs.«exists» && key.size > kKeyInlineMax then
        let wr ← t.chains.writeChain sink.pageCreated
          kChainKindKey (key.extract kKeyPrefixBytes key.size)
        match wr.headOut with
        | some h => created := created.push h
        | none => pure ()
        match wr.result with
        | .error e =>
          freeAll created
          return .error e
        | .ok head => keyChain := head
      match ← insertVersion t key newValue keyChain self sink with
      | .error e =>
        freeAll created
        return .error e
      | .ok () => return .ok ()

/-- Marks the head deleted by `self`; `Error.notFound` per the
delete rows of 01 section 5.3 (no chain, or the head is
already deleted in the latest state). -/
def erase (t : Tree) (key : ByteArray) (self : TxId)
    (sink : PageChangeSink) : IO (Result Unit) :=
  t.db.withOpTicket do
    match validateKeyArg key false with
    | .error e => return .error e
    | .ok () => pure ()
    if ← t.db.isClosed then
      return .error { error := .dbClosed }
    match ← locate t key true 0 .write with
    | .error e => return .error e
    | .ok guard =>
      let view ← guard.bytes
      match ← chainRange t.chains view key with
      | .error e =>
        guard.release
        return .error e
      | .ok (begin, stop) =>
        if begin == stop ||
            (TreePage.leafCell view begin).deleter != 0 then
          -- No chain, or the head is already deleted in the
          -- latest state (01 section 5.3's delete rows).
          guard.release
          return .error { error := .notFound }
        let before := view
        guard.setBytes (TreePage.setLeafDeleter view begin self)
        let reported ← sink.dataPageChanged guard before
        guard.release
        return reported

/-- The head version's value, or `Error.notFound`. (The
result's element type is the public API's `Entry`-companion
byte string; a chained head value is materialised through the
chain module — the chain is write-once, so reading it after
the leaf latch was released is sound.) -/
def getLatest (t : Tree) (key : ByteArray) :
    IO (Result ByteArray) :=
  t.db.withOpTicket do
    let headRef ← IO.mkRef (none : Option VersionInfo)
    match ← visitChain t key (fun chain => do
      if !chain.isEmpty && chain[0]!.deleter == 0 then
        headRef.set (some chain[0]!)) with
    | .error e => return .error e
    | .ok () =>
      match ← headRef.get with
      | none => return .error { error := .notFound }
      | some head =>
        if head.valueChainHead == 0 then
          return .ok head.value
        t.chains.readChain head.valueChainHead head.valueLength
          kChainKindValue

-- ------------------------------------------------------------------
-- Empty-leaf unlink (design-mvcc/05 section 5.4)
-- ------------------------------------------------------------------

/-- Phase 1 of the unlink: find the parent of `target` by
structural search. Vacuum addresses the leaf by PageID, not by
key, so the search cannot descend by key the way `locate`
does: it walks the internal pages depth-first, comparing child
PageIDs. On success returns the parent PageID, the slot naming
the leaf in it, and the descent path as (page, child slot)
frames (phase 2 finds the preceding leaf through it when the
leaf is its parent's leftmost child). Everything concluded
here is re-verified under the write latches in phase 3; this
phase only narrows down where to look. The current page's
guard and the child guard whose subtree is being searched are
held across the recursion, as in the C++. -/
private partial def unlinkSearch (t : Tree) (target : PageId)
    (pageId : PageId) (path : Array (PageId × Nat)) :
    IO (Result (Option (PageId × Nat × Array (PageId × Nat)))) := do
  match ← t.db.chainDb.pool.fetch pageId .read with
  | .error e => return .error e
  | .ok guard =>
    let view ← guard.bytes
    if TreePage.type view != .internal then
      guard.release
      return .ok none
    let count := TreePage.cellCount view
    for slot in [0:count] do
      if (TreePage.internalCell view slot).child == target then
        guard.release
        return .ok (some (pageId, slot, path))
    let mut found :
        Option (PageId × Nat × Array (PageId × Nat)) := none
    let mut err : Option ErrorState := none
    for slot in [0:count] do
      if found.isSome || err.isSome then break
      let child := (TreePage.internalCell view slot).child
      match ← t.db.chainDb.pool.fetch child .read with
      | .error e => err := some e
      | .ok childGuard =>
        let childView ← childGuard.bytes
        if TreePage.type childView != .internal then
          childGuard.release
        else
          match ← unlinkSearch t target child
              (path.push (pageId, slot)) with
          | .error e =>
            childGuard.release
            err := some e
          | .ok r =>
            childGuard.release
            found := r
    guard.release
    match err with
    | some e => return .error e
    | none => return .ok found

/-- The rightmost leaf of the subtree rooted at `subtreeRoot`
(the unlink's phase 2 helper). -/
private def rightmostLeaf (t : Tree) (subtreeRoot : PageId) :
    IO (Result PageId) := do
  let mut current := subtreeRoot
  while true do
    match ← t.db.chainDb.pool.fetch current .read with
    | .error e => return .error e
    | .ok guard =>
      let view ← guard.bytes
      if TreePage.type view == .leaf then
        guard.release
        return .ok current
      let next :=
        (TreePage.internalCell view (TreePage.cellCount view - 1)).child
      guard.release
      current := next
  return .error { error := .corrupt }  -- unreachable: the loop
                                       -- only returns

/-- Unlinks the empty leaf `leaf` from the tree: the preceding
leaf's right link is spliced past it (when a preceding leaf
exists — an unlinked leftmost leaf has none) and the parent
drops the child, either by erasing the separator slot that
bounded the leaf or, for a leftmost child, by promoting its
right sibling to leftmost and erasing that sibling's separator
slot. The changed pages (parent, and the preceding leaf when
it changes) are reported through `sink` as structural changes,
so the caller logs them in its own (tx-0) context; closing the
nested top action with a dummy CLR is also the caller's, as is
quarantining the freed page. The leaf is unlinked only when,
re-verified under the write latches, it is still an empty leaf
named by the parent the search found, the preceding leaf still
points at it, and the parent keeps at least one child
afterwards; any mismatch (or the leaf being the root, or no
longer empty) yields `unlinked = false`, not an error — the
caller simply retries on a later round. Latch order is parent,
preceding leaf, leaf: the order 05 section 5.3 names (no other
tree path latches two leaves while holding their parent, and
descents never latch a parent below a leaf, so the order
cannot cycle). -/
def unlinkEmptyLeaf (t : Tree) (leafId : PageId)
    (sink : PageChangeSink) : IO (Result UnlinkResult) :=
  t.db.withOpTicket do
    let mut result : UnlinkResult := {}
    if ← t.db.isClosed then
      return .error { error := .dbClosed }
    if leafId == (← t.db.rootPageId) then
      return .ok result  -- the root is never unlinked (05 5.4)
    -- Phase 1 — find the parent by structural search.
    match ← unlinkSearch t leafId (← t.db.rootPageId) #[] with
    | .error e => return .error e
    | .ok none =>
      return .ok result  -- not in the tree any more
    | .ok (some (parentId, leafSlot, path)) =>
      -- Phase 2 — the preceding leaf in right-link order: the
      -- rightmost leaf of the subtree just left of the leaf's.
      -- When the leaf is its parent's leftmost child, that
      -- subtree hangs off the deepest ancestor whose descent
      -- slot is not 0; when every slot on the path is 0 the
      -- leaf is the tree's leftmost leaf and has no predecessor
      -- (nothing points at it, so nothing needs splicing).
      let mut predecessor : Option PageId := none
      if leafSlot > 0 then
        match ← t.db.chainDb.pool.fetch parentId .read with
        | .error e => return .error e
        | .ok parentGuard =>
          let parentView ← parentGuard.bytes
          let subtree :=
            (TreePage.internalCell parentView (leafSlot - 1)).child
          parentGuard.release
          match ← rightmostLeaf t subtree with
          | .error e => return .error e
          | .ok p => predecessor := some p
      else
        for frame in path.reverse do
          if predecessor.isSome then break
          if frame.2 == 0 then continue
          match ← t.db.chainDb.pool.fetch frame.1 .read with
          | .error e => return .error e
          | .ok ancestorGuard =>
            let ancestorView ← ancestorGuard.bytes
            let subtree := (TreePage.internalCell ancestorView
              (frame.2 - 1)).child
            ancestorGuard.release
            match ← rightmostLeaf t subtree with
            | .error e => return .error e
            | .ok p => predecessor := some p
      -- Phase 3 — latch in the order 05 section 5.3 names
      -- (parent, preceding leaf, leaf), re-verify, splice.
      match ← t.db.chainDb.pool.fetch parentId .write with
      | .error e => return .error e
      | .ok parentGuard =>
        let mut predGuard : Option PageGuard := none
        let mut fetchErr : Option ErrorState := none
        match predecessor with
        | some predId =>
          match ← t.db.chainDb.pool.fetch predId .write with
          | .error e => fetchErr := some e
          | .ok g => predGuard := some g
        | none => pure ()
        match fetchErr with
        | some e =>
          parentGuard.release
          return .error e
        | none => pure ()
        match ← t.db.chainDb.pool.fetch leafId .write with
        | .error e =>
          parentGuard.release
          match predGuard with
          | some g => g.release
          | none => pure ()
          return .error e
        | .ok leafGuard =>
          let releaseAll : IO Unit := do
            parentGuard.release
            match predGuard with
            | some g => g.release
            | none => pure ()
            leafGuard.release
          let parentView ← parentGuard.bytes
          let leafView ← leafGuard.bytes
          -- Any mismatch against the search's conclusions —
          -- the leaf refilled, the parent changed shape, the
          -- preceding leaf no longer points here — abandons
          -- the unlink for this round; vacuum retries on a
          -- later one. None of these is an error.
          if TreePage.type parentView != .internal then
            releaseAll
            return .ok result
          if TreePage.type leafView != .leaf ||
              TreePage.cellCount leafView != 0 then
            releaseAll
            return .ok result
          let mut slotNow : Option Nat := none
          for slot in [0:TreePage.cellCount parentView] do
            if (TreePage.internalCell parentView slot).child ==
                leafId then
              slotNow := some slot
              break
          match slotNow with
          | none =>
            releaseAll
            return .ok result
          | some slotIdx =>
            -- The parent keeps at least one child: a parent
            -- left childless would have to be unlinked itself,
            -- and 05 section 5.4 leaves shrunken internal pages
            -- in place instead (no merge, no root collapse).
            if TreePage.cellCount parentView < 2 then
              releaseAll
              return .ok result
            let mut predView : Option ByteArray := none
            match predGuard with
            | some g =>
              let pv ← g.bytes
              predView := some pv
              -- Exactly one leaf's right link names the leaf —
              -- its immediate predecessor — so this equality is
              -- the exact re-verification that the page latched
              -- is the one the splice must rewrite.
              if TreePage.type pv != .leaf ||
                  TreePage.rightLink pv != leafId then
                releaseAll
                return .ok result
            | none =>
              if slotIdx != 0 then
                -- The search found no predecessor, but under
                -- the latches the leaf is not its parent's
                -- leftmost child: the tree changed shape in
                -- between. Retry next round.
                releaseAll
                return .ok result
            let parentBefore := parentView
            let leafRight := TreePage.rightLink leafView
            -- The predecessor's new image, built BEFORE
            -- anything is mutated: the splice extends its key
            -- range over the leaf's, so it adopts the leaf's
            -- high key (the tree's invariant: a page's high key
            -- is its successor's low bound) as well as its
            -- right link. The stored high key sits ahead of the
            -- slot array, so adopting one of a different stored
            -- length means rebuilding the page — the same
            -- full-image rebuild the split machinery performs —
            -- rather than patching fields. The leaf's high-key
            -- chain is adopted with the descriptor (its
            -- reference transfers; it is NOT orphaned), so it
            -- is reported in the result only when there is no
            -- predecessor to adopt it. If the rebuilt page
            -- cannot hold the predecessor's cells under the
            -- adopted high key (a predecessor filled to the
            -- last byte under a shorter old high key), the
            -- unlink is abandoned for this round: nothing has
            -- been mutated yet.
            let mut predAfter : Option PageImage := none
            match predView with
            | some pv =>
              let mut img := TreePage.init .leaf 0
                (TreePage.highKeyDescriptor leafView)
              img := TreePage.setRightLink img leafRight
              let mut fits := true
              for i in [0:TreePage.cellCount pv] do
                let cell := TreePage.leafCell pv i
                let data : TreePage.LeafCellData :=
                  { key := cell.key, value := cell.value,
                    keyLength := cell.keyLength,
                    valueLength := cell.valueLength,
                    keyChainHead := cell.keyChainHead,
                    valueChainHead := cell.valueChainHead,
                    creator := cell.creator, deleter := cell.deleter,
                    versionChainHead := cell.versionChainHead }
                match TreePage.insertLeafCell img i data with
                | some next => img := next
                | none =>
                  fits := false
                  break
              if !fits then
                releaseAll
                return .ok result
              predAfter := some img
            | none =>
              result := { result with
                highKeyChainHead :=
                  TreePage.highKeyChainHead leafView }
            -- Mutate the parent: erase the leaf's slot (or, for
            -- a leftmost child, promote the right sibling).
            let mut parentImg := parentView
            if slotIdx == 0 then
              -- Leftmost child: the right sibling is promoted
              -- to leftmost (slot 0's pseudo-cell) and its
              -- separator slot is erased — that separator
              -- bounded the sibling, which is now bounded by
              -- the parent's own low side.
              let sibling := TreePage.internalCell parentView 1
              result := { result with
                separatorChainHead := sibling.keyChainHead }
              match TreePage.setLeftmostChild parentImg
                  sibling.child with
              | none =>
                releaseAll
                return .error { error := .corrupt }
              | some img1 =>
                parentImg := TreePage.eraseCell img1 1
            else
              -- The separator in the leaf's own slot bounded
              -- the leaf; erasing the slot removes separator
              -- and child pointer together.
              let cell := TreePage.internalCell parentView slotIdx
              result := { result with
                separatorChainHead := cell.keyChainHead }
              parentImg := TreePage.eraseCell parentImg slotIdx
            parentGuard.setBytes parentImg
            -- Install the predecessor's rebuilt image, then
            -- report the changed pages through the sink,
            -- predecessor first: the caller's (tx-0) logging
            -- turns each into its FPI (when due) plus an Update
            -- record, the physiological form every structural
            -- change takes.
            match predGuard, predAfter, predView with
            | some g, some afterImg, some beforeImg =>
              g.setBytes afterImg
              match ← sink.structuralPageChanged g beforeImg with
              | .error e =>
                releaseAll
                return .error e
              | .ok () => pure ()
            | _, _, _ => pure ()
            match ← sink.structuralPageChanged parentGuard
                parentBefore with
            | .error e =>
              releaseAll
              return .error e
            | .ok () => pure ()
            result := { result with unlinked := true }
            releaseAll
            return .ok result

-- ------------------------------------------------------------------
-- Range scan over chains (03 section 8, design-mvcc/01
-- section 5.2)
-- ------------------------------------------------------------------

/-- The chain-walking range scan: for each key in [start, stop),
`visit` is called once with the key and its whole version
chain (newest first), under the leaf's read latch, in
ascending key order, with latch coupling exactly as 03
section 8 prescribes. `visit` returns `false` to stop early.
The result is `ok true` if the scan reached the stop of the
range, `ok false` if the visitor stopped it. An empty `start`
means "from the first key"; an empty `stop` means "to the stop
of the tree" (decision D6); start >= stop (both non-empty)
visits nothing and succeeds. -/
def scanChains (t : Tree) (start finish : ByteArray)
    (visit : ScanChainsVisitor) : IO (Result Bool) :=
  t.db.withOpTicket do
    match validateKeyArg start true with
    | .error e => return .error e
    | .ok () => pure ()
    match validateKeyArg finish true with
    | .error e => return .error e
    | .ok () => pure ()
    if ← t.db.isClosed then
      return .error { error := .dbClosed }
    if !start.isEmpty && !finish.isEmpty &&
        compareBytes start finish >= 0 then
      return .ok true
    let hasStart := !start.isEmpty
    let hasEnd := !finish.isEmpty
    match ← locate t start hasStart 0 .read with
    | .error e => return .error e
    | .ok guard0 =>
      let mut guard := guard0
      let mut lastKey : ByteArray := ByteArray.empty  -- the
                                        -- last FULL key returned
      let mut haveLast := false
      let mut outcome : Result Bool := .ok true
      let mut done := false
      while !done do
        let view ← guard.bytes
        let high := TreePage.highKeyDescriptor view
        -- Skip a leaf the scan has already passed (possible
        -- only if a concurrent split moved its range right; 03
        -- section 8's high-key re-check against the last
        -- returned key).
        let mut passed := false
        if haveLast && high.totalLength != 0 then
          match ← t.chains.compareBytes high lastKey with
          | .error e =>
            outcome := .error e
            done := true
          | .ok cmp => passed := cmp <= 0  -- lastKey >= high key
        if !done then
          let mut hitEnd := false
          if !passed then
            let mut i := 0
            let mut stop := false
            while i < TreePage.cellCount view && !stop do
              -- The chain of the key at slot i: the run of cells
              -- sharing its descriptor (01 section 3.1).
              let run := leafKeyDescriptor (TreePage.leafCell view i)
              let mut j := i + 1
              while j < TreePage.cellCount view &&
                  sameKeyDescriptor
                    (leafKeyDescriptor (TreePage.leafCell view j))
                    run do
                j := j + 1
              let mut skip := false
              if hasStart && !stop then
                match ← t.chains.compareBytes run start with
                | .error e =>
                  outcome := .error e
                  stop := true
                | .ok cmp =>
                  if cmp < 0 then skip := true
              if hasEnd && !stop && !skip then
                match ← t.chains.compareBytes run finish with
                | .error e =>
                  outcome := .error e
                  stop := true
                | .ok cmp =>
                  if cmp >= 0 then
                    hitEnd := true
                    stop := true
              if !stop && !skip then
                -- The visitor sees the FULL key (design-mvcc/06
                -- section 5.5): materialise the run's string —
                -- under the leaf latch, as the evaluation point
                -- of 01 section 5.1 prescribes; the chain pages
                -- are write-once, so the bytes are stable.
                match ← t.chains.materialise run with
                | .error e =>
                  outcome := .error e
                  stop := true
                | .ok fullKey =>
                  match ← visit fullKey (readChainCells view i j) with
                  | false =>
                    outcome := .ok false  -- stopped early
                    stop := true
                  | true =>
                    lastKey := fullKey
                    haveLast := true
                    i := j
              else if skip then
                i := j
          match outcome with
          | .ok true => pure ()
          | _ => done := true
          if done then
            pure ()
          else if hitEnd then
            done := true
          else
            let right := TreePage.rightLink view
            if right == kNoPage then
              done := true
            else
              let mut advance := true
              if hasEnd && high.totalLength != 0 then
                match ← t.chains.compareBytes high finish with
                | .error e =>
                  outcome := .error e
                  advance := false
                  done := true
                | .ok cmp =>
                  if cmp >= 0 then  -- everything further >= stop
                    advance := false
                    done := true
              if advance then
                -- Move right by coupling: the next leaf is
                -- latched before the current one is released
                -- (the fetch happens while `guard` is still
                -- held; the release then drops the old leaf).
                match ← t.db.chainDb.pool.fetch right .read with
                | .error e =>
                  outcome := .error e
                  done := true
                | .ok next =>
                  guard.release
                  guard := next
      guard.release
      return outcome

/-- All live head versions with start <= key < stop, ascending.
The element type is the public API's `Entry` (the C++
`Tree::Entry` has the same two fields: the key and the head's
value, materialised through the chain module when the head's
value lives in its chain). -/
def scanLatest (t : Tree) (start finish : ByteArray) :
    IO (Result (Array Entry)) :=
  t.db.withOpTicket do
    let outRef ← IO.mkRef (#[] : Array Entry)
    let errRef ← IO.mkRef (none : Option ErrorState)
    let visitor : ScanChainsVisitor := fun key chain => do
      if chain.isEmpty || chain[0]!.deleter != 0 then
        return true
      let head := chain[0]!
      if head.valueChainHead == 0 then
        outRef.modify (·.push { key := key, value := head.value })
        return true
      match ← t.chains.readChain head.valueChainHead
          head.valueLength kChainKindValue with
      | .error e =>
        errRef.set (some e)
        return false  -- stop the scan; reported below
      | .ok bytes =>
        outRef.modify (·.push { key := key, value := bytes })
        return true
    match ← scanChains t start finish visitor with
    | .error e => return .error e
    | .ok _ =>
      match ← errRef.get with
      | some e => return .error e
      | none => return .ok (← outRef.get)

end Tree

end JomoDB
