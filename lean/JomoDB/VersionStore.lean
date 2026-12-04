/-
VersionStore — port of `src/tx/version_store.hpp` /
`src/tx/version_store.cpp` (design-mvcc/01 sections 4–5): the
logical layer over the tree's version chains. Given a key and
a snapshot, it locates the key's chain in its leaf (through
the tree's chain visits, under the leaf's read latch) and
evaluates visibility per 01 section 5.1, resolving
creator/deleter transaction IDs through DbInner's status
table. The walk runs over the key's LOGICAL chain: the
in-leaf segment first, under the latch, and — only when the
segment leaves the walk undecided — the spill batches behind
it, streamed after the latch is released under the caller's
operation ticket (01 section 5.2). Reads take no key locks
and never block on a writer (01 sections 2 and 6); the write
side lives in the tree's writer primitives plus the
transaction layer, which holds the key locks.

The boundary the C++ draws, kept here: the status TABLE is
DbInner's, not this module's — `status_of`, the commit
sequence counter, the vacuum horizon
(`oldest_active_snapshot`, 01 section 7) and the
outcome-dropping cleanup of 01 section 4.3 rule 3 all live in
`src/core/db_inner.cpp` and land with `JomoDB/Db.lean`
(Phase 9). This module only ASKS the table, through the
injected `VersionStoreDb.statusOf`; the `TxStatus` type
itself (db_inner.hpp's struct) lands here with its first
consumer, as `LogSpan` landed in PageDiff. What this module
owns is exactly what version_store.cpp owns: the
`committed_by` question, the segment walk, the batch stream,
and the four snapshot reads (`get`, `resolve`,
`scan_first_visible`, `scan_range`).
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.Tree
import JomoDB.OverflowChain

namespace JomoDB

/-- The transaction manager's answer about one transaction ID
(design-mvcc/01 section 4.3): active, committed with its
commit sequence, aborted, or unknown — no entry, which
visibility reads as "committed at sequence 0" (sound by the
horizon rule: outcomes are dropped only below the vacuum
horizon, and a transaction that never published an outcome
here — a read-only transaction, a recovered page's creator —
has no version whose resolution could come out differently).
C++ `TxStatus` (db_inner.hpp); the table itself is DbInner's
and lands in Phase 9 — this type lands here with its first
consumer. -/
inductive TxStatusKind where
  | active
  | committed
  | aborted
  | unknown
  deriving DecidableEq, Repr, Inhabited

/-- C++ `TxStatus`. -/
structure TxStatus where
  kind : TxStatusKind := .unknown
  /-- Valid when `kind` is `committed`. -/
  commitSequence : UInt64 := 0
  deriving DecidableEq, Repr, Inhabited

/-- The DbInner slice the version store consumes (the C++
class holds a `DbInner&`): the tree services — through which
the pool, the chains and the operation ticket are also
reached, `page_count` among them (the batch walk's bound is
`inner_.page_count()`, the chain slice's field) — and the
status table's one question. DbInner lands in Phase 9 and
will supply this record from its own state. -/
structure VersionStoreDb where
  /-- `DbInner` as the tree's slice: a `Tree` is built over
  it per operation, as the C++ builds `Tree tree(inner_)`
  per call. -/
  treeDb : TreeDb
  /-- `DbInner::status_of`: the status table's answer about
  one transaction, taken fresh at each ask (the C++ locks
  the table per call, so a walk sees the table as it stands
  at each version it tests, not a snapshot of it). -/
  statusOf : TxId → IO TxStatus

/-- The version store (C++ `VersionStore`): a thin handle
over the `VersionStoreDb` services. -/
structure VersionStore where
  db : VersionStoreDb

namespace VersionStore

/-- The tree this store's reads run over, built fresh per
call as in the C++ (`Tree tree(inner_)` at the head of each
operation). -/
def tree (vs : VersionStore) : Tree := Tree.new vs.db.treeDb

/-- Whether transaction `tx`'s commit is visible at snapshot
`snapshot`: it committed with csn <= snapshot, or it is
unknown (committed at 0, at or below every snapshot). Active
and aborted transactions never published a commit. The C++
file-local `committed_by` of version_store.cpp. -/
private def committedBy (statusOf : TxId → IO TxStatus)
    (tx : TxId) (snapshot : UInt64) : IO Bool := do
  let status ← statusOf tx
  match status.kind with
  | .unknown => return true  -- committed at sequence 0 (01 §4.3)
  | .committed => return status.commitSequence <= snapshot
  | .active => return false
  | .aborted => return false

/-- The three endings of the visibility walk over one segment
of a logical chain (01 section 5.1): a version was found
visible (`visible`); a deleter-reject ended the walk —
absent, and no older version can be visible either
(`absent`); or the segment ran out with every version
skipped — the walk continues into the next older segment
when there is one (`undecided`). The distinction between the
last two is what lets a walk cross the spill boundary: only
`undecided` ever reaches into a batch. C++
`VersionStore::WalkOutcome`. -/
inductive WalkOutcome where
  | visible
  | absent
  | undecided
  deriving DecidableEq, Repr, Inhabited

/-- C++ `VersionStore::WalkResult`. -/
structure WalkResult where
  outcome : WalkOutcome := .undecided
  /-- The visible version's value REPRESENTATION
  (design-mvcc/06 section 3.1 — stored bytes plus chain
  head; the caller materialises the chain, which must happen
  outside the leaf latch's evaluation point). Meaningful
  only when `outcome` is `visible`. -/
  value : ValueData := ⟨ByteArray.empty, 0, 0⟩
  deriving DecidableEq, Inhabited

/-- One version as the walk tests it: creator, deleter, and
the value representation. The C++ walk is a template over
the in-leaf `Tree::VersionInfo` and the batch
`VersionRecord`, which present the same three fields to the
tests (its `representation_of` builds the `ValueData` from a
VersionInfo's fields and takes a VersionRecord's as held);
this projection is that template's one Lean walk. -/
private structure VersionView where
  creator : TxId := 0
  deleter : TxId := 0
  value : ValueData := ⟨ByteArray.empty, 0, 0⟩

/-- A VersionInfo's view: its representation is built from
its fields (`VersionInfo::value_data`). -/
private def viewOfInfo (v : Tree.VersionInfo) : VersionView :=
  { creator := v.creator, deleter := v.deleter,
    value := v.valueData }

/-- A VersionRecord's view: it already holds its
representation. -/
private def viewOfRecord (r : VersionRecord) : VersionView :=
  { creator := r.creator, deleter := r.deleter, value := r.value }

/-- The walk over one segment's versions, newest first. Pure
but for the status table: it touches nothing else. C++
`VersionStore::walk_segment`. -/
private def walkSegment (statusOf : TxId → IO TxStatus)
    (segment : Array VersionView) (self : TxId)
    (snapshot : UInt64) : IO WalkResult := do
  for version in segment do
    -- Self-delete, evaluated before the creator test: when
    -- the reader itself deleted this version, the key is
    -- absent for the reader and the walk stops (01 section
    -- 5.1) — even when the version's creator is not visible
    -- to the reader's snapshot. That is exactly the
    -- interposed head of section 2: the delete was applied
    -- to the newest version standing, not to the newest
    -- version the snapshot can see, so the reader must not
    -- fall back to an older version its snapshot does see.
    -- (The deleter != 0 guard keeps the self == 0
    -- inspection reader — recovery's and the checker's —
    -- from reading every unmarked version as self-deleted.)
    if version.deleter != 0 && version.deleter == self then
      return { outcome := .absent }
    -- Creator test (01 section 5.1): own version, or a
    -- creator committed at or before the snapshot. Anything
    -- else — active, aborted, committed later — is not
    -- visible; keep walking the chain.
    let mut creatorVisible := version.creator == self
    if !creatorVisible then
      creatorVisible ← committedBy statusOf version.creator snapshot
    if creatorVisible then
      -- Deleter test: no mark, or a mark that does not apply
      -- to this snapshot (the deleter is still active,
      -- aborted, or committed after the snapshot) — the
      -- version stands. (The deleter == self case is the
      -- hoisted check above.)
      if version.deleter == 0 then
        return { outcome := .visible, value := version.value }
      if ← committedBy statusOf version.deleter snapshot then
        -- Deleted as of the snapshot: absent, and the walk
        -- stops — no older version can be visible either,
        -- because the delete was applied to the newest
        -- version standing at its time.
        return { outcome := .absent }
      return { outcome := .visible, value := version.value }
  -- The segment ran out with every version skipped: the walk
  -- is undecided, not absent — an older segment, when the
  -- key has one, continues it.
  return { outcome := .undecided }

/-- Continues an undecided walk from the batch named by
`batchHead` (0 = the chain is exhausted: `absent`),
streaming batches newest first and following previous-batch
links, applying the identical tests. Batch pages are fetched
read-only, one batch at a time; the caller holds its
operation ticket for the whole stream, which is what keeps
the pages from being reused mid-walk (01 section 5.2). C++
`VersionStore::walk_batches`. -/
private def walkBatches (vs : VersionStore) (tree : Tree)
    (batchHead : PageId) (self : TxId) (snapshot : UInt64) :
    IO (Result WalkResult) := do
  -- The walk terminates because a sound chain's
  -- previous-batch links always point to a strictly older
  -- batch — every batch head is a distinct page, so a chain
  -- has at most one batch per page in the database. The
  -- bound below turns that invariant into a check: a corrupt
  -- file whose links cycle (or repeat a page) fails with
  -- Corrupt instead of looping forever. The page count can
  -- only grow while a walk runs, which loosens the bound,
  -- never tightens it.
  let bound ← vs.db.treeDb.chainDb.pageCount
  let mut visited : UInt64 := 0
  let mut head := batchHead
  while head != 0 do
    visited := visited + 1
    if visited > bound then
      return .error { error := .corrupt }
    match ← tree.chains.readBatch head with
    | .error e => return .error e
    | .ok batch =>
      let result ← walkSegment vs.db.statusOf
        (batch.records.map viewOfRecord) self snapshot
      if result.outcome != .undecided then
        return .ok result
      head := batch.previousBatchHead
  return .ok { outcome := .absent }  -- chain exhausted

/-- The same resolution as `get`, stopped at the visible
version's REPRESENTATION (design-mvcc/06 section 3.1): the
walk of 01 section 5.1 exactly as `get` performs it, but the
caller receives the stored bytes / chain head and serves
the value from there itself. This is the binding a
stream_get opens with (design-mvcc/08 section 4.1):
resolution happens once, at open, and the representation is
copied out from under the leaf latch before the stream
exists. C++ `VersionStore::resolve`. -/
def resolve (vs : VersionStore) (self : TxId)
    (snapshot : UInt64) (key : ByteArray) :
    IO (Result (Option ValueData)) := do
  let tree := vs.tree
  -- The operation ticket is taken here, before the descent,
  -- and held until any batch streaming ends (01 section
  -- 5.2): visitChain takes its own ticket for the descent,
  -- but the stream below runs after it returns, so this
  -- read holds one of its own across both. (Tickets nest
  -- freely.)
  vs.db.treeDb.withOpTicket do
    let resultRef ← IO.mkRef ({ outcome := .undecided } : WalkResult)
    let batchHeadRef ← IO.mkRef (0 : PageId)
    let visited ← tree.visitChain key fun chain => do
      let result ← walkSegment vs.db.statusOf
        (chain.map viewOfInfo) self snapshot
      resultRef.set result
      if result.outcome == .undecided && !chain.isEmpty then
        -- Copy the spill link out under the latch; the
        -- stream itself runs after it is released.
        batchHeadRef.set chain.back!.versionChainHead
    match visited with
    | .error e => return .error e
    | .ok () =>
      let mut result ← resultRef.get
      let batchHead ← batchHeadRef.get
      if result.outcome == .undecided && batchHead != 0 then
        match ← vs.walkBatches tree batchHead self snapshot with
        | .error e => return .error e
        | .ok streamed => result := streamed
      if result.outcome != .visible then
        return .ok none
      return .ok (some result.value)

/-- The value of `key` visible to the transaction `self` at
snapshot `snapshot` (01 section 5.2's Get): the visible
version's value, or `none` when the key is absent for that
snapshot (no visible version, or a deleter-reject — the
walk's two "absent" endings of 01 section 5.1). C++
`VersionStore::get`. -/
def get (vs : VersionStore) (self : TxId) (snapshot : UInt64)
    (key : ByteArray) : IO (Result (Option ByteArray)) := do
  match ← vs.resolve self snapshot key with
  | .error e => return .error e
  | .ok none => return .ok none
  | .ok (some visible) =>
    if visible.chainHead == 0 then
      return .ok (some visible.stored)
    -- The visible version's value lives in its overflow
    -- chain: materialise it now, after the leaf latch's
    -- evaluation point (the chain is write-once, so its
    -- bytes are stable). Get returns the full value by API
    -- design (design-mvcc/06 section 5.5) — this is the one
    -- place a whole value is assembled.
    let tree := vs.tree
    match ← tree.chains.readChain visible.chainHead
        visible.totalLength kChainKindValue with
    | .error e => return .error e
    | .ok bytes => return .ok (some bytes)

/-- One entry of a streaming scan (design-mvcc/08 section
5.1): a key and its visible version's representation. C++
`VersionStore::VisibleEntry` (the key is a byte string, as
everywhere in the port). -/
structure VisibleEntry where
  key : ByteArray
  value : ValueData
  deriving DecidableEq, Inhabited

/-- The scan visitors' resolution, as `scan_first_visible`
and `scan_range` both perform it in the C++: walk the
in-leaf segment, and — when it leaves the walk undecided
and the group has spilled — stream the batches INSIDE the
visit, under the leaf's read latch (the scan's own
operation ticket, taken by `scanChains`, covers the stream;
01 section 5.2's streaming safety is about page reuse,
which the ticket governs, not about the latch). -/
private def walkChainInVisit (vs : VersionStore) (tree : Tree)
    (chain : Array Tree.VersionInfo) (self : TxId)
    (snapshot : UInt64) : IO (Result WalkResult) := do
  let result ← walkSegment vs.db.statusOf
    (chain.map viewOfInfo) self snapshot
  if result.outcome == .undecided && !chain.isEmpty &&
      chain.back!.versionChainHead != 0 then
    vs.walkBatches tree chain.back!.versionChainHead self snapshot
  else
    return .ok result

/-- One step of a streaming scan (design-mvcc/08 section
5.1): the first entry of [`lower`, `finish`) — a key equal
to `lower` skipped when `excludeLower` — whose snapshot
resolution is visible, with the key materialised (the
tree's scan hands keys over whole, as in `scanRange`) and
the visible version's representation. `none` when the
range holds no further visible entry. The cursor a
ScanStream keeps is a key, so each step re-descends from
`lower` exactly as this does. C++
`VersionStore::scan_first_visible` (its `end` parameter is
`finish` here — `end` is a Lean keyword; the Tree's scan
uses the same spelling). -/
def scanFirstVisible (vs : VersionStore) (self : TxId)
    (snapshot : UInt64) (lower : ByteArray)
    (excludeLower : Bool) (finish : ByteArray) :
    IO (Result (Option VisibleEntry)) := do
  let tree := vs.tree
  -- The scan_range visitor's resolution, stopped at the
  -- first visible key: representations are evaluated under
  -- the leaves' latches (the evaluation point), with an
  -- undecided key's batches streamed inside the visit under
  -- the scan's own operation ticket, exactly as scanRange
  -- does (01 section 5.2).
  let hitRef ← IO.mkRef (none : Option VisibleEntry)
  let streamErrorRef ← IO.mkRef (none : Option ErrorState)
  let visitor : Tree.ScanChainsVisitor := fun key chain => do
    if excludeLower && key == lower then
      return true
    match ← vs.walkChainInVisit tree chain self snapshot with
    | .error e =>
      streamErrorRef.set (some e)
      return false  -- stop the scan: propagate below
    | .ok result =>
      if result.outcome == .visible then
        hitRef.set (some { key := key, value := result.value })
        return false  -- positioned: stop the scan
      return true
  match ← tree.scanChains lower finish visitor with
  | .error e => return .error e
  | .ok _ =>
    match ← streamErrorRef.get with
    | some e => return .error e
    | none => return .ok (← hitRef.get)

/-- The snapshot content of [`start`, `end`) (01 section
5.2's ScanRange): each key's visible version, in key order.
Repeatable within the transaction and free of phantoms — a
key inserted and committed after the snapshot was taken
does not appear, and a key deleted after it still appears
with its snapshot value. C++ `VersionStore::scan_range`. -/
def scanRange (vs : VersionStore) (self : TxId)
    (snapshot : UInt64) (start finish : ByteArray) :
    IO (Result (Array Entry)) := do
  let tree := vs.tree
  -- The scan collects representations under the leaves'
  -- latches (the evaluation point), then materialises the
  -- chained values after the scan: chain pages are
  -- write-once, so the bytes cannot change in between. A
  -- key whose in-leaf segment leaves the walk undecided is
  -- streamed from its batches INSIDE the visit, under the
  -- leaf's read latch — the scan's own operation ticket
  -- (taken by scanChains) covers the stream, and fetching
  -- the batch pages read-latched here follows the precedent
  -- of materialising key chains under the latch in the
  -- tree's scan (01 section 5.2's streaming safety is about
  -- page reuse, which the ticket governs, not about the
  -- latch).
  let visibleRef ←
    IO.mkRef (#[] : Array (ByteArray × ValueData))
  let streamErrorRef ← IO.mkRef (none : Option ErrorState)
  let visitor : Tree.ScanChainsVisitor := fun key chain => do
    match ← vs.walkChainInVisit tree chain self snapshot with
    | .error e =>
      streamErrorRef.set (some e)
      return false  -- stop the scan: propagate below
    | .ok result =>
      if result.outcome == .visible then
        visibleRef.modify (·.push (key, result.value))
      return true
  match ← tree.scanChains start finish visitor with
  | .error e => return .error e
  | .ok _ =>
    match ← streamErrorRef.get with
    | some e => return .error e
    | none =>
      let mut out : Array Entry := #[]
      for (key, value) in ← visibleRef.get do
        if value.chainHead != 0 then
          match ← tree.chains.readChain value.chainHead
              value.totalLength kChainKindValue with
          | .error e => return .error e
          | .ok bytes => out := out.push { key, value := bytes }
        else
          out := out.push { key, value := value.stored }
      return .ok out

end VersionStore

end JomoDB
