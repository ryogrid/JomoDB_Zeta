/-
Overflow chains — port of `src/tree/overflow_chain.hpp` /
`src/tree/overflow_chain.cpp` (design-mvcc/06): the byte strings
too long for a cell — the tail of a long key, a long value, a
long separator — live in chains of write-once overflow pages
(page type 3, 4,032 payload bytes each), referenced by head
PageID from the owning cell or page header. This module is the
one place that knows how chains are written, read, compared and
freed; the tree, the version store, the transaction layer and
recovery all go through it.

The WAL model (06 section 5.1, 03 section 2.7): a chain page's
only WAL record is the first-publication PageImage the caller's
sink appends from the write operations — there are no per-chain
or per-page-freeing records. Freeing is direct and unlogged (06
section 5.3): `freeChain` only updates the page-kind
bookkeeping; the caller guarantees the chain is already
unreferenced (the reference-removal-first rule).

Lean notes (PORTING.md has the entry): the C++ class holds a
`DbInner&`; DbInner lands in Phase 9, so the operations here
take an `OverflowChains` value wrapping `ChainDb` — the slice
of DbInner this layer consumes, supplied as injected function
values on the buffer pool's WAL-hook pattern. The C++
`PageChangeSink&` parameter is represented by its one operation
this module ever calls, `page_created`, as a function parameter
(the full sink lands with `JomoDB/PageDiff.lean`, the next
Phase 3 task). The C++ `PageId* head_out` out-parameters become
the `headOut` field of `ChainWriteResult`. The incremental
stream writer / reader of design-mvcc/08 (the C++
`ChainWriter` / `ChainReader` at the end of
overflow_chain.cpp) are the streaming API's machinery and land
in Phase 8 with `JomoDB/Stream.lean`; what is ported here is
the `OverflowChains` class itself, including its streaming
*form* `writeChainStreaming` (design-mvcc/07 section 7.3),
which writes a whole chain from a chunk reader.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.BufferPool

namespace JomoDB

-- ------------------------------------------------------------------
-- DbInner's page-kind vocabulary (db_inner.hpp)
-- ------------------------------------------------------------------

/-- A page's role in DbInner's page-kind bookkeeping
(design-mvcc/05 section 2, 06 section 5.4): the vocabulary
`DbInner::note_page_kind` speaks, translated mechanically to
the FSM's `FsmKind` inside DbInner. The types land here
because the chain layer is their first consumer; DbInner
itself (Phase 9) uses the same ones. C++ `DbInner::PageKind`. -/
inductive PageKind where
  | treeLeaf
  | treeInternal
  | overflow
  deriving DecidableEq, Repr, Inhabited

/-- A page's lifecycle state in the same bookkeeping (C++
`DbInner::PageState`): a linked tree page, an overflow page in
a retained chain, or a detached reusable page. DbInner
translates it mechanically to the FSM's `FsmState`. -/
inductive PageState where
  | inTree
  | inUse
  | free
  deriving DecidableEq, Repr, Inhabited

-- ------------------------------------------------------------------
-- The DbInner slice this layer consumes
-- ------------------------------------------------------------------

/-- The DbInner services the chain operations consume, as
injected function values (the buffer pool's WAL-hook pattern):
the pool itself, the batch page allocator, the page-kind
bookkeeping and the file's page count. The C++ class holds a
`DbInner&`; DbInner lands in Phase 9 and will supply this
record from its own state — the allocator is
`DbInner::allocate_pages`, the bookkeeping its
`note_page_kind` / `mark_page_free` over the free space map,
the count its meta page's `page_count`. -/
structure ChainDb where
  /-- The buffer pool (the C++ `DbInner::pool` member): chains
  are read and written through it. -/
  pool : BufferPool
  /-- `DbInner::allocate_pages`: `count` PageIDs under one meta
  page rewrite — reused Free pages (lowest first) precede the
  freshly extended range, so the IDs are NOT necessarily
  consecutive; every reader follows next pointers, never
  arithmetic. -/
  allocatePages : Nat → IO (Result (Array PageId))
  /-- `DbInner::note_page_kind`: registers a page's kind and
  state in the page-kind bookkeeping (the FSM entry). -/
  notePageKind : PageId → PageKind → PageState → IO Unit
  /-- `DbInner::mark_page_free`: marks a page Free, preserving
  its recorded kind; idempotent. -/
  markPageFree : PageId → IO Unit
  /-- `DbInner::page_count`: the file's page count (the meta
  page's `page_count`) — the plausibility ceiling a chain's
  declared total is checked against. -/
  pageCount : IO UInt64

/-- The outcome of a chain-writing operation: the C++
`std::expected<PageId, ErrorState>` return together with its
`PageId* head_out` out-parameter. `headOut` is set as soon as
the allocation lands — before any page is filled — so a caller
whose publication fails midway can still enumerate and free
the partial chain by that head (`freeChain` tolerates a chain
whose tail was never written). On success `headOut` is the
returned head; when allocation itself fails it is `none` (the
C++ leaves the out-parameter untouched). -/
structure ChainWriteResult where
  headOut : Option PageId := none
  result : Result PageId

/-- The byte source of `writeChainStreaming` (C++
`OverflowChains::ChunkReader`): fills the staging buffer it is
handed — sized to the page's chunk,
`min(kOverflowPayloadSize, totalLength - offset)` bytes — with
the source bytes starting at `offset`, and returns the filled
buffer (of the same size, as a filled span has). -/
abbrev ChainChunkReader := UInt64 → ByteArray → IO (Result ByteArray)

-- ------------------------------------------------------------------
-- Spill batches (design-mvcc/01 section 3.4)
-- ------------------------------------------------------------------

/-- One version record of a spill batch: a spilled version's
creator/deleter IDs and its value representation, in owned
form. A batch's byte string is the concatenation of its
records, newest first; on disk a record is a 32-byte fixed
part (creator, deleter, value total length, value chain head)
followed by the stored value bytes (the whole value when the
chain head is 0, none otherwise — the representation rule of
design-mvcc/06 section 1.2). The key is not stored: a batch
belongs to one key, named only by the reference that reaches
it. C++ `VersionRecord`. -/
structure VersionRecord where
  creator : TxId := 0
  deleter : TxId := 0
  value : ValueData
  deriving DecidableEq, Inhabited

/-- The full contents of one spill batch, read strictly (see
`OverflowChains.readBatch`): its records in chain order
(newest first), the previous-batch link its first page
carries, and the batch's own pages in walk order (the list
the quarantine marking of 05 section 5.3 enumerates). C++
`BatchContents`. -/
structure BatchContents where
  records : Array VersionRecord := #[]
  previousBatchHead : PageId := 0
  pages : Array PageId := #[]
  deriving DecidableEq, Inhabited

/-- The chain operations (C++ `OverflowChains`): a thin handle
over the `ChainDb` services, constructed once per database by
the tree, as in the C++. -/
structure OverflowChains where
  db : ChainDb

namespace OverflowChains

/-- The one error this layer manufactures: a malformed chain
is `Error::Corrupt` with an empty OS error (the C++
`corrupt()` helper). -/
private def errCorrupt : ErrorState := { error := .corrupt }

/-- Fetches `id` read-latched, copies its image out and
releases the guard — the C++ guard scope of one chain-walk
iteration (the image is a value here, so reading it after the
release is the same bytes the C++ reads under the latch). -/
private def fetchImage (pool : BufferPool) (id : PageId) :
    IO (Result ByteArray) := do
  match ← pool.fetch id .read with
  | .error e => return .error e
  | .ok guard =>
    let img ← guard.bytes
    guard.release
    return .ok img

-- ------------------------------------------------------------------
-- Descriptor cursor (overflow_chain.cpp, file-local)
-- ------------------------------------------------------------------

/-- The cursor's mutable state: the page it currently holds
(guard and all), the chain offset of that page's payload
start, and whether the walk has begun. -/
private structure DescriptorCursorState where
  page : Option PageGuard := none
  pageBegin : Nat := 0
  started : Bool := false
  deriving Inhabited

/-- A forward-only cursor over the bytes a `KeyDescriptor`
denotes: the stored prefix first, then the chain's pages,
fetched one at a time as the read position crosses into them.
Comparisons (06 section 4.4) run on two cursors, so a lookup
against a gigabyte key walks only as far as the first
differing byte. The C++ cursor is a file-local class whose
held `PageGuard` is released by its destructor; here `close`
is explicit and every use goes through `withCursor`, which
closes on every exit. -/
private structure DescriptorCursor where
  db : ChainDb
  descriptor : KeyDescriptor
  state : IO.Ref DescriptorCursorState

private def DescriptorCursor.new (db : ChainDb)
    (descriptor : KeyDescriptor) : IO DescriptorCursor := do
  return { db, descriptor, state := ← IO.mkRef {} }

/-- Releases the held page, if any (the C++ destructor). -/
private def DescriptorCursor.close (c : DescriptorCursor) :
    IO Unit := do
  let st ← c.state.get
  match st.page with
  | some guard => guard.release
  | none => pure ()
  c.state.set { st with page := none }

/-- Fetches one chain page into the cursor, replacing the page
held so far. The cursor only ever walks key descriptors, so
every page it reaches must be a key-chain page (06 section
2's page format), as in `readChain`: a non-overflow image or
a page of another kind is Corrupt. On failure the previously
held page stays held (the C++ assignment never happens). -/
private def DescriptorCursor.fetchPage (c : DescriptorCursor)
    (id : PageId) : IO (Result Unit) := do
  match ← c.db.pool.fetch id .read with
  | .error e => return .error e
  | .ok guard =>
    let img ← guard.bytes
    if !OverflowPage.isOverflowImage img ||
        OverflowPage.kind img != kChainKindKey then
      guard.release
      return .error errCorrupt
    let st ← c.state.get
    match st.page with
    | some old => old.release
    | none => pure ()
    c.state.set { st with page := some guard }
    return .ok ()

/-- Fetches chain pages until the current page covers chain
offset `chainPos`. -/
private def DescriptorCursor.advanceTo (c : DescriptorCursor)
    (chainPos : Nat) : IO (Result Unit) := do
  let st ← c.state.get
  if !st.started then
    match ← c.fetchPage c.descriptor.chainHead with
    | .error e => return .error e
    | .ok () =>
      let st ← c.state.get
      c.state.set { st with started := true }
  while true do
    let st ← c.state.get
    match st.page with
    | none => return .error errCorrupt  -- started implies a page
    | some guard =>
      let img ← guard.bytes
      let payloadLen := (OverflowPage.payloadLength img).toNat
      if chainPos < st.pageBegin + payloadLen then
        return .ok ()
      if OverflowPage.nextPage img == kNoPage then
        return .error errCorrupt
      c.state.set { st with pageBegin := st.pageBegin + payloadLen }
      match ← c.fetchPage (OverflowPage.nextPage img) with
      | .error e => return .error e
      | .ok () => pure ()
  return .error errCorrupt  -- unreachable: the loop only returns

/-- The byte at absolute position `pos` (which must be below
the descriptor's total length and non-decreasing across
calls). -/
private def DescriptorCursor.at (c : DescriptorCursor)
    (pos : Nat) : IO (Result UInt8) := do
  if pos < c.descriptor.stored.size then
    return .ok c.descriptor.stored[pos]!
  let chainPos := pos - c.descriptor.stored.size
  match ← c.advanceTo chainPos with
  | .error e => return .error e
  | .ok () =>
    let st ← c.state.get
    match st.page with
    | none => return .error errCorrupt
    | some guard =>
      let img ← guard.bytes
      return .ok (OverflowPage.payload img)[chainPos - st.pageBegin]!

/-- Runs `k` on a fresh cursor over `descriptor` and closes
the cursor afterwards, on success and on failure alike (the
C++ cursor's scope). -/
private def withCursor (db : ChainDb) (descriptor : KeyDescriptor)
    (k : DescriptorCursor → IO β) : IO β := do
  let c ← DescriptorCursor.new db descriptor
  let r ← k c
  c.close
  return r

-- ------------------------------------------------------------------
-- Spill batch record codec (design-mvcc/01 section 3.4)
-- ------------------------------------------------------------------

/-- The record fixed part: creator, deleter, value total
length, value chain head — four 8-byte fields, little-endian
like every multi-byte integer in the files. -/
private def kRecordFixedSize : Nat := 32
private def kRecOffCreator : Nat := 0
private def kRecOffDeleter : Nat := 8
private def kRecOffValueLength : Nat := 16
private def kRecOffValueChainHead : Nat := 24

/-- Appends one record's bytes to the batch's byte string. The
stored value bytes are the record's whole value when its
chain head is 0 and nothing otherwise (the representation
rule the cell format uses too); the caller guarantees the
`ValueData` is in that form, as every producer of records
(spill, batch copy) takes it from a cell or a parsed record. -/
private def appendRecord (out : ByteArray) (record : VersionRecord) :
    ByteArray := Id.run do
  let mut fixed : ByteArray := ⟨Array.replicate kRecordFixedSize 0⟩
  fixed := storeU64 fixed kRecOffCreator record.creator
  fixed := storeU64 fixed kRecOffDeleter record.deleter
  fixed := storeU64 fixed kRecOffValueLength record.value.totalLength
  fixed := storeU64 fixed kRecOffValueChainHead record.value.chainHead
  return (out ++ fixed) ++ record.value.stored

-- ------------------------------------------------------------------
-- The shared write shape
-- ------------------------------------------------------------------

/-- Formats and publishes the pages of one chain over the
allocated `ids`, in chain order: page `i` is formatted from
the payload `payloadFor i` produces, with its next pointer
naming `ids[i + 1]`, published through `pageCreated` (the
sink's first-publication PageImage), and registered InUse in
the page-kind bookkeeping — the batch-allocation /
in-order-publication shape of 06 section 5.1 that every chain
writer here shares. `previousBatchHeadFor i` is the
version-batch link written on page `i` (the batch's previous
head on page 0, 0 on every other page and for non-batch
chains). -/
private def publishPages (oc : OverflowChains)
    (pageCreated : PageGuard → IO (Result Unit)) (kind : UInt16)
    (ids : Array PageId) (totalLength : UInt64)
    (previousBatchHeadFor : Nat → PageId)
    (payloadFor : Nat → IO (Result ByteArray)) : IO (Result Unit) := do
  for i in [0:ids.size] do
    let id := ids[i]!
    match ← payloadFor i with
    | .error e => return .error e
    | .ok payload =>
      let next := if i + 1 < ids.size then ids[i + 1]! else kNoPage
      match ← oc.db.pool.newPage id .write with
      | .error e => return .error e
      | .ok guard =>
        guard.setBytes (OverflowPage.init kind next totalLength
          payload (previousBatchHeadFor i))
        match ← pageCreated guard with
        | .error e =>
          guard.release
          return .error e
        | .ok () =>
          oc.db.notePageKind id .overflow .inUse
          guard.release
  return .ok ()

/-- Allocates `pageCount` pages and runs `publish` over the
allocated IDs, assembling the `ChainWriteResult` (the C++
`head_out` contract: set as soon as the allocation lands). -/
private def writeAllocated (oc : OverflowChains) (pageCount : Nat)
    (publish : Array PageId → IO (Result Unit)) :
    IO ChainWriteResult := do
  match ← oc.db.allocatePages pageCount with
  | .error e => return { result := .error e }
  | .ok ids =>
    let head := ids[0]!
    match ← publish ids with
    | .error e => return { headOut := some head, result := .error e }
    | .ok () => return { headOut := some head, result := .ok head }

-- ------------------------------------------------------------------
-- Writing
-- ------------------------------------------------------------------

/-- Writes `bytes` as a fresh chain of kind `kind`
(`kChainKindValue` / `kChainKindKey`) and returns its head
PageID. The pages are allocated as one batch (so each page's
next pointer is known before any page is filled), formatted,
and published through the sink in chain order. `bytes` must
be non-empty: an empty string has no chain. -/
def writeChain (oc : OverflowChains)
    (pageCreated : PageGuard → IO (Result Unit)) (kind : UInt16)
    (bytes : ByteArray) : IO ChainWriteResult := do
  -- Precondition of the format: chains exist only for
  -- non-empty strings (an empty value is stored in its cell).
  if bytes.isEmpty then return { result := .error errCorrupt }
  let pageCount :=
    (bytes.size + kOverflowPayloadSize - 1) / kOverflowPayloadSize
  oc.writeAllocated pageCount fun ids =>
    oc.publishPages pageCreated kind ids bytes.size.toUInt64
      (fun _ => 0) fun i => do
        let begin := i * kOverflowPayloadSize
        let length := min kOverflowPayloadSize (bytes.size - begin)
        return .ok (bytes.extract begin (begin + length))

/-- The copy form (06 section 4.3): writes the `length` bytes
of the string `source` denotes, starting at byte `offset`, as
a fresh chain — the operation that gives a split's second
owner (a page's high key, a parent's separator cell) its own
chain for a string another page already chains. The source
may itself be chained or complete; the copy streams it page
by page through a descriptor cursor, so the source string is
never held whole (06 section 7's streaming rule applies to
copies too — a separator's source can be a long key). -/
def writeChainCopy (oc : OverflowChains)
    (pageCreated : PageGuard → IO (Result Unit)) (kind : UInt16)
    (source : KeyDescriptor) (offset length : Nat) :
    IO ChainWriteResult := do
  if length == 0 || offset + length > source.totalLength.toNat then
    return { result := .error errCorrupt }
  let pageCount :=
    (length + kOverflowPayloadSize - 1) / kOverflowPayloadSize
  oc.writeAllocated pageCount fun ids =>
    withCursor oc.db source fun cursor =>
      oc.publishPages pageCreated kind ids length.toUInt64
        (fun _ => 0) fun i => do
          let chunk :=
            min kOverflowPayloadSize (length - i * kOverflowPayloadSize)
          let mut staging : ByteArray := ByteArray.empty
          for j in [0:chunk] do
            match ← cursor.at (offset + i * kOverflowPayloadSize + j) with
            | .error e => return .error e
            | .ok b => staging := staging.push b
          return .ok staging

/-- The streaming form (design-mvcc/07 section 7.3): writes
`totalLength` bytes produced by `reader` — which fills the
buffer it is handed with the source bytes starting at the
given offset — as a fresh chain, one page of staging at a
time. This is how a spill-staged payload reaches its chain at
commit: the payload crosses the commit path in bounded chunks
and is never assembled whole in memory. Same shape as
`writeChain` — batch allocation, in-order publication. -/
def writeChainStreaming (oc : OverflowChains)
    (pageCreated : PageGuard → IO (Result Unit)) (kind : UInt16)
    (totalLength : UInt64) (reader : ChainChunkReader) :
    IO ChainWriteResult := do
  if totalLength == 0 then return { result := .error errCorrupt }
  let pageCount :=
    ((totalLength + kOverflowPayloadSize.toUInt64 - 1) /
      kOverflowPayloadSize.toUInt64).toNat
  oc.writeAllocated pageCount fun ids =>
    oc.publishPages pageCreated kind ids totalLength
      (fun _ => 0) fun i => do
        let begin : UInt64 := i.toUInt64 * kOverflowPayloadSize.toUInt64
        let length :=
          min kOverflowPayloadSize (totalLength - begin).toNat
        reader begin ⟨Array.replicate length 0⟩

/-- Writes `records` (newest first, non-empty) as one spill
batch — a chain of kind `kChainKindVersion` whose byte string
is the records' concatenation — with the first page's
previous-batch field set to `previousBatchHead` (the next
older batch, 0 for none). Publication is the chain rule:
pages allocated as one batch, filled in order, each published
through the sink before any record anywhere names the batch
(01 section 3.4's chain-staging rule). A caller whose
publication fails midway can free the partial batch by the
result's `headOut` (`freeChain` — a batch, like a value
chain, is freed directly while nothing references it yet). -/
def writeBatch (oc : OverflowChains)
    (pageCreated : PageGuard → IO (Result Unit))
    (records : Array VersionRecord) (previousBatchHead : PageId) :
    IO ChainWriteResult := do
  if records.isEmpty then return { result := .error errCorrupt }
  let mut bytes : ByteArray := ByteArray.empty
  for record in records do
    bytes := appendRecord bytes record
  let pageCount :=
    (bytes.size + kOverflowPayloadSize - 1) / kOverflowPayloadSize
  oc.writeAllocated pageCount fun ids =>
    oc.publishPages pageCreated kChainKindVersion ids
      bytes.size.toUInt64
      (fun i => if i == 0 then previousBatchHead else 0) fun i => do
        let begin := i * kOverflowPayloadSize
        let length := min kOverflowPayloadSize (bytes.size - begin)
        return .ok (bytes.extract begin (begin + length))

-- ------------------------------------------------------------------
-- Reading
-- ------------------------------------------------------------------

/-- Reads the chain at `head` strictly: every page must be a
well-formed overflow page of chain kind `kind` whose
total-length field is `totalLength` (the byte count the chain
itself holds) — or, on a page whose streamed bit is set
(design-mvcc/08 section 3.2), the cumulative length through
that page, `min(totalLength, (i + 1) * kOverflowPayloadSize)`
— payload lengths must sum to exactly that, and the walk must
end at a null next pointer after exactly
`ceil(totalLength / kOverflowPayloadSize)` pages. Any
deviation is Corrupt — a chain is write-once, so a malformed
one means the file is damaged, never that the chain is "still
being written" (publication is atomic at the referencing
record, 06 section 5.2). -/
def readChain (oc : OverflowChains) (head : PageId)
    (totalLength : UInt64) (kind : UInt16) :
    IO (Result ByteArray) := do
  if head == kNoPage || totalLength == 0 then
    return .error errCorrupt
  -- The declared total comes from an on-disk descriptor: a
  -- corrupt one must not size the allocation below before a
  -- single page is validated. A chain's pages all live in
  -- this database file, so no chain can declare more payload
  -- than the whole file could hold.
  let filePages ← oc.db.pageCount
  if totalLength > filePages * kOverflowPayloadSize.toUInt64 then
    return .error errCorrupt
  let pageCount :=
    ((totalLength + kOverflowPayloadSize.toUInt64 - 1) /
      kOverflowPayloadSize.toUInt64).toNat
  let mut out : ByteArray := ByteArray.empty
  let mut current := head
  for i in [0:pageCount] do
    match ← fetchImage oc.db.pool current with
    | .error e => return .error e
    | .ok img =>
      if !OverflowPage.isOverflowImage img then
        return .error errCorrupt
      if OverflowPage.kind img != kind then return .error errCorrupt
      -- The total-length field (06 section 2.1): the whole
      -- string's length on a chain written whole; on a
      -- streamed chain's page (flags bit 1, 08 section 3.2)
      -- the cumulative length through that page — the last
      -- page's field is the total itself under both
      -- conventions.
      let expectedTotal : UInt64 :=
        if OverflowPage.streamed img then
          min totalLength ((i.toUInt64 + 1) * kOverflowPayloadSize.toUInt64)
        else totalLength
      if OverflowPage.totalLength img != expectedTotal then
        return .error errCorrupt
      let last := i + 1 == pageCount
      let expectedPayload : Nat :=
        if last then
          (totalLength - i.toUInt64 * kOverflowPayloadSize.toUInt64).toNat
        else kOverflowPayloadSize
      if (OverflowPage.payloadLength img).toNat != expectedPayload then
        return .error errCorrupt
      if last then
        if OverflowPage.nextPage img != kNoPage then
          return .error errCorrupt
      else if OverflowPage.nextPage img == kNoPage then
        return .error errCorrupt
      out := out ++ OverflowPage.payload img
      current := OverflowPage.nextPage img
  return .ok out

/-- The full byte string a descriptor denotes: its stored
bytes followed by its chain's bytes (just the stored bytes
when the descriptor is complete). A descriptor with total
length 0 materialises to the empty string. -/
def materialise (oc : OverflowChains) (descriptor : KeyDescriptor) :
    IO (Result ByteArray) := do
  if descriptor.chainHead == 0 then
    if descriptor.stored.size != descriptor.totalLength.toNat then
      return .error errCorrupt
    return .ok descriptor.stored
  if descriptor.totalLength.toNat <= descriptor.stored.size then
    return .error errCorrupt
  match ← oc.readChain descriptor.chainHead
      (descriptor.totalLength - descriptor.stored.size.toUInt64)
      kChainKindKey with
  | .error e => return .error e
  | .ok rest => return .ok (descriptor.stored ++ rest)

/-- The first index at which the two denoted strings differ,
or `min(total_a, total_b)` when one is a prefix of the other
(06 section 4.3's separator derivation starts here). Both
strings must be non-empty. -/
def firstDifference (oc : OverflowChains) (a b : KeyDescriptor) :
    IO (Result Nat) := do
  let shared : UInt64 := min a.totalLength b.totalLength
  -- The common case decides inside the stored prefixes
  -- without touching a page: both descriptors store the first
  -- min(total, 64) bytes of their strings.
  let prefixShared : Nat :=
    min shared.toNat (min a.stored.size b.stored.size)
  for i in [0:prefixShared] do
    if a.stored[i]! != b.stored[i]! then
      return .ok i
  if shared.toNat <= prefixShared then
    return .ok shared.toNat
  -- The prefixes agree over their whole stored length: walk
  -- both chains in step (06 section 4.4 — a comparison never
  -- decides equality, or a difference position, from an
  -- agreeing prefix).
  withCursor oc.db a fun cursorA =>
    withCursor oc.db b fun cursorB => do
      for i in [prefixShared : shared.toNat] do
        match ← cursorA.at i with
        | .error e => return .error e
        | .ok byteA =>
          match ← cursorB.at i with
          | .error e => return .error e
          | .ok byteB =>
            if byteA != byteB then return .ok i
      return .ok shared.toNat

/-- The ordering primitive of 06 section 4.4: compares the
string `a` denotes against the string `b` denotes, returning
<0 / 0 / >0. The stored prefix decides whenever it differs;
only an agreeing prefix reaches the chains, which are then
walked page by page — the full string is never materialised
for a comparison. A prefix comparison can therefore never
produce a wrong equality: equality requires the totals to
match and every byte to agree. -/
def compare (oc : OverflowChains) (a b : KeyDescriptor) :
    IO (Result Int) := do
  match ← oc.firstDifference a b with
  | .error e => return .error e
  | .ok i =>
    let shared : UInt64 := min a.totalLength b.totalLength
    if i.toUInt64 == shared then
      -- One string is a prefix of the other (or they are
      -- equal): the shorter one sorts first.
      if a.totalLength == b.totalLength then return .ok 0
      return .ok (if a.totalLength < b.totalLength then -1 else 1)
    withCursor oc.db a fun cursorA =>
      withCursor oc.db b fun cursorB => do
        match ← cursorA.at i with
        | .error e => return .error e
        | .ok byteA =>
          match ← cursorB.at i with
          | .error e => return .error e
          | .ok byteB =>
            return .ok (if byteA < byteB then -1 else 1)

/-- `compare` against a complete in-memory string (the C++
`compare(descriptor, std::span)` overload): the target is
wrapped as a complete descriptor and the descriptor form
decides. -/
def compareBytes (oc : OverflowChains) (descriptor : KeyDescriptor)
    (target : ByteArray) : IO (Result Int) :=
  oc.compare descriptor
    { stored := target, totalLength := target.size.toUInt64,
      chainHead := kNoPage }

/-- Reads the batch at `head` strictly, as in `readChain`:
every page a well-formed overflow page of kind
`kChainKindVersion`, one shared total length, payload lengths
summing to exactly it, the page count exact, and the record
stream parsing exactly into whole records. Any deviation is
Corrupt — a batch is write-once (the previous-batch field of
its first page excepted, and that field is link, not
content). -/
def readBatch (oc : OverflowChains) (head : PageId) :
    IO (Result BatchContents) := do
  if head == kNoPage then return .error errCorrupt
  -- The chain walk of readChain, specialised to a batch: the
  -- total length is the batch's own (its first page declares
  -- it), and the previous-batch link is read from the first
  -- page alongside.
  let mut bytes : ByteArray := ByteArray.empty
  let mut pages : Array PageId := #[]
  let mut previousBatchHead : PageId := 0
  let mut total : UInt64 := 0
  let mut first := true
  let mut current := head
  while current != kNoPage do
    match ← fetchImage oc.db.pool current with
    | .error e => return .error e
    | .ok img =>
      if !OverflowPage.isOverflowImage img then
        return .error errCorrupt
      if OverflowPage.kind img != kChainKindVersion then
        return .error errCorrupt
      if first then
        total := OverflowPage.totalLength img
        if total == 0 then return .error errCorrupt
        -- As in readChain: the batch's declared total comes
        -- from disk and must be plausible for this file
        -- before it sizes anything.
        let filePages ← oc.db.pageCount
        if total > filePages * kOverflowPayloadSize.toUInt64 then
          return .error errCorrupt
        previousBatchHead := OverflowPage.previousBatchHead img
        first := false
      else if OverflowPage.totalLength img != total then
        return .error errCorrupt
      bytes := bytes ++ OverflowPage.payload img
      if bytes.size.toUInt64 > total then return .error errCorrupt
      pages := pages.push current
      current := OverflowPage.nextPage img
      -- A batch's page count is bounded by its declared
      -- total, as in readChain: a next pointer that loops or
      -- runs long is damage, not a longer batch.
      if pages.size.toUInt64 >
          (total + kOverflowPayloadSize.toUInt64 - 1) /
            kOverflowPayloadSize.toUInt64 then
        return .error errCorrupt
  if bytes.size.toUInt64 != total then return .error errCorrupt
  -- Parse the record stream: fixed part, then the stored
  -- value bytes the fixed part implies. The stream must end
  -- exactly on a record boundary.
  let mut records : Array VersionRecord := #[]
  let mut pos : Nat := 0
  while pos < bytes.size do
    if bytes.size - pos < kRecordFixedSize then
      return .error errCorrupt
    let creator := loadU64 bytes (pos + kRecOffCreator)
    let deleter := loadU64 bytes (pos + kRecOffDeleter)
    let valueLength := loadU64 bytes (pos + kRecOffValueLength)
    let valueChainHead := loadU64 bytes (pos + kRecOffValueChainHead)
    let stored : Nat :=
      if valueChainHead == 0 then valueLength.toNat else 0
    pos := pos + kRecordFixedSize
    if bytes.size - pos < stored then return .error errCorrupt
    let value : ValueData :=
      { stored := bytes.extract pos (pos + stored),
        totalLength := valueLength, chainHead := valueChainHead }
    pos := pos + stored
    records := records.push { creator, deleter, value }
  return .ok { records, previousBatchHead, pages }

/-- Frees the chain at `head` (06 section 5.3): enumerates its
pages by walking the next pointers — stopping, not failing,
at the first page that is not a well-formed overflow page,
which is how the never-published tail of a partially written
chain presents — and marks each one Free in the page-kind
bookkeeping. The walk's page bound comes from the head page:
`ceil(its total length / page payload)` for a chain written
whole, or — for a streamed chain (flags bit 1), whose head
declares only its own cumulative length — the file's page
count (06 section 5.3's "Enumerating a chain from its head").
Idempotent: freeing the same chain twice, or a head of 0, is
a no-op success. The pages' bytes are not touched (no WAL, no
write). -/
def freeChain (oc : OverflowChains) (head : PageId) :
    IO (Result Unit) := do
  if head == kNoPage then return .ok ()
  -- Enumerate first, mark afterwards: the walk reads the
  -- pages, so a page must not be handed to any reuse before
  -- its successor is known (this phase never reuses, but the
  -- order is the one 06 section 5.3 prescribes).
  let mut pages : Array PageId := #[]
  let mut current := head
  let mut bound : Nat := 0  -- page-count bound from the head's total
  while current != kNoPage do
    match ← fetchImage oc.db.pool current with
    | .error e => return .error e
    | .ok img =>
      if !OverflowPage.isOverflowImage img then
        break  -- the unpublished tail of a partial chain
      if pages.isEmpty then
        -- The bound comes from the head page (06 section
        -- 5.3): a chain written whole declares its whole
        -- length there, but a streamed chain's head (flags
        -- bit 1) declares only the cumulative length of its
        -- own page — deriving the bound from it would free
        -- the head alone and leak the rest. For a streamed
        -- chain the bound is the file's page count, an
        -- absolute ceiling no chain in the file can exceed,
        -- so a cyclic walk still terminates.
        if OverflowPage.streamed img then
          let filePages ← oc.db.pageCount
          bound := filePages.toNat
        else
          bound := ((OverflowPage.totalLength img +
            kOverflowPayloadSize.toUInt64 - 1) /
            kOverflowPayloadSize.toUInt64).toNat
        if bound == 0 then break
      -- The bound is checked BEFORE the page joins the list:
      -- a chain longer than its head's declared total (a
      -- corrupt cycle, a next pointer looping back) stops the
      -- walk without the extra page ever being marked free.
      if pages.size >= bound then break
      pages := pages.push current
      current := OverflowPage.nextPage img
  for id in pages do
    oc.db.markPageFree id
  return .ok ()

end OverflowChains

end JomoDB
