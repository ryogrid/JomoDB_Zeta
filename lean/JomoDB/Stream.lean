/-
Stream — the streaming API (design-mvcc/08): the write path
(`Tx.streamPut` and the `PutStream` handle, the
`PutStreamState` of `src/core/stream_state.hpp`, and the
`ChainWriter` of `src/tree/overflow_chain.cpp` that the
stream assembles its value chain through) and the read
paths (`Tx.streamGet` / `Tx.streamScanRange` and the
`GetStream` / `ScanStream` handles, the `GetStreamState` /
`ScanStreamState` of the same header, and the
`ChainReader` the read paths serve chains through).

The state machine, as in tx.cpp: open takes the key's
exclusive lock (waiting, in put's order) and claims the
transaction's one-stream slot only once the lock is granted;
`write` accumulates the first `kValueInlineMax` bytes in the
inline prefix buffer and feeds every later byte to the chain
writer, enforcing the configured value limit on the running
total; `finish` publishes the chain's tail, stages the
result as an ordinary staged Put (inline bytes, or
chain-resident when the value overflowed), and applies it
now — unless an earlier unapplied entry for the key defers
it to commit by the contagion rule alone (08 section 2.4).
A mid-stream error, and abandonment of an unfinished
stream, abort the whole transaction (08 sections 1.2 and
2.5); the stream's chain is the abort procedure's property
from its first page on, registered in the transaction's
created chains as soon as that page exists (08 section 3.3).

Lean notes (see PORTING.md): tx.cpp is one translation
unit, so its file-local helpers serve the Tx methods and
the stream methods alike; the port splits the file across
`JomoDB/Tx.lean` and this module, so the helpers the stream
path shares (`checkUsable`, `acquireLock`, `mkCaptureSink`,
`applyPut`, the staging helpers) are module-visible in
Tx.lean rather than `private`. The C++ capture sink for a
stream publication is built over the stream state's scratch
write-set entry (`PutStreamState::sink_entry`), a
write-only entry nothing ever reads; the port builds the
sink over the write set's one-past-end index, whose
`modifyEntry` bounds check makes the entry's fields
unwritable — the same observable behaviour, with the
records chaining through the transaction state's `lastLsn`
exactly as in the C++. The slot's discard dereference
(tx.cpp's `discard_open_stream` setting the concrete
state's `open` flag through the slot's owner pointer) is
realised as the liveness check itself: a stream method
finds its stream live only while the transaction's slot
still names its owner token, which the terminal
transitions take before anything else runs, so a discarded
stream reports `TxNotActive` from its next call on, as in
the C++. The handle follows `Tx`'s parts pattern:
`Tx.streamPut` returns the state's `IO.Ref` (a `Type`
payload) and `PutStream.ofParts` assembles the handle.
-/
import JomoDB.PageDiff
import JomoDB.OverflowChain
import JomoDB.Tx

namespace JomoDB

-- ------------------------------------------------------------------
-- Stream owner tokens
-- ------------------------------------------------------------------

/-- The token supply for the one-stream slot's `owner`
(TxState's `StreamOwner`): minted one per stream state, as
the C++ takes the state object's address. Tokens are only
ever compared against the slot of the stream's own
transaction, so the supply needs no synchronisation beyond
this counter. -/
initialize nextStreamOwner : IO.Ref UInt64 ← IO.mkRef 1

/-- Mints the identity token of one stream state. -/
private def mintStreamOwner : IO StreamOwner := do
  let id ← nextStreamOwner.get
  nextStreamOwner.set (id + 1)
  return { id }

-- ------------------------------------------------------------------
-- ChainWriter (src/tree/overflow_chain.cpp; design-mvcc/08
-- section 3)
-- ------------------------------------------------------------------

/-- The chain writer's mutable state (the C++ class's
members), behind the reference the handle carries. -/
private structure ChainWriterState where
  /-- The current page's payload staging: at most
  `kOverflowPayloadSize` bytes, never more of the value. -/
  staging : ByteArray := ByteArray.empty
  /-- The chain's first page (kNoPage until the first
  flush). -/
  head : PageId := kNoPage
  /-- The flushed, not yet published page: publication lags
  one page, because a page's next pointer is set — and the
  page published — only when its successor is allocated. -/
  pending : PageId := kNoPage
  /-- Bytes in flushed pages (including the pending one). -/
  flushed : UInt64 := 0
  /-- Bytes appended so far. -/
  total : UInt64 := 0
  finished : Bool := false
  deriving Inhabited

/-- The incremental chain writer of design-mvcc/08 section
3: a stream_put assembles its value chain page by page as
the bytes arrive, instead of in one `writeChain` call.
Pages are allocated ONE at a time (the total is not known
when the stream starts, so the batch allocation of
`writeChain` is impossible), formatted with the streamed
bit (flags bit 1) and the cumulative-length convention, and
published through the caller's sink by the
first-publication PageImage rule — with publication lagging
one page: a page's next pointer is set when its successor
is allocated, and that is when the page is published;
`finish` publishes the tail. The writer retains one page of
staging and the head/tail PageIDs — never the value (08
section 2.2). The caller registers `head` in its
created chains when it first becomes nonzero (08 section
3.3), so a half-written chain is abort-cleanup property
from its first page on. -/
structure ChainWriter where
  /-- The chain layer's DbInner slice (the C++ `DbInner&`). -/
  db : ChainDb
  state : IO.Ref ChainWriterState

namespace ChainWriter

/-- Creates a writer over the chain layer's slice (the C++
constructor). -/
def new (db : ChainDb) : IO ChainWriter := do
  return { db, state := ← IO.mkRef {} }

/-- The chain's head PageID (kNoPage until the first page
is allocated). -/
def head (w : ChainWriter) : IO PageId := do
  return (← w.state.get).head

/-- Bytes appended so far (the chain's total length once
`finish` has run). -/
def total (w : ChainWriter) : IO UInt64 := do
  return (← w.state.get).total

/-- Publishes the pending page through the sink with its
next pointer set to `next` (0 for the tail, at finish). On
a sink failure the pending page stays pending: its pointer
was already set before the call, which is what the
caller's cleanup relies on. -/
private def publishPending (w : ChainWriter)
    (pageCreated : PageGuard → IO (Result Unit))
    (next : PageId) : IO (Result Unit) := do
  let pending := (← w.state.get).pending
  match ← w.db.pool.fetch pending .write with
  | .error e => return .error e
  | .ok guard =>
    guard.setBytes
      (OverflowPage.setNextPage (← guard.bytes) next)
    match ← pageCreated guard with
    | .error e =>
      guard.release
      return .error e
    | .ok () =>
      w.db.notePageKind pending .overflow .inUse
      guard.release
      w.state.modify fun s => { s with pending := kNoPage }
      return .ok ()

/-- Writes the staging buffer's page frame and makes it the
pending (flushed, unpublished) page, publishing the
previous pending page with its next pointer set to the
freshly allocated page. -/
private def flushPage (w : ChainWriter)
    (pageCreated : PageGuard → IO (Result Unit)) :
    IO (Result Unit) := do
  let st ← w.state.get
  match ← w.db.allocatePages 1 with
  | .error e => return .error e
  | .ok ids =>
  let id := ids[0]!
  -- The new page's frame is formatted FIRST, before its
  -- predecessor is published naming it. Publication still
  -- lags one page — this page is not published here, only
  -- formatted — but the order makes every failure below
  -- leave the chain in a state the cleanup walk of 06
  -- section 5.3 handles: a formatted page with a null next
  -- pointer is the unpublished tail, and the walk ends
  -- there having marked every page of the partial chain.
  if st.head == kNoPage then
    w.state.modify fun s => { s with head := id }
  match ← w.db.pool.newPage id .write with
  | .error e =>
    -- Nothing was formatted and nothing links here: hand
    -- the allocation straight back. (markPageFree is a set
    -- insert in the FSM, so this stays harmless even if a
    -- later walk reaches the page by another path.)
    w.db.markPageFree id
    if st.pending == kNoPage then
      w.state.modify fun s => { s with head := kNoPage }
    return .error e
  | .ok guard =>
    -- The cumulative length through this page (08 section
    -- 3.2): the bytes in the pages flushed before it plus
    -- this page's payload — final for this page the moment
    -- it is full, whatever the stream's eventual total.
    let cumulative :=
      st.flushed + st.staging.size.toUInt64
    guard.setBytes (OverflowPage.init kChainKindValue
      kNoPage cumulative st.staging 0 true)
    -- The frame must survive eviction unpublished: it is
    -- the only copy of these bytes until finish (or the
    -- next flush) publishes a successor-pointing
    -- predecessor — and its own publication is still to
    -- come. Dirty is what makes write-back preserve it;
    -- its page LSN is 0, a stamp no record owns, exactly
    -- as 08 section 3.2 prescribes.
    guard.markDirty
    w.db.notePageKind id .overflow .inUse
    -- Publication lags one page: allocating this page is
    -- what makes the pending page final — its next pointer
    -- names this page, and it is published now.
    if st.pending != kNoPage then
      match ← w.publishPending pageCreated id with
      | .error e =>
        guard.release
        -- The stream is aborting. The new page is a
        -- formatted unpublished tail (above); make sure the
        -- pending page names it, so the abort cleanup walk
        -- reaches and frees it. publishPending sets the
        -- pointer before the sink call that can fail, so
        -- this is normally already true — but if its own
        -- fetch failed first, the pointer was never
        -- written; set it here, and if even that fetch
        -- fails, free the tail on the spot (an unlinked
        -- page is one the walk cannot reach).
        match ← w.db.pool.fetch st.pending .write with
        | .error _ => w.db.markPageFree id
        | .ok link =>
          link.setBytes
            (OverflowPage.setNextPage (← link.bytes) id)
          link.release
        return .error e
      | .ok () => pure ()
    guard.release
    w.state.modify fun s =>
      { s with
        flushed := s.flushed + s.staging.size.toUInt64,
        staging := ByteArray.empty, pending := id }
    return .ok ()

/-- Appends bytes to the chain, flushing (and publishing
the predecessor of) each page as it fills. The sink's
publication operation is passed per call because the
transaction layer builds a fresh capture sink for each
stream call. Appending after `finish` is Corrupt, as in
the C++. -/
def append (w : ChainWriter)
    (pageCreated : PageGuard → IO (Result Unit))
    (bytes : ByteArray) : IO (Result Unit) := do
  if (← w.state.get).finished then
    return .error { error := .corrupt }
  w.state.modify fun s =>
    { s with total := s.total + bytes.size.toUInt64 }
  let mut pos : Nat := 0
  while pos < bytes.size do
    let staging := (← w.state.get).staging
    let room := kOverflowPayloadSize - staging.size
    let take := min room (bytes.size - pos)
    w.state.modify fun s =>
      { s with
        staging := s.staging ++ bytes.extract pos (pos + take) }
    pos := pos + take
    if (← w.state.get).staging.size == kOverflowPayloadSize then
      match ← w.flushPage pageCreated with
      | .error e => return .error e
      | .ok () => pure ()
  return .ok ()

/-- Flushes the final partial page (if any) and publishes
the tail page with a null next pointer; returns the
chain's head (kNoPage when nothing was ever appended). A
second `finish` returns the head again, as in the C++. -/
def finish (w : ChainWriter)
    (pageCreated : PageGuard → IO (Result Unit)) :
    IO (Result PageId) := do
  let st ← w.state.get
  if st.finished then return .ok st.head
  if !st.staging.isEmpty then
    match ← w.flushPage pageCreated with
    | .error e => return .error e
    | .ok () => pure ()
  if (← w.state.get).pending != kNoPage then
    match ← w.publishPending pageCreated kNoPage with
    | .error e => return .error e
    | .ok () => pure ()
  w.state.modify fun s => { s with finished := true }
  return .ok (← w.state.get).head

end ChainWriter

-- ------------------------------------------------------------------
-- ChainReader (src/tree/overflow_chain.cpp; design-mvcc/08
-- sections 4.2 and 5.2)
-- ------------------------------------------------------------------

/-- The chain reader's mutable state (the C++ class's
members), behind the reference the reader carries. -/
private structure ChainReaderState where
  /-- The chain's first page. -/
  head : PageId := kNoPage
  /-- The chain's total length, as declared by its owner. -/
  total : UInt64 := 0
  /-- The chain kind every page must carry. -/
  kind : UInt16 := 0
  /-- Bytes served so far. -/
  served : UInt64 := 0
  /-- The index of the page `payload` holds. -/
  pageIndex : UInt64 := 0
  /-- The page `payload` was copied from. -/
  current : PageId := kNoPage
  /-- The successor named by that page. -/
  next : PageId := kNoPage
  /-- The current page's payload, copied out under its
  fetch: at most `kOverflowPayloadSize` bytes. -/
  payload : ByteArray := ByteArray.empty
  /-- The read position within `payload`. -/
  pageOffset : Nat := 0
  loaded : Bool := false
  deriving Inhabited

/-- The streaming strict reader over one chain
(design-mvcc/08 sections 4.2 and 5.2): serves the chain's
bytes in order through a forward-only cursor, one page at
a time — fetch a page, copy its payload out, unpin — with
`readChain`'s strictness applied per page as it is
reached: kind, the total-length field (by the cumulative
formula when the page's streamed bit is set, by equality
otherwise), the payload length the page's position
implies, and the next pointer's nullness exactly on the
last page. Any deviation is Corrupt, and the walk is
bounded by `ceil(total / kOverflowPayloadSize)` pages (06
section 7) — the page count the per-page checks are made
against. Deferred here from the overflow task, beside the
`ChainWriter`, as that task recorded. -/
structure ChainReader where
  /-- The chain layer's DbInner slice (the C++ `DbInner&`). -/
  db : ChainDb
  state : IO.Ref ChainReaderState

namespace ChainReader

/-- Creates a reader over the chain at `head` whose total
length is `totalLength`, every page of which must carry
`kind` (the C++ constructor). -/
def new (db : ChainDb) (head : PageId) (totalLength : UInt64)
    (kind : UInt16) : IO ChainReader := do
  let state ← IO.mkRef
    ({ head, total := totalLength, kind } : ChainReaderState)
  return { db, state }

/-- The chain's total length (the C++ `size()`). -/
def size (r : ChainReader) : IO UInt64 := do
  return (← r.state.get).total

/-- Bytes served so far (the C++ `position()`). -/
def position (r : ChainReader) : IO UInt64 := do
  return (← r.state.get).served

/-- Fetches and validates the page at the cursor's page
index, copying its payload into the state. -/
private def loadPage (r : ChainReader) : IO (Result Unit) := do
  let st ← r.state.get
  let id := if st.loaded then st.next else st.head
  match ← r.db.pool.fetch id .read with
  | .error e => return .error e
  | .ok guard =>
    let img ← guard.bytes
    guard.release
    if !OverflowPage.isOverflowImage img then
      return .error { error := .corrupt }
    if OverflowPage.kind img != st.kind then
      return .error { error := .corrupt }
    -- The total-length field, by the page's own convention
    -- (06 section 2.1, 08 section 3.2) — the same check
    -- readChain applies.
    let expectedTotal :=
      if OverflowPage.streamed img then
        min st.total
          ((st.pageIndex + 1) * kOverflowPayloadSize.toUInt64)
      else
        st.total
    if OverflowPage.totalLength img != expectedTotal then
      return .error { error := .corrupt }
    let pageCount :=
      (st.total + kOverflowPayloadSize.toUInt64 - 1) /
        kOverflowPayloadSize.toUInt64
    let last := st.pageIndex + 1 == pageCount
    let expectedPayload :=
      if last then
        st.total - st.pageIndex * kOverflowPayloadSize.toUInt64
      else
        kOverflowPayloadSize.toUInt64
    if (OverflowPage.payloadLength img).toUInt64 !=
        expectedPayload then
      return .error { error := .corrupt }
    if last then
      if OverflowPage.nextPage img != kNoPage then
        return .error { error := .corrupt }
    else
      if OverflowPage.nextPage img == kNoPage then
        return .error { error := .corrupt }
    r.state.modify fun s => { s with
      payload := OverflowPage.payload img, current := id,
      next := OverflowPage.nextPage img, pageOffset := 0,
      loaded := true }
    return .ok ()

/-- Serves the next bytes of the chain: up to `dstSize`
bytes, fewer at the chain's end, and an empty array once
the chain is exhausted. (The C++ fills a caller span and
returns the count copied; the port returns the bytes
themselves, whose size is that count.) -/
def read (r : ChainReader) (dstSize : Nat) :
    IO (Result ByteArray) := do
  let mut out := ByteArray.empty
  while out.size < dstSize &&
      (← r.state.get).served < (← r.state.get).total do
    let st ← r.state.get
    if !st.loaded || st.pageOffset == st.payload.size then
      if st.loaded then
        r.state.modify fun s =>
          { s with pageIndex := s.pageIndex + 1 }
      match ← r.loadPage with
      | .error e => return .error e
      | .ok () => pure ()
    let st ← r.state.get
    let take :=
      min (dstSize - out.size) (st.payload.size - st.pageOffset)
    out := out ++
      st.payload.extract st.pageOffset (st.pageOffset + take)
    r.state.modify fun s => { s with
      pageOffset := s.pageOffset + take,
      served := s.served + take.toUInt64 }
  return .ok out

end ChainReader

-- ------------------------------------------------------------------
-- The put stream's state (src/core/stream_state.hpp)
-- ------------------------------------------------------------------

/-- A put stream's state (08 section 2): the assembly is the
inline prefix buffer while the value might still land
inline, and a ChainWriter once the total crosses
kValueInlineMax — the two bounded buffers and the running
total are all the transaction retains, never the value (08
section 6.1). The C++ state borrows the transaction's
TxState; the port's handle carries the Tx beside this
state, which is the same tie. The C++ scratch sink entry
(`sink_entry`) has no field here — see the module comment
for its one-past-end rendering. -/
structure PutStreamState where
  /-- The slot identity token, minted at open (see
  `mintStreamOwner`): stored here and in the transaction's
  stream slot, as the C++ stores the state object's address
  in the slot. -/
  owner : StreamOwner
  /-- The stream's key (the slot carries its own copy for
  the same-key exclusion). -/
  key : ByteArray := ByteArray.empty
  /-- True while the stream holds the transaction's stream
  slot and has not finished. The terminal transitions clear
  the slot (through the owner token — see `streamLive`);
  every method consults it first. -/
  «open» : Bool := true
  /-- The first kValueInlineMax bytes, accumulated while
  the value can still be stored inline; they become the
  chain's first payload bytes when the writer is created. -/
  «prefix» : ByteArray := ByteArray.empty
  /-- The incremental chain writer, created by the write
  that takes the total past kValueInlineMax. -/
  writer : Option ChainWriter := none
  /-- The writer's head is in the transaction's
  createdChains (registered at its first page, 08 section
  3.3). -/
  chainRegistered : Bool := false
  /-- Bytes accepted by write() so far. -/
  total : UInt64 := 0
  /-- The fixed stream-state charge of 07 section 2 (the
  prefix and assembly buffers, as bookkeeping). -/
  charge : MemoryCharge := {}

/-- The `Type` parts of an opened put stream: everything
`Tx.streamPut`'s IO phase produces. The handle itself
lives in `Type 1` (it carries the `Tx`), and `IO` actions
in this toolchain return only `Type` payloads — so the IO
phase returns the parts and `PutStream.ofParts` assembles
the handle purely, as with `Tx.begin`. -/
structure PutStreamParts where
  /-- The stream's state, behind its reference (the C++
  `std::unique_ptr<PutStreamState>`). -/
  state : IO.Ref PutStreamState

/-- A streamed write of one key's value (C++ `PutStream`):
the transaction plus the stream state. Move-only in the
C++; the port's counterpart of the destructor is
`PutStream.destroy`, called explicitly. -/
structure PutStream where
  tx : Tx
  state : IO.Ref PutStreamState

-- ------------------------------------------------------------------
-- Open checks and liveness
-- ------------------------------------------------------------------

/-- The checks every stream open runs, in the order of 08
section 1.2 (tx.cpp's `check_stream_open`): the key
argument is valid (the configured limit first, as in put —
an oversized key is KeyTooLarge, an empty one
InvalidArgument); the one-stream slot is empty. Each runs
before any state changes, and the slot is claimed only
when the open succeeds. -/
private def checkStreamOpen (db : TxDb) (s : TxState)
    (key : ByteArray) : Result Unit :=
  if key.size.toUInt64 > db.config.storage_max_key_bytes then
    .error { error := .keyTooLarge }
  else
    match validateKeyArg key false with
    | .error e => .error e
    | .ok () =>
      if s.streamSlot.kind != .empty then
        .error { error := .invalidArgument }
      else
        .ok ()

/-- Whether the stream is live in its transaction: its own
open flag is set, the transaction's slot still names its
owner, and the transaction is active. This is the C++
methods' pair of checks (`state_->open`, then the
transaction's phase): the slot term is the discard
dereference's observable content — the terminal
transitions take the slot before anything else, marking
the stream closed through the token, exactly when the C++
marks it through the pointer (see the module comment).
Every failure of this check reports `TxNotActive`. -/
private def streamLive (st : PutStreamState) (s : TxState) :
    Bool :=
  st.«open» && s.streamSlot.owner == some st.owner && s.isActive

-- ------------------------------------------------------------------
-- Assembly (design-mvcc/08 section 2.2)
-- ------------------------------------------------------------------

/-- The assembly of 08 section 2.2 behind `PutStream.write`:
the inline prefix buffer first; the write that takes the
total past kValueInlineMax creates the chain writer and
feeds it the buffered prefix, and every later byte goes to
the writer. The chain's head is registered in the
transaction's createdChains after the append attempt that
lands its first page (08 section 3.3) — on failure as well
as on success, mirroring applyPut's registration before
its result is checked: an append that allocated pages and
then failed has still created a partial chain, and
registration is what makes it abort-cleanup property. The
caller has already enforced the length limit and charged
the transient copy; a failure here is a storage error, and
the caller aborts the transaction (08 section 2.5). The
capture sink is built per append over the scratch entry —
the write set's one-past-end index (see the module
comment). -/
private def streamWriteBytes (tx : Tx)
    (streamRef : IO.Ref PutStreamState) (chunk : ByteArray) :
    IO (Result Unit) := do
  let db := tx.db
  let stateRef := tx.state
  let registerHead : IO Unit := do
    let st ← streamRef.get
    if !st.chainRegistered then
      if let some writer := st.writer then
        let head ← writer.head
        if head != kNoPage then
          stateRef.modify fun s =>
            { s with createdChains := s.createdChains.push head }
          streamRef.modify fun s =>
            { s with chainRegistered := true }
  let st ← streamRef.get
  let mut rest := chunk
  if st.writer.isNone then
    let room := kValueInlineMax - st.«prefix».size
    let take := min room chunk.size
    streamRef.modify fun s =>
      { s with
        «prefix» := s.«prefix» ++ chunk.extract 0 take,
        total := s.total + take.toUInt64 }
    rest := chunk.extract take chunk.size
    if rest.isEmpty then return .ok ()
    let writer ← ChainWriter.new db.treeDb.chainDb
    streamRef.modify fun s => { s with writer := some writer }
    let (sink, _) ← mkCaptureSink db stateRef
      (← stateRef.get).writeSet.size .update 0
    let prefixBytes := (← streamRef.get).«prefix»
    match ← writer.append sink.pageCreated prefixBytes with
    | .error e =>
      registerHead
      return .error e
    | .ok () => pure ()
    registerHead
    streamRef.modify fun s =>
      { s with «prefix» := ByteArray.empty }
  let st ← streamRef.get
  match st.writer with
  | none => return .ok ()  -- unreachable: created above
  | some writer =>
    let (sink, _) ← mkCaptureSink db stateRef
      (← stateRef.get).writeSet.size .update 0
    match ← writer.append sink.pageCreated rest with
    | .error e =>
      registerHead
      return .error e
    | .ok () => pure ()
    registerHead
    streamRef.modify fun s =>
      { s with total := s.total + rest.size.toUInt64 }
    return .ok ()

-- ------------------------------------------------------------------
-- Installation staging (design-mvcc/08 section 2.4)
-- ------------------------------------------------------------------

/-- Stages the result of a finished stream_put (08 section
2.4): an ordinary staged Put entry whose payload is the
stream's prefix bytes (an inline-sized value) or the chain
the stream wrote (chain-resident — the entry names the
chain instead of staged bytes or a spill reference, and
carries no payload charge, 08 section 6.1). The key
follows the ordinary staging rules (memory-resident, or a
key-only spill record at or above the granularity).
Deferral is the contagion rule alone, exactly as 08
section 2.4 states it: the entry defers iff the key
already has an unapplied staged entry. Returns the staged
entry's index. Charges taken for an entry that fails to
stage are discharged again before the error returns — the
C++ entry is a local there, and its RAII charges release
on destruction. -/
private def stageStreamed (tx : Tx) (key : ByteArray)
    (inlineBytes : ByteArray) (chainHead : PageId)
    (total : UInt64) : IO (Result Nat) := do
  let db := tx.db
  let stateRef := tx.state
  let budget := db.budget
  match ← findLatestStaged stateRef key with
  | .error e => return .error e
  | .ok latest =>
  let contagion ← match latest with
    | some index =>
      pure !(← stateRef.get).stagedWrites[index]!.applied
    | none => pure false
  let descriptorCharge ← budget.charge kStagedEntryChargeBytes
  let mut entry : StagedWrite :=
    { kind := .put, keyHash := TxState.hashKey key,
      descriptorCharge := descriptorCharge }
  if key.size.toUInt64 >= kSpillGranularityBytes then
    match ← ensureSpillFile db stateRef with
    | .error e =>
      let _ ← budget.discharge descriptorCharge
      return .error e
    | .ok () => pure ()
    match ← spillAppendKeyOnly stateRef key with
    | .error e =>
      let _ ← budget.discharge descriptorCharge
      return .error e
    | .ok r => entry := { entry with keyRef := some r }
  else
    let keyCharge ← budget.charge key.size.toUInt64
    entry := { entry with key := key, keyCharge := keyCharge }
  if chainHead != 0 then
    entry := { entry with
               valueChainHead := some chainHead,
               valueChainLength := total }
  else
    let valueCharge ← budget.charge inlineBytes.size.toUInt64
    entry := { entry with
               value := inlineBytes,
               valueCharge := valueCharge }
  entry := { entry with deferred := contagion }
  let s ← stateRef.get
  let (s', index) := TxState.pushStaged s entry
  stateRef.set s'
  return .ok index

-- ------------------------------------------------------------------
-- The open (Tx::stream_put)
-- ------------------------------------------------------------------

namespace Tx

/-- `Tx::stream_put`: opens a streamed write of `key`'s
value. The checks of 08 sections 1.2–1.3 run first; then
the exclusive key lock, waiting, in exactly put's order
(08 section 2.1: the lock precedes any tree operation, and
the slot is claimed only when the lock is granted and the
stream created). A transaction that already holds the
key's lock proceeds without waiting, as put does. A failed
lock wait aborts the transaction, as in put, and reports
through the same mapping. The first-committer-wins check
runs at open, under the just-granted lock and before the
slot is claimed (design-mvcc/09 section 2.5, OD-F3): a
conflict aborts the transaction whole, before any byte is
streamed. Returns the stream's parts;
`PutStream.ofParts` assembles the handle. -/
def streamPut (tx : Tx) (key : ByteArray) :
    IO (Result PutStreamParts) := do
  let db := tx.db
  let stateRef := tx.state
  match ← checkUsable db stateRef with
  | .error e => return .error e
  | .ok () => pure ()
  match checkStreamOpen db (← stateRef.get) key with
  | .error e => return .error e
  | .ok () => pure ()
  let lock ← acquireLock db stateRef key .exclusive
  if lock != .granted then
    let _ ← tx.abortTransaction
    return .error { error := lockFailureError lock }
  -- The FCW check at open (design-mvcc/09 section 2.5):
  -- the lock is held from here to the transaction's
  -- terminal transition, so the head read now still holds
  -- at finish — the re-check inside applyPut there is a
  -- backstop that cannot fire. Failing here costs one head
  -- read and no chain pages, instead of discovering the
  -- conflict after the whole value has streamed. (The C++
  -- reads the head through a fresh `Tree` over the inner;
  -- the port's is `db.tree`, the same construction.)
  match ← db.tree.headState key with
  | .error e =>
    let _ ← tx.abortTransaction
    return .error e
  | .ok hs =>
    match ← checkWriteConflict db (← stateRef.get) hs true with
    | .error e =>
      let _ ← tx.abortTransaction
      return .error e
    | .ok () => pure ()
  let owner ← mintStreamOwner
  let charge ← db.budget.charge kPutStreamChargeBytes
  let streamRef ← IO.mkRef
    { owner := owner, key := key, charge := charge :
      PutStreamState }
  stateRef.modify fun s =>
    { s with streamSlot :=
      { kind := .put, key := key, owner := some owner } }
  return .ok { state := streamRef }

end Tx

-- ------------------------------------------------------------------
-- The stream's operations (PutStream methods)
-- ------------------------------------------------------------------

namespace PutStream

/-- Assembles the stream handle from `Tx.streamPut`'s
parts. -/
def ofParts (tx : Tx) (parts : PutStreamParts) : PutStream :=
  { tx := tx, state := parts.state }

/-- Bytes accepted by `write` so far. -/
def bytesWritten (ps : PutStream) : IO UInt64 := do
  return (← ps.state.get).total

/-- Appends `chunk` to the value. The whole span is
consumed or the call fails; there are no partial writes.
An empty span is a no-op success. The length limit is
enforced on the running total (08 section 2.3): the write
that would cross it accepts none of its bytes and — a
mid-stream error — aborts the transaction (08 section
2.5). The bytes a write call passes through are a
transient operation copy, charged while the call runs (08
section 6.1). -/
def write (ps : PutStream) (chunk : ByteArray) :
    IO (Result Unit) := do
  let st ← ps.state.get
  let s ← ps.tx.state.get
  if !streamLive st s then
    return .error { error := .txNotActive }
  if chunk.isEmpty then return .ok ()
  if st.total + chunk.size.toUInt64 >
      ps.tx.db.config.storage_max_value_bytes then
    let _ ← ps.tx.abortTransaction
    return .error { error := .valueTooLarge }
  let hold ← ps.tx.db.budget.charge chunk.size.toUInt64
  let written ← streamWriteBytes ps.tx ps.state chunk
  match written with
  | .error e =>
    let _ ← ps.tx.abortTransaction
    let _ ← ps.tx.db.budget.discharge hold
    return .error e
  | .ok () =>
    let _ ← ps.tx.db.budget.discharge hold
    return .ok ()

/-- Ends the value and installs it as the transaction's
write of the key, as a put at this point in the operation
order would (08 section 2.4). The chain's tail page is
published first: the chain is complete before anything
references it, in 06 section 3.3's order. Installation is
put's second half — the staged entry is created at this
point in the operation order, and applies now, unless an
earlier unapplied entry for the key defers it to commit
(the staged entry then carries the streamed value
chain-resident, and the commit path installs it in
operation order). After a successful finish the stream is
spent: further calls report TxNotActive, and the slot is
released. A failed finish aborts the transaction (and the
abort discards the stream). -/
def finish (ps : PutStream) : IO (Result Unit) := do
  let st ← ps.state.get
  let s ← ps.tx.state.get
  if !streamLive st s then
    return .error { error := .txNotActive }
  let db := ps.tx.db
  let stateRef := ps.tx.state
  let mut chainHead : PageId := 0
  if let some writer := st.writer then
    let (sink, _) ← mkCaptureSink db stateRef
      (← stateRef.get).writeSet.size .update 0
    let finished ← writer.finish sink.pageCreated
    -- Registration follows the attempt, success or failure
    -- (as in streamWriteBytes): a finish that allocated
    -- the tail page and then failed to publish it has
    -- still created the chain's last page, and the abort
    -- below can only free what createdChains names.
    if !(← ps.state.get).chainRegistered then
      let head ← writer.head
      if head != kNoPage then
        stateRef.modify fun s =>
          { s with createdChains := s.createdChains.push head }
        ps.state.modify fun s =>
          { s with chainRegistered := true }
    match finished with
    | .error e =>
      let _ ← ps.tx.abortTransaction
      return .error e
    | .ok head => chainHead := head
  let st ← ps.state.get
  let inlineBytes := st.«prefix»
  match ← stageStreamed ps.tx st.key inlineBytes chainHead
      st.total with
  | .error e =>
    let _ ← ps.tx.abortTransaction
    return .error e
  | .ok index =>
  let entry := (← stateRef.get).stagedWrites[index]!
  if !entry.deferred then
    let payload : PutPayload :=
      { memory := inlineBytes, valueSize := st.total,
        keySpill := entry.keyRef, valueChain := chainHead }
    match ← applyPut db stateRef st.key payload with
    | .error e =>
      let _ ← ps.tx.abortTransaction
      return .error e
    | .ok () => pure ()
    -- The value's bytes now live in pages and the WAL (or
    -- in the chain the stream wrote): release its staging
    -- charge and clear the entry's payload home, as in
    -- Tx.put. A chain-resident entry's chain stays in
    -- createdChains (the cell names it now; abort
    -- cleanup's freeing of created chains remains sound
    -- because this entry's write-set entry undoes the
    -- cell first).
    let entry := (← stateRef.get).stagedWrites[index]!
    let _ ← db.budget.discharge entry.valueCharge
    let updated : StagedWrite :=
      { entry with
        applied := true, value := ByteArray.empty,
        valueCharge := MemoryCharge.discharged,
        valueChainHead := none, valueChainLength := 0 }
    stateRef.modify fun s =>
      { s with stagedWrites :=
          s.stagedWrites.set! index updated }
  -- A successful finish spends the stream and releases
  -- the slot; a failed one aborted the transaction above
  -- (and the abort discarded the stream).
  ps.state.modify fun s => { s with «open» := false }
  stateRef.modify fun s => TxState.releaseStreamSlot s st.owner
  return .ok ()

/-- The abandonment of design-mvcc/08 section 1.2
(tx.cpp's `abandon_unfinished`): a put stream destroyed
while unfinished and its transaction still active runs
the transaction's abort procedure. A finished stream and
a stream whose transaction already ended are inert. -/
def abandonUnfinished (ps : PutStream) : IO Unit := do
  let st ← ps.state.get
  if !st.«open» then return
  ps.state.modify fun s => { s with «open» := false }
  ps.tx.state.modify fun s =>
    TxState.releaseStreamSlot s st.owner
  if (← ps.tx.state.get).isActive then
    let _ ← ps.tx.abortTransaction

/-- The destructor's counterpart (~PutStream): an
unfinished stream abandons (aborting its transaction);
the stream state's fixed charge is then released, as the
C++ state's RAII charge is when the state object is
destroyed. -/
def destroy (ps : PutStream) : IO Unit := do
  ps.abandonUnfinished
  let st ← ps.state.get
  let _ ← ps.tx.db.budget.discharge st.charge
  ps.state.modify fun s =>
    { s with charge := MemoryCharge.discharged }

end PutStream

-- ------------------------------------------------------------------
-- Read-stream liveness (shared by the get and scan streams)
-- ------------------------------------------------------------------

/-- Whether a read stream is live in its transaction: its
own open flag is set, the transaction's slot still names
its owner, and the transaction is active — `streamLive`
for the read states (whose fields differ from the put
state's only in what they carry). This is the C++ methods'
pair of checks (`state_->open`, then the transaction's
phase), with the slot term realising the discard
dereference, exactly as for the put stream: the terminal
transitions take the slot before anything else runs, so a
discarded read stream reports `TxNotActive` from its next
call on. The accessors that check only `open` in the C++
(`key_size` / `value_size`) use this too: a discarded
stream's C++ state has `open` cleared by the discard
itself, so the observable answers agree. -/
private def readStreamLive (openFlag : Bool)
    (owner : StreamOwner) (s : TxState) : Bool :=
  openFlag && s.streamSlot.owner == some owner && s.isActive

/-- `memcmp` ordering over two byte strings: the first
differing byte decides (as unsigned bytes), then the
shorter string sorts first. (The same function the tree
layer, TxState and Tx keep privately.) -/
private def byteCompare (a b : ByteArray) : Int := Id.run do
  let n := min a.size b.size
  for i in [0:n] do
    if a[i]! != b[i]! then
      return if a[i]! < b[i]! then -1 else 1
  if a.size < b.size then return -1
  if a.size > b.size then return 1
  return 0

-- ------------------------------------------------------------------
-- The get stream's state (src/core/stream_state.hpp)
-- ------------------------------------------------------------------

/-- Which of the visible value's four homes a get stream is
bound to (`GetStreamState::Source`). -/
inductive GetStreamSource where
  | bytes
  | stagedBytes
  | spill
  | chain
  deriving DecidableEq, Inhabited

/-- A get stream's state (08 section 4): the binding made
at open — one of the visible value's four homes — plus the
forward cursor. Nothing is pinned and no latch is held
between calls; the transaction's own liveness is the pin
(08 section 4.3). The C++ state borrows the transaction's
TxState; the port's handle carries the Tx beside this
state, which is the same tie. -/
structure GetStreamState where
  /-- The slot identity token, minted at open (see
  `mintStreamOwner`). -/
  owner : StreamOwner
  /-- True while the stream holds the transaction's stream
  slot and has not been closed. The terminal transitions
  clear the slot (through the owner token — see
  `readStreamLive`); every method consults it first. -/
  «open» : Bool := true
  /-- The bound value's total length, fixed at open. -/
  size : UInt64 := 0
  /-- Bytes served so far. -/
  served : UInt64 := 0
  source : GetStreamSource := .bytes
  /-- `bytes` source: the value's bytes, copied out at open
  (an inline value — a cell's or a batch record's stored
  bytes). -/
  bytes : ByteArray := ByteArray.empty
  /-- `stagedBytes` source: the unapplied staged entry
  whose memory copy is served in place (08 section 4.1).
  The index is stable for the stream's life: staged
  entries are never erased except a just-staged delete
  discarding itself (always the last entry), and the bound
  entry applies only on the commit path, which closes read
  streams before its apply phase. -/
  stagedIndex : Nat := 0
  /-- `spill` source: the staged entry's spill record,
  served by sequential pread at increasing offsets. -/
  spillRef : SpillReference := {}
  /-- `chain` source: the value's overflow chain, served
  through the streaming strict reader (a committed
  version's chain, or a chain-resident staged entry's). -/
  reader : Option ChainReader := none
  /-- The fixed stream-state charge of 07 section 2. -/
  charge : MemoryCharge := {}

/-- The `Type` parts of an opened get stream: everything
`Tx.streamGet`'s IO phase produces (see `PutStreamParts`). -/
structure GetStreamParts where
  state : IO.Ref GetStreamState

/-- A streamed read of the value visible to the owning
transaction (C++ `GetStream`): the transaction plus the
stream state. Move-only in the C++; the port's counterpart
of the destructor is `GetStream.destroy`, called
explicitly. -/
structure GetStream where
  tx : Tx
  state : IO.Ref GetStreamState

-- ------------------------------------------------------------------
-- The open (Tx::stream_get)
-- ------------------------------------------------------------------

namespace Tx

/-- `Tx::stream_get`: opens a streamed read of the value
visible to this transaction for `key`. Resolution is
exactly `get`'s (08 section 4.1): the transaction's own
staged writes first, and only when no unapplied staged
entry decides the key, the snapshot walk — made here, at
open, and never revisited. A staged Delete, and a key with
no visible version, answer `NotFound` with no stream
created and the slot never claimed; the transaction
continues either way, as with `get`. A storage failure in
the resolution aborts the transaction, as `get`'s does. -/
def streamGet (tx : Tx) (key : ByteArray) :
    IO (Result GetStreamParts) := do
  let db := tx.db
  let stateRef := tx.state
  match ← checkUsable db stateRef with
  | .error e => return .error e
  | .ok () => pure ()
  match checkStreamOpen db (← stateRef.get) key with
  | .error e => return .error e
  | .ok () => pure ()
  let mut source : GetStreamSource := .bytes
  let mut size : UInt64 := 0
  let mut bytes : ByteArray := ByteArray.empty
  let mut stagedIndex : Nat := 0
  let mut spillRef : SpillReference := {}
  let mut reader : Option ChainReader := none
  let mut bound := false
  match ← findLatestStaged stateRef key with
  | .error e =>
    let _ ← tx.abortTransaction
    return .error e
  | .ok latest =>
    if let some index := latest then
      let entry := (← stateRef.get).stagedWrites[index]!
      if !entry.applied then
        if entry.kind = .delete then
          return .error { error := .notFound }
        if let some head := entry.valueChainHead then
          source := .chain
          reader := some (← ChainReader.new db.treeDb.chainDb
            head entry.valueChainLength kChainKindValue)
          size := entry.valueChainLength
        else if let some r := entry.valueRef then
          source := .spill
          spillRef := r
          size := r.valueLength
        else
          source := .stagedBytes
          stagedIndex := index
          size := entry.value.size.toUInt64
        bound := true
  if !bound then
    let s ← stateRef.get
    match ← db.versionStore.resolve s.id s.snapshot key with
    | .error e =>
      let _ ← tx.abortTransaction
      return .error e
    | .ok none => return .error { error := .notFound }
    | .ok (some visible) =>
      size := visible.totalLength
      if visible.chainHead == 0 then
        source := .bytes
        bytes := visible.stored
      else
        source := .chain
        reader := some (← ChainReader.new db.treeDb.chainDb
          visible.chainHead visible.totalLength
          kChainKindValue)
  let owner ← mintStreamOwner
  let charge ← db.budget.charge kReadStreamChargeBytes
  let streamRef ← IO.mkRef
    { owner, size, source, bytes, stagedIndex, spillRef,
      reader, charge : GetStreamState }
  stateRef.modify fun s =>
    { s with streamSlot := { kind := .get, owner := some owner } }
  return .ok { state := streamRef }

end Tx

-- ------------------------------------------------------------------
-- The get stream's operations (GetStream methods)
-- ------------------------------------------------------------------

namespace GetStream

/-- Assembles the stream handle from `Tx.streamGet`'s
parts. -/
def ofParts (tx : Tx) (parts : GetStreamParts) : GetStream :=
  { tx := tx, state := parts.state }

/-- The visible version's total value length, fixed when
the stream opened. The C++ accessor consults nothing but
the state — no liveness check — and neither does this. -/
def size (gs : GetStream) : IO UInt64 := do
  return (← gs.state.get).size

/-- Serves the next bytes of the value: up to `dstSize`
bytes, fewer at the value's end, and an empty array once
the value is exhausted. There is no way to move
backwards. (The C++ fills a caller span and returns the
count copied; the port returns the bytes themselves, whose
size is that count.) An empty request is a no-op success.
The bytes pass through the call: a transient operation
copy, charged while it runs (08 section 6.1). A
storage-class failure aborts the transaction before the
error is returned (08 sections 2.5 and 4.4). -/
def read (gs : GetStream) (dstSize : Nat) :
    IO (Result ByteArray) := do
  let st ← gs.state.get
  let s ← gs.tx.state.get
  if !readStreamLive st.«open» st.owner s then
    return .error { error := .txNotActive }
  if dstSize == 0 then return .ok ByteArray.empty
  let db := gs.tx.db
  let stateRef := gs.tx.state
  let hold ← db.budget.charge dstSize.toUInt64
  -- The serving match yields its result as the inner do
  -- block's value (a `return` there would leave the
  -- function, skipping the discharge below — the C++ hold
  -- is an RAII guard, released on every exit).
  let result : Result ByteArray ← do
    match st.source with
    | .bytes | .stagedBytes =>
      let bytes ←
        if st.source = .bytes then
          pure st.bytes
        else
          pure (← stateRef.get).stagedWrites[st.stagedIndex]!.value
      let n := min dstSize (bytes.size - st.served.toNat)
      let out :=
        bytes.extract st.served.toNat (st.served.toNat + n)
      gs.state.modify fun x =>
        { x with served := x.served + n.toUInt64 }
      pure (.ok out)
    | .spill =>
      let remaining := st.size - st.served
      let n := min dstSize remaining.toNat
      if n == 0 then
        pure (.ok ByteArray.empty)
      else
        match (← stateRef.get).spillFile with
        | none =>
          let _ ← gs.tx.abortTransaction
          pure (.error { error := .io })
        | some sf =>
          match ← sf.readValueAt st.spillRef st.served n with
          | .error e =>
            let _ ← gs.tx.abortTransaction
            pure (.error e)
          | .ok out =>
            gs.state.modify fun x =>
              { x with served := x.served + n.toUInt64 }
            pure (.ok out)
    | .chain =>
      match st.reader with
      | none => pure (.ok ByteArray.empty)  -- unreachable
      | some reader =>
        match ← reader.read dstSize with
        | .error e =>
          let _ ← gs.tx.abortTransaction
          pure (.error e)
        | .ok out =>
          gs.state.modify fun x =>
            { x with served := x.served + out.size.toUInt64 }
          pure (.ok out)
  let _ ← db.budget.discharge hold
  return result

/-- Releases the transaction's stream slot early.
Idempotent; `destroy` does the same. Infallible and silent
at any point, including mid-value: abandoning a read
leaves nothing behind (08 section 4.4). -/
def close (gs : GetStream) : IO Unit := do
  let st ← gs.state.get
  if !st.«open» then return
  gs.state.modify fun s => { s with «open» := false }
  gs.tx.state.modify fun s =>
    TxState.releaseStreamSlot s st.owner

/-- The destructor's counterpart (~GetStream): closes the
stream, silently; the stream state's fixed charge is then
released, as the C++ state's RAII charge is when the state
object is destroyed. -/
def destroy (gs : GetStream) : IO Unit := do
  gs.close
  let st ← gs.state.get
  let _ ← gs.tx.db.budget.discharge st.charge
  gs.state.modify fun s =>
    { s with charge := MemoryCharge.discharged }

end GetStream

-- ------------------------------------------------------------------
-- The scan stream's state (src/core/stream_state.hpp)
-- ------------------------------------------------------------------

/-- One byte-string source of a scan entry — its key or its
value (08 section 5.2) — served sequentially from wherever
the string lives, never assembled whole: held head bytes
(the whole string when short, or a chained key's stored
prefix), an optional remainder chain behind them, a spill
record read by pread, or a staged entry's memory copy. -/
structure ScanByteSource where
  total : UInt64 := 0
  served : UInt64 := 0
  head : ByteArray := ByteArray.empty
  /-- The remainder after `head`, when the string is
  chained. -/
  rest : Option ChainReader := none
  /-- The spill record, when the string is spill-resident. -/
  spill : Option SpillReference := none
  /-- The spill record's key, not its value. -/
  spillIsKey : Bool := false
  /-- A staged entry whose memory-resident value is served
  in place (values only; a staged key is copied into `head`
  or served through its spill record). -/
  stagedValue : Option Nat := none

/-- A scan stream's cursor: the last returned entry's key,
in whichever form that key already has (08 section 5.1) —
its bytes when they are memory-resident, a key descriptor
when the key is chained, or the staged entry's spill
reference when the key is spill-resident. Exactly one form
is engaged when `has` is true: `spill` set, else
`chainHead != 0` (descriptor), else `bytes`. -/
structure ScanLocator where
  has : Bool := false
  bytes : ByteArray := ByteArray.empty
  /-- Descriptor form: the stored prefix. -/
  «prefix» : ByteArray := ByteArray.empty
  totalLength : UInt64 := 0
  chainHead : PageId := 0
  spill : Option SpillReference := none

/-- One entry of a scan stream's frozen overlay: the latest
unapplied staged entry for one in-range key, its key
materialised exactly once, at open. -/
structure ScanOverlayEntry where
  key : ByteArray
  /-- Into the transaction's staged writes. -/
  index : Nat
  deriving Inhabited

/-- A scan stream's state (08 section 5): the bounds, the
operation ticket held for the stream's whole life, the
frozen overlay set, the cursor (a key, never a page), and
the current entry's two byte sources. The C++ state's
`ticket` is the DbInner OpTicket object; the port holds
the ticket's number, taken through `TreeDb.beginOpTicket`
at open and returned through `TreeDb.endOpTicket` at
close — `none` once returned. -/
structure ScanStreamState where
  /-- The slot identity token, minted at open (see
  `mintStreamOwner`). -/
  owner : StreamOwner
  «open» : Bool := true
  /-- `next` has returned false. -/
  finished : Bool := false
  /-- The bounds as given (empty = unbounded, as in
  scan_range). -/
  start : ByteArray := ByteArray.empty
  finish : ByteArray := ByteArray.empty
  /-- The operation ticket of 01 section 5.1, held from
  open until close: the stream's per-entry resolution
  enters the version-batch walk across its whole life, and
  batch pages are epoch-protected, not
  snapshot-protected. -/
  ticket : Option UInt64 := none
  /-- The frozen overlay (08 section 5.1), in key order. -/
  overlay : Array ScanOverlayEntry := #[]
  /-- The first unconsumed overlay entry. -/
  overlayCursor : Nat := 0
  cursor : ScanLocator := {}
  hasCurrent : Bool := false
  keySource : ScanByteSource := {}
  valueSource : ScanByteSource := {}
  /-- The fixed stream-state charge of 07 section 2. -/
  charge : MemoryCharge := {}

/-- The `Type` parts of an opened scan stream: everything
`Tx.streamScanRange`'s IO phase produces (see
`PutStreamParts`). -/
structure ScanStreamParts where
  state : IO.Ref ScanStreamState

/-- A streamed scan over a key range (C++ `ScanStream`):
the transaction plus the stream state. Move-only in the
C++; the port's counterpart of the destructor is
`ScanStream.destroy`, called explicitly. -/
structure ScanStream where
  tx : Tx
  state : IO.Ref ScanStreamState

-- ------------------------------------------------------------------
-- Scan stream machinery (tx.cpp's file-local helpers)
-- ------------------------------------------------------------------

/-- Materialises a scan stream's cursor key for one `next`
call. The RETAINED locator stays in its bounded form (08
section 5.1: bytes, descriptor, or spill reference); the
full string is a transient operation copy of this call —
the same materialisation the tree's own scan performs for
every key it visits. -/
private def scanCursorKey (tx : Tx) (cursor : ScanLocator) :
    IO (Result ByteArray) := do
  if let some r := cursor.spill then
    match ← spillFileOf tx.state with
    | .error e => return .error e
    | .ok sf => sf.readKey r
  else if cursor.chainHead != 0 then
    tx.db.chains.materialise
      { stored := cursor.«prefix»,
        totalLength := cursor.totalLength,
        chainHead := cursor.chainHead }
  else
    return .ok cursor.bytes

/-- Positions a scan stream on a tree entry (08 section
5.2): the cursor takes the key's descriptor form when the
key is chained (from `headState` — a key's descriptor
fields are the same on every cell of the key), its bytes
otherwise; the entry's key source is the stored bytes plus
the key chain's remainder, its value source the visible
version's representation. -/
private def scanPositionOnTree (tx : Tx)
    (streamRef : IO.Ref ScanStreamState)
    (hit : VersionStore.VisibleEntry) : IO (Result Unit) := do
  let db := tx.db
  match ← db.tree.headState hit.key with
  | .error e => return .error e
  | .ok hs =>
    let mut cursor : ScanLocator := { has := true }
    if hs.keyChainHead != 0 then
      cursor := { cursor with
        «prefix» := hs.keyStored,
        totalLength := hs.keyLength,
        chainHead := hs.keyChainHead }
    else
      cursor := { cursor with
        bytes := hit.key,
        totalLength := hit.key.size.toUInt64 }
    let mut keySource : ScanByteSource :=
      { total := hs.keyLength, head := hs.keyStored }
    if hs.keyChainHead != 0 then
      keySource := { keySource with
        rest := some (← ChainReader.new db.treeDb.chainDb
          hs.keyChainHead
          (hs.keyLength - hs.keyStored.size.toUInt64)
          kChainKindKey) }
    let mut valueSource : ScanByteSource :=
      { total := hit.value.totalLength }
    if hit.value.chainHead == 0 then
      valueSource := { valueSource with head := hit.value.stored }
    else
      valueSource := { valueSource with
        rest := some (← ChainReader.new db.treeDb.chainDb
          hit.value.chainHead hit.value.totalLength
          kChainKindValue) }
    streamRef.modify fun s =>
      { s with cursor := cursor, keySource := keySource, valueSource := valueSource, hasCurrent := true }
    return .ok ()

/-- Positions a scan stream on a frozen-overlay entry (a
staged Put; deletes never position). Infallible: every
payload home serves lazily, at read time. -/
private def scanPositionOnOverlay (tx : Tx)
    (streamRef : IO.Ref ScanStreamState) (index : Nat) :
    IO Unit := do
  let db := tx.db
  let entry := (← tx.state.get).stagedWrites[index]!
  let mut cursor : ScanLocator := { has := true }
  let mut keySource : ScanByteSource := {}
  if let some r := entry.keyRef then
    cursor := { cursor with spill := some r }
    keySource := { spill := some r, spillIsKey := true,
                   total := r.keyLength }
  else
    cursor := { cursor with bytes := entry.key }
    keySource := { head := entry.key,
                   total := entry.key.size.toUInt64 }
  let mut valueSource : ScanByteSource := {}
  if let some head := entry.valueChainHead then
    valueSource :=
      { total := entry.valueChainLength,
        rest := some (← ChainReader.new db.treeDb.chainDb
          head entry.valueChainLength kChainKindValue) }
  else if let some r := entry.valueRef then
    valueSource := { total := r.valueLength, spill := some r }
  else
    valueSource :=
      { total := entry.value.size.toUInt64,
        stagedValue := some index }
  streamRef.modify fun s =>
    { s with cursor := cursor, keySource := keySource, valueSource := valueSource, hasCurrent := true }

/-- Serves the next bytes of one scan byte source (08
section 5.2): the spill record by sequential pread, the
held head bytes, a staged entry's memory copy in place, or
the remainder chain through its reader — in that
composition, which is exactly the order the string's bytes
live in. Returns the bytes served (whose size is the C++
count) and the source with its cursor advanced; the
remainder reader's own progress is in its state. -/
private def scanServe (tx : Tx) (src : ScanByteSource)
    (dstSize : Nat) :
    IO (Result (ByteArray × ScanByteSource)) := do
  if dstSize == 0 then return .ok (ByteArray.empty, src)
  if let some r := src.spill then
    let remaining := src.total - src.served
    let n := min dstSize remaining.toNat
    if n == 0 then return .ok (ByteArray.empty, src)
    match (← tx.state.get).spillFile with
    | none => return .error { error := .io }
    | some sf =>
      match ← (if src.spillIsKey then
          sf.readKeyAt r src.served n
        else
          sf.readValueAt r src.served n) with
      | .error e => return .error e
      | .ok out =>
        return .ok (out,
          { src with served := src.served + n.toUInt64 })
  let mut source := src
  let mut out := ByteArray.empty
  let mut room := dstSize
  if source.served < source.head.size.toUInt64 then
    let n :=
      min room (source.head.size - source.served.toNat)
    out := out ++ source.head.extract source.served.toNat
      (source.served.toNat + n)
    source := { source with served := source.served + n.toUInt64 }
    room := room - n
    if room == 0 then return .ok (out, source)
  if let some index := source.stagedValue then
    let value := (← tx.state.get).stagedWrites[index]!.value
    let offset := source.served.toNat
    let n := min room (value.size - offset)
    out := out ++ value.extract offset (offset + n)
    source := { source with served := source.served + n.toUInt64 }
    return .ok (out, source)
  if let some reader := source.rest then
    match ← reader.read room with
    | .error e => return .error e
    | .ok bytes =>
      out := out ++ bytes
      source :=
        { source with served := source.served + bytes.size.toUInt64 }
      return .ok (out, source)
  return .ok (out, source)

/-- Returns the scan stream's operation ticket, if it still
holds one. The C++ returns it inside `discard_open_stream`
(through the slot's owner pointer) as well as in `close`;
the port's discard takes the slot only, so the port
returns it here — at `close` / `destroy`, and on the first
stream call that observes the discard (see
`readStreamLive`). The ticket's protection therefore
extends, never shrinks, relative to the C++. -/
private def releaseScanTicket (ss : ScanStream) : IO Unit := do
  let st ← ss.state.get
  if let some n := st.ticket then
    ss.state.modify fun s => { s with ticket := none }
    ss.tx.db.treeDb.endOpTicket n

-- ------------------------------------------------------------------
-- The open (Tx::stream_scan_range)
-- ------------------------------------------------------------------

namespace Tx

/-- `Tx::stream_scan_range`: opens a streamed scan over
[start, finish). The bounds follow scan_range's
conventions exactly (08 section 1.3), plus the configured
limit the design names for the stream opens: an oversized
bound is KeyTooLarge. The frozen overlay — the latest
unapplied staged entry per in-range key, as of this
moment, each key materialised this once — is built before
the slot is claimed; a failure building it is a storage
error in an operation that has already begun resolving
state, and aborts, as a failed overlay inside scan_range
does. The operation ticket is taken at open and held for
the stream's whole life (08 section 5.1). -/
def streamScanRange (tx : Tx) (start finish : ByteArray) :
    IO (Result ScanStreamParts) := do
  let db := tx.db
  let stateRef := tx.state
  match ← checkUsable db stateRef with
  | .error e => return .error e
  | .ok () => pure ()
  if start.size.toUInt64 > db.config.storage_max_key_bytes ||
      finish.size.toUInt64 > db.config.storage_max_key_bytes then
    return .error { error := .keyTooLarge }
  match validateKeyArg start true with
  | .error e => return .error e
  | .ok () => pure ()
  match validateKeyArg finish true with
  | .error e => return .error e
  | .ok () => pure ()
  if (← stateRef.get).streamSlot.kind != .empty then
    return .error { error := .invalidArgument }
  let mut overlay : Array ScanOverlayEntry := #[]
  match ← latestUnappliedIndices stateRef with
  | .error e =>
    let _ ← tx.abortTransaction
    return .error e
  | .ok indices =>
    for index in indices do
      let entry := (← stateRef.get).stagedWrites[index]!
      let mut inRange := false
      if let some r := entry.keyRef then
        match ← spillFileOf stateRef with
        | .error e =>
          let _ ← tx.abortTransaction
          return .error e
        | .ok sf =>
          let mut lowOk := start.isEmpty
          let mut highOk := finish.isEmpty
          if !lowOk then
            match ← sf.keyCompare r start with
            | .error e =>
              let _ ← tx.abortTransaction
              return .error e
            | .ok cmp => lowOk := cmp >= 0
          if !highOk then
            match ← sf.keyCompare r finish with
            | .error e =>
              let _ ← tx.abortTransaction
              return .error e
            | .ok cmp => highOk := cmp < 0
          inRange := lowOk && highOk
      else
        inRange :=
          (start.isEmpty || byteCompare entry.key start >= 0) &&
          (finish.isEmpty || byteCompare entry.key finish < 0)
      if inRange then
        match ← stagedKeyMaterialise stateRef entry with
        | .error e =>
          let _ ← tx.abortTransaction
          return .error e
        | .ok key => overlay := overlay.push { key, index }
  let sortedOverlay :=
    overlay.qsort fun a b => byteCompare a.key b.key < 0
  let owner ← mintStreamOwner
  let ticket ← db.treeDb.beginOpTicket
  let charge ← db.budget.charge kReadStreamChargeBytes
  let streamRef ← IO.mkRef
    { owner, start, finish, ticket := some ticket,
      overlay := sortedOverlay, charge : ScanStreamState }
  stateRef.modify fun s =>
    { s with streamSlot :=
      { kind := .scan, scanStart := start, scanEnd := finish,
        owner := some owner } }
  return .ok { state := streamRef }

end Tx

-- ------------------------------------------------------------------
-- The scan stream's operations (ScanStream methods)
-- ------------------------------------------------------------------

namespace ScanStream

/-- Assembles the stream handle from
`Tx.streamScanRange`'s parts. -/
def ofParts (tx : Tx) (parts : ScanStreamParts) : ScanStream :=
  { tx := tx, state := parts.state }

/-- Advances to the next entry of the range; `true` when
the stream is now positioned on an entry, `false` at the
end of the range. Advancing discards the previous entry:
the key/value readers then serve the new entry from its
first byte. Calling again after `false` returns `false`
again. The merge of 08 section 5.1 runs over two sorted
streams — the tree walk and the frozen overlay — picking
the smaller candidate key each round; an overlay entry
decides its key against the tree's (a Put replaces, a
Delete hides), and a Delete with no entry to position on
simply raises the floor past its key. A storage-class
failure aborts the transaction (08 section 5.3). -/
def next (ss : ScanStream) : IO (Result Bool) := do
  let st ← ss.state.get
  let s ← ss.tx.state.get
  if !readStreamLive st.«open» st.owner s then
    releaseScanTicket ss
    return .error { error := .txNotActive }
  if st.finished then return .ok false
  ss.state.modify fun x => { x with hasCurrent := false }
  let db := ss.tx.db
  let stateRef := ss.tx.state
  -- The search floor for this call: the cursor key (the
  -- first call seeks from the range start instead).
  let mut floor : ByteArray := st.start
  let mut excludeFloor := false
  if st.cursor.has then
    match ← scanCursorKey ss.tx st.cursor with
    | .error e =>
      let _ ← ss.tx.abortTransaction
      return .error e
    | .ok key =>
      floor := key
      excludeFloor := true
  let mut outcome : Option (Result Bool) := none
  while outcome.isNone do
    -- The next overlay candidate: the frozen overlay is
    -- key-sorted (built at open, each key materialised
    -- once there), and its cursor advances monotonically —
    -- past every entry the floor has passed, and past each
    -- entry this call consumes — so the candidate is
    -- simply the entry at the cursor. (On the first call
    -- the floor is the range start and every overlay key
    -- is at or past it, by the open's range filter.)
    let st ← ss.state.get
    let mut cursor := st.overlayCursor
    let mut advancing := true
    while advancing && cursor < st.overlay.size do
      let key := st.overlay[cursor]!.key
      if (if excludeFloor then byteCompare key floor <= 0
          else byteCompare key floor < 0) then
        cursor := cursor + 1
      else
        advancing := false
    if cursor != st.overlayCursor then
      ss.state.modify fun x => { x with overlayCursor := cursor }
    let overlayEntry : Option ScanOverlayEntry :=
      if cursor < st.overlay.size then
        some st.overlay[cursor]!
      else
        none
    let s ← stateRef.get
    match ← db.versionStore.scanFirstVisible s.id s.snapshot
        floor excludeFloor st.finish with
    | .error e =>
      let _ ← ss.tx.abortTransaction
      outcome := some (.error e)
    | .ok hit =>
      let treeWins : Bool :=
        match hit, overlayEntry with
        | some h, some oe => byteCompare h.key oe.key < 0
        | some _, none => true
        | _, _ => false
      if hit.isNone && overlayEntry.isNone then
        ss.state.modify fun x => { x with finished := true }
        outcome := some (.ok false)
      else if treeWins then
        match ← scanPositionOnTree ss.tx ss.state hit.get! with
        | .error e =>
          let _ ← ss.tx.abortTransaction
          outcome := some (.error e)
        | .ok () => outcome := some (.ok true)
      else
        -- The overlay decides this key (it is the smaller
        -- candidate, or it ties the tree's). The entry is
        -- consumed either way: a Delete raises the floor
        -- past its key and the merge continues; a Put
        -- positions the stream on it.
        let oe := overlayEntry.get!
        ss.state.modify fun x =>
          { x with overlayCursor := cursor + 1 }
        let entry := (← stateRef.get).stagedWrites[oe.index]!
        if entry.kind = .delete then
          floor := oe.key
          excludeFloor := true
        else
          scanPositionOnOverlay ss.tx ss.state oe.index
          outcome := some (.ok true)
  return outcome.get!

/-- The current entry's key length. Fails with
InvalidArgument when there is no current entry (before the
first `next`, or after it returned false), and with
TxNotActive once the stream is closed or discarded. -/
def keySize (ss : ScanStream) : IO (Result UInt64) := do
  let st ← ss.state.get
  let s ← ss.tx.state.get
  if !readStreamLive st.«open» st.owner s then
    releaseScanTicket ss
    return .error { error := .txNotActive }
  if !st.hasCurrent then
    return .error { error := .invalidArgument }
  return .ok st.keySource.total

/-- The current entry's value length; the same failure
rules as `keySize`. -/
def valueSize (ss : ScanStream) : IO (Result UInt64) := do
  let st ← ss.state.get
  let s ← ss.tx.state.get
  if !readStreamLive st.«open» st.owner s then
    releaseScanTicket ss
    return .error { error := .txNotActive }
  if !st.hasCurrent then
    return .error { error := .invalidArgument }
  return .ok st.valueSource.total

/-- Serves the next bytes of the current entry's key: up
to `dstSize` bytes, fewer at the key's end, and an empty
array once the key is exhausted. (The C++ fills a caller
span and returns the count copied; the port returns the
bytes themselves, whose size is that count.) Fails with
InvalidArgument when there is no current entry. A
storage-class failure aborts the transaction (08 section
5.3). -/
def readKey (ss : ScanStream) (dstSize : Nat) :
    IO (Result ByteArray) := do
  let st ← ss.state.get
  let s ← ss.tx.state.get
  if !readStreamLive st.«open» st.owner s then
    releaseScanTicket ss
    return .error { error := .txNotActive }
  if !st.hasCurrent then
    return .error { error := .invalidArgument }
  match ← scanServe ss.tx st.keySource dstSize with
  | .error e =>
    let _ ← ss.tx.abortTransaction
    return .error e
  | .ok (out, source) =>
    ss.state.modify fun x => { x with keySource := source }
    return .ok out

/-- Serves the next bytes of the current entry's value,
with `readKey`'s contract and failure rules. The two
readers are independent; each entry starts both at 0. -/
def readValue (ss : ScanStream) (dstSize : Nat) :
    IO (Result ByteArray) := do
  let st ← ss.state.get
  let s ← ss.tx.state.get
  if !readStreamLive st.«open» st.owner s then
    releaseScanTicket ss
    return .error { error := .txNotActive }
  if !st.hasCurrent then
    return .error { error := .invalidArgument }
  match ← scanServe ss.tx st.valueSource dstSize with
  | .error e =>
    let _ ← ss.tx.abortTransaction
    return .error e
  | .ok (out, source) =>
    ss.state.modify fun x => { x with valueSource := source }
    return .ok out

/-- Releases the stream's operation ticket and the
transaction's stream slot. Idempotent; `destroy` does the
same. Infallible and silent at any point, including before
the first `next` and mid-entry (08 section 5.3). -/
def close (ss : ScanStream) : IO Unit := do
  let st ← ss.state.get
  if !st.«open» then return
  ss.state.modify fun s => { s with «open» := false }
  releaseScanTicket ss
  ss.tx.state.modify fun s =>
    TxState.releaseStreamSlot s st.owner

/-- The destructor's counterpart (~ScanStream): closes
the stream, silently; the stream state's fixed charge is
then released, as the C++ state's RAII charge is when the
state object is destroyed. -/
def destroy (ss : ScanStream) : IO Unit := do
  ss.close
  let st ← ss.state.get
  let _ ← ss.tx.db.budget.discharge st.charge
  ss.state.modify fun s =>
    { s with charge := MemoryCharge.discharged }

end ScanStream

end JomoDB
