/-
Stream — the streaming API's write path (design-mvcc/08):
`Tx.streamPut` and the `PutStream` handle, the
`PutStreamState` of `src/core/stream_state.hpp`, and the
`ChainWriter` of `src/tree/overflow_chain.cpp` that the
stream assembles its value chain through. The read paths
(`stream_get`, `stream_scan_range`, the `ChainReader`, and
the get/scan stream states of the same header) land with
their own TODO items; what is here is exactly the put
stream's machinery.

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
through the same mapping. Returns the stream's parts;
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

end JomoDB
