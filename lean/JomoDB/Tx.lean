/-
Tx — port of `src/core/tx.cpp`: `Db::begin`, the `Tx`
operations, and the abort procedure (06-transactions-and-
locking, design-mvcc/01 section 7, design-mvcc/03).

Operation protocol for a write, in order:

  0. Stage the entry (design-mvcc/07 section 5.2): the key
     and payload are copied into the staged write set — or
     streamed to the transaction's spill file when the
     budget/staging rules say so — before any lock is taken.
     A spill-staged entry is not applied in this call at all:
     it applies at commit, in operation order (07 sections
     5.3 and 7.3), and own reads resolve it through the
     staged overlay (07 section 7.2).
  1. Acquire the key lock (exclusive; the request waits per
     design-mvcc/02). On a deadlock-victim, timeout, or
     interruption outcome the transaction aborts before
     anything is logged.
  2. Read the chain head through the tree (under the lock):
     the writer's view of design-mvcc/01 section 5.3.
  3. Push the write-set entry: its kind is the version-level
     inverse of the operation (insert-version / overwrite-own
     / delete-mark), with the before-image where the inverse
     needs one and the current chain head as the entry's undo
     target.
  4. Apply the change through the tree with a CaptureSink:
     the tree snapshots every page before modifying it and
     the sink diffs snapshot vs current image into ONE
     physiological Update record per page (design-mvcc/03
     section 2.3), preceded by a PageImage record when the
     FPI trigger fires (03 section 3.1), and stamps the page
     with the record's LSN.

Any error the tree returns in step 4 aborts the transaction
(the M3 rule, noted in 06 section 3): the write set already
holds this operation's entry, so rollback undoes the partial
application, and no silent partial success survives.

Reads (Get, ScanRange) take no key locks (01 section 6): they
resolve each key's version chain against the transaction's
snapshot — the commit sequence at Begin — through the version
store (01 sections 5.1 and 5.2). The declared semantics are
strict 2PL for writes and snapshot isolation for reads
(write skew is possible); interposition is legal (no
first-writer-wins).

Commit appends the Commit record and flushes the log through
its end (the durability point), publishes the outcome in the
status table — allocating the commit sequence; the single
instant the transaction's versions become visible (01
section 5.1) — then appends the End record off the critical
path (03 section 2.4). Rollback appends the Abort record,
undoes the write set newest-entry-first — each entry's
version-level inverse applied through the tree, logged as
CLRs whose undoNextLSN closes the entry's chain at its first
forward record, with dummy CLRs closing any split the forward
operation or the undo itself performed (03 section 2.6) —
then appends the End record, publishes the aborted outcome
(only after the undo has run, 01 section 4.3 rule 2), and
releases the locks.

The streaming operations (`stream_put` / `stream_get` /
`stream_scan_range`, and `stage_streamed`) are Phase 8 and
land in `JomoDB/Stream.lean`; what lives here of design-
mvcc/08 is exactly what tx.cpp's non-stream operations
consult: the one-stream slot's exclusion check (already in
TxState), the slot's discard at the terminal transitions,
and commit's ruling on an open stream.

Lean notes (see PORTING.md): the C++ `TxState` is a struct
the transaction layer mutates in place through references —
the CaptureSink holds a `WriteEntry&` into the write set —
so the port's `Tx` handle carries the state in an
`IO.Ref TxState`, and every helper threads that reference.
The sink's entry reference becomes the entry's INDEX in the
write set (entries are only appended while a sink lives, so
the index is stable) plus ref-mediated updates of the two
fields the sink writes (`split`, `lastLsn`). The
terminal-transition claim (two `std::atomic<bool>` in the
C++) is a short critical section on the handle's claim
mutex; the losing caller's spin on `terminal_done` is a
1 ms poll.
-/
import JomoDB.Config
import JomoDB.LogManager
import JomoDB.TxState
import JomoDB.VersionStore
import JomoDB.Spill
import JomoDB.LockManager

namespace JomoDB

-- ------------------------------------------------------------------
-- Fixed charges (design-mvcc/07 section 2, design-mvcc/08
-- section 6.1)
-- ------------------------------------------------------------------

/-- The fixed per-transaction bookkeeping charge of 07
section 2: taken at Begin, released at the terminal
transition. The accounting is approximate by design (07
section 3.3): container capacity overallocation is not
counted. -/
def kTxBookkeepingChargeBytes : UInt64 := 512

/-- The fixed per-staged-entry charge of 07 section 2: the
entry's descriptor and container bookkeeping. -/
def kStagedEntryChargeBytes : UInt64 := 128

/-- The stream-state charge of design-mvcc/08 section 6.1
for a put stream: its inline prefix buffer plus one payload
assembly buffer. The streamed payload bytes themselves are
never charged — they are held nowhere. Consumed by the
stream operations (Phase 8); defined here, as in tx.cpp. -/
def kPutStreamChargeBytes : UInt64 :=
  kValueInlineMax.toUInt64 + kOverflowPayloadSize.toUInt64 + 512

/-- The stream-state charge of design-mvcc/08 section 6.1
for a read or scan stream: its cursor and copied-out
representation. Consumed by Phase 8; see
`kPutStreamChargeBytes`. -/
def kReadStreamChargeBytes : UInt64 := 1536

-- ------------------------------------------------------------------
-- The DbInner slice this layer consumes
-- ------------------------------------------------------------------

/-- The DbInner services the transaction layer runs over, in
the injected-interface style of `ChainDb` / `TreeDb` /
`CheckpointDb` / `RecoveryDb`: the tree layer's slice
(through which the buffer pool and the chain layer are also
reached), the lock manager, the memory budget, the log
manager and the loaded configuration are carried as values,
and DbInner's own operations — the log append funnel, the
status table, the live-transaction registry, the FSM
registration — are injected as functions. DbInner lands in
Phase 9 and will supply this record from its own state. -/
structure TxDb where
  /-- The tree layer's DbInner slice; the pool is
  `treeDb.chainDb.pool` (the C++ `DbInner::pool` member),
  and the `Tree` / `OverflowChains` the operations drive are
  built over it. -/
  treeDb : TreeDb
  /-- `DbInner::status_of`: the status table's answer about
  one transaction (the version store's one question). -/
  statusOf : TxId → IO TxStatus
  /-- The lock manager (the C++ `DbInner::locks` member). -/
  locks : LockManager
  /-- The memory budget (the C++ `DbInner::memory_budget()`):
  the one counter every transaction's staged bytes are
  charged against. -/
  budget : MemoryBudget
  /-- The log manager (the C++ `DbInner::log` member):
  commit flushes through it and `checkUsable` reads its
  sticky error. -/
  log : LogManager
  /-- The loaded configuration (the C++ `DbInner::config()`):
  the operative key/value size limits live here. -/
  config : Config
  /-- The database file's path (the C++ `DbInner::path()`):
  a transaction's spill file is created next to it. -/
  path : String
  /-- `DbInner::append_log_record`: encodes the record and
  appends it to the log, maintaining the in-memory ATT under
  the same mutex; returns the record's LSN. The record goes
  as constructed — chaining (tx_id / prev_lsn) is the
  caller's, via `appendRecord` below. -/
  appendLogRecord : LogRecord → IO (Result Lsn)
  /-- `DbInner::last_checkpoint_end_lsn`: the FPI reference
  point (03 section 3.1) — the End LSN of the last completed
  checkpoint. -/
  lastCheckpointEndLsn : IO Lsn
  /-- `DbInner::note_tree_page`: registers a tree page's FSM
  entry, recomputed from the published image. -/
  noteTreePage : PageId → PageImage → IO Unit
  /-- `DbInner::is_closed`. -/
  isClosed : IO Bool
  /-- `DbInner::is_closing`: set before shutdown's abort
  pass; refuses operations exactly as the closed state does,
  while the tree layer stays usable for the aborts' undo. -/
  isClosing : IO Bool
  /-- `DbInner::allocate_tx_id`: the next transaction ID;
  IDs are never reused. -/
  allocateTxId : IO TxId
  /-- `DbInner::try_register_tx`: registers a live
  transaction's state for shutdown's abort pass, re-checking
  the closing/closed state under the registry mutex;
  `false` refuses the registration (the begin fails with
  `DbClosed`). -/
  tryRegisterTx : TxId → IO.Ref TxState → IO Bool
  /-- `DbInner::unregister_tx`: drops a finished
  transaction's registration (~Tx). -/
  unregisterTx : TxId → IO.Ref TxState → IO Unit
  /-- `DbInner::begin_snapshot`: registers `tx` as active in
  the status table and returns the current commit sequence
  as its snapshot S(T) — one step, so the snapshot can never
  name a commit sequence whose publication the transaction
  could have missed. -/
  beginSnapshot : TxId → IO UInt64
  /-- `DbInner::publish_committed`: allocates the next
  commit sequence and records committed@csn — the single
  instant the transaction's versions become visible to
  snapshots taken from then on. -/
  publishCommitted : TxId → IO UInt64
  /-- `DbInner::publish_aborted`: records the aborted
  outcome. The abort procedure calls this only after its
  undo has fully run; commit phase 1's I/O failure is the
  one deliberate exception (07 section 7.3). -/
  publishAborted : TxId → IO Unit
  /-- `DbInner::retire_tx_status`: drops a transaction's
  status entry without an outcome — only for endings that
  provably published no versions and no deleter marks. -/
  retireTxStatus : TxId → IO Unit
  /-- `DbInner::note_committed_deletes`: vacuum's
  delete-pressure bookkeeping (05 section 6) — the deletes
  committed since vacuum last ran. -/
  noteCommittedDeletes : UInt64 → IO Unit
  /-- `DbInner::defer_chain_free`: records a chain for
  deferred freeing under the deferred-free rule of 06
  section 5.3 — runtime abort cleanup frees no chain on
  the spot, because a reader may hold a conversion chain's
  address under no latch, pinned only by its liveness as
  an active transaction. -/
  deferChainFree : PageId → IO Unit
  /-- `DbInner::release_deferred_chain_frees`: frees every
  deferred chain whose transaction-ID bound has drained;
  returns how many chains were freed. -/
  releaseDeferredChainFrees : IO UInt64

namespace TxDb

/-- The buffer pool (the C++ `DbInner::pool` member). -/
def pool (db : TxDb) : BufferPool := db.treeDb.chainDb.pool

/-- The tree over the same slice (the C++ `Tree(inner)`,
built per operation). -/
def tree (db : TxDb) : Tree := Tree.new db.treeDb

/-- The chain operations over the same slice (the C++
`OverflowChains(inner)`). -/
def chains (db : TxDb) : OverflowChains := ⟨db.treeDb.chainDb⟩

/-- The version store over the same slice (the C++
`VersionStore(inner)`). -/
def versionStore (db : TxDb) : VersionStore :=
  { db := { treeDb := db.treeDb, statusOf := db.statusOf } }

end TxDb

-- ------------------------------------------------------------------
-- The Tx handle
-- ------------------------------------------------------------------

/-- A live transaction (C++ `Tx`): the DbInner slice plus the
transaction's state, held in a reference because the state
is shared mutable — the DbInner registry points at it, and
the abort procedure can be entered for it from a second
thread (shutdown's abort pass) while the owner thread
unwinds. The claim mutex makes the terminal-transition
claim — a `std::atomic<bool>` exchange in the C++ — atomic
in the port. The C++ handle is move-only and its destructor
rolls back a still-active transaction; the port's
counterpart is `Tx.destroy`, called explicitly. -/
structure Tx where
  db : TxDb
  state : IO.Ref TxState
  claimMutex : Std.BaseMutex

-- ------------------------------------------------------------------
-- Small shared helpers
-- ------------------------------------------------------------------

/-- `memcmp` ordering over two byte strings: the first
differing byte decides (as unsigned bytes), then the
shorter string sorts first. (The same function the tree
layer and TxState keep privately.) -/
private def byteCompare (a b : ByteArray) : Int := Id.run do
  let n := min a.size b.size
  for i in [0:n] do
    if a[i]! != b[i]! then
      return if a[i]! < b[i]! then -1 else 1
  if a.size < b.size then return -1
  if a.size > b.size then return 1
  return 0

/-- Appends one record for this transaction, chaining
prev_lsn, and advances the chain head. Returns the record's
LSN. (tx.cpp's file-local `append_record`.) -/
private def appendRecord (db : TxDb) (stateRef : IO.Ref TxState)
    (record : LogRecord) : IO (Result Lsn) := do
  let s ← stateRef.get
  let record := { record with txId := s.id, prevLsn := s.lastLsn }
  match ← db.appendLogRecord record with
  | .error e => return .error e
  | .ok lsn =>
    stateRef.modify fun st => { st with lastLsn := lsn }
    return .ok lsn

/-- The checks every Tx method starts with (07 sections
1–2): a closed Db answers DbClosed (close force-rolled-back
every live transaction, so this is also what a Tx of a
closed Db sees), and so does a closing one — shutdown()
sets the closing state before its abort pass, so an
operation that arrives while its transaction is being
aborted fails here instead of starting work the abort is
about to undo; a finished transaction answers TxNotActive;
and once the log manager's sticky I/O error has latched,
the Db is poisoned and every operation answers it. -/
def checkUsable (db : TxDb) (stateRef : IO.Ref TxState) :
    IO (Result Unit) := do
  if (← db.isClosed) || (← db.isClosing) then
    return .error { error := .dbClosed }
  let s ← stateRef.get
  if !s.isActive then
    return .error { error := .txNotActive }
  match ← db.log.stickyError with
  | some e => return .error e
  | none => return .ok ()

/-- The public error a failed lock acquisition reports, once
the caller has run the abort procedure (02 sections 5.2 and
5.3): a deadlock victim or a lock-wait timeout surfaces as
TxAborted, an interruption (the Db is shutting down) as
DbClosed. -/
def lockFailureError (result : LockResult) : Error :=
  if result == .interrupted then .dbClosed else .txAborted

/-- Acquires the key lock (design-mvcc/02: requests WAIT —
the no-wait rule is retired). On `granted`, records the key
in the transaction's lock list (first acquisition only) and
returns. Any other outcome means the lock is not held and
the caller runs the abort procedure. -/
def acquireLock (db : TxDb) (stateRef : IO.Ref TxState)
    (key : ByteArray) (mode : LockMode) : IO LockResult := do
  let s ← stateRef.get
  let result ← db.locks.acquire s.id key mode
  if result == .granted then
    stateRef.modify fun st => TxState.noteLockKey st key
  return result

/-- Releases every lock the transaction holds and clears
its lock list (06 section 2.4). -/
private def releaseLocks (db : TxDb) (stateRef : IO.Ref TxState) :
    IO Unit := do
  let s ← stateRef.get
  db.locks.releaseAll s.id s.lockKeys
  stateRef.modify fun st => { st with lockKeys := #[] }

/-- Pushes a fully formed write-set entry, returning its
index: the common tail of the application paths. The
entry's `firstLsn` / `lastLsn` are the caller's to set, from
a state read taken immediately before the push (the sink's
records chain from there). -/
private def pushWriteEntry (stateRef : IO.Ref TxState)
    (entry : WriteEntry) : IO Nat := do
  let s ← stateRef.get
  let index := s.writeSet.size
  stateRef.set { s with writeSet := s.writeSet.push entry }
  return index

/-- Records a chain write's head in the transaction's
created-chains list as soon as its allocation lands (so even
a half-written chain is accounted for at abort), and
returns the write's own result. -/
private def noteChainWrite (stateRef : IO.Ref TxState)
    (wr : ChainWriteResult) : IO (Result PageId) := do
  if let some head := wr.headOut then
    if head != 0 then
      stateRef.modify fun st =>
        { st with createdChains := st.createdChains.push head }
  return wr.result

-- ------------------------------------------------------------------
-- Staging and memory accounting (design-mvcc/07)
-- ------------------------------------------------------------------

/-- Creates the transaction's spill file on first use (07
section 6.1: lazily, at its first spill). -/
def ensureSpillFile (db : TxDb) (stateRef : IO.Ref TxState) :
    IO (Result Unit) := do
  let s ← stateRef.get
  if s.spillFile.isSome then return .ok ()
  match ← SpillFile.create db.path s.id with
  | .error e => return .error e
  | .ok sf =>
    stateRef.set { s with spillFile := some sf }
    return .ok ()

/-- The transaction's spill file, once `ensureSpillFile` has
run: staging code that spilled an entry always has one. The
`none` case is unreachable on those paths; it answers the
spill layer's own failure shape (`Error.io`, empty
os_error). -/
def spillFileOf (stateRef : IO.Ref TxState) :
    IO (Result SpillFile) := do
  match (← stateRef.get).spillFile with
  | some sf => return .ok sf
  | none => return .error { error := .io, os_error := none }

/-- Appends one Put record to the spill file, advancing the
file state the transaction carries. -/
private def spillAppendPut (stateRef : IO.Ref TxState)
    (key value : ByteArray) : IO (Result SpillReference) := do
  match ← spillFileOf stateRef with
  | .error e => return .error e
  | .ok sf =>
    match ← sf.appendPut key value with
    | .error e => return .error e
    | .ok (sf', r) =>
      stateRef.modify fun st => { st with spillFile := some sf' }
      return .ok r

/-- Appends one key-only record to the spill file. -/
def spillAppendKeyOnly (stateRef : IO.Ref TxState)
    (key : ByteArray) : IO (Result SpillReference) := do
  match ← spillFileOf stateRef with
  | .error e => return .error e
  | .ok sf =>
    match ← sf.appendKeyOnly key with
    | .error e => return .error e
    | .ok (sf', r) =>
      stateRef.modify fun st => { st with spillFile := some sf' }
      return .ok r

/-- Whether a staged entry's key equals `key`: compared
against the staged copy when resident, streamed against the
spill record when spilled (the key is never materialised
for a comparison). -/
private def stagedKeyEquals (stateRef : IO.Ref TxState)
    (entry : StagedWrite) (key : ByteArray) :
    IO (Result Bool) := do
  match entry.keyRef with
  | some r =>
    match ← spillFileOf stateRef with
    | .error e => return .error e
    | .ok sf => sf.keyEquals r key
  | none => return .ok (entry.key == key)

/-- The index of the latest staged entry for `key`, or
`none`: the overlay index maps the key to its LATEST entry
(07 section 7.2); earlier entries are never consulted by
reads. The IO form of TxState's resident-only core — a
spilled key is compared through its spill record. -/
def findLatestStaged (stateRef : IO.Ref TxState)
    (key : ByteArray) : IO (Result (Option Nat)) := do
  let s ← stateRef.get
  match s.stagedIndex.get? (TxState.hashKey key) with
  | none => return .ok none
  | some bucket =>
    for j in [0:bucket.size] do
      let index := bucket[bucket.size - 1 - j]!
      match ← stagedKeyEquals stateRef s.stagedWrites[index]! key with
      | .error e => return .error e
      | .ok true => return .ok (some index)
      | .ok false => pure ()
    return .ok none

/-- Whether the latest staged entry for `key` among entries
staged BEFORE index `bound` exists, and its index: the
deferred Delete's existence question walks the bucket for
the latest earlier entry (the just-staged Delete itself is
the bucket's latest and is skipped). -/
private def findEarlierStaged (stateRef : IO.Ref TxState)
    (key : ByteArray) (bound : Nat) :
    IO (Result (Option Nat)) := do
  let s ← stateRef.get
  match s.stagedIndex.get? (TxState.hashKey key) with
  | none => return .ok none
  | some bucket =>
    for j in [0:bucket.size] do
      let index := bucket[bucket.size - 1 - j]!
      if index < bound then
        match ← stagedKeyEquals stateRef s.stagedWrites[index]! key with
        | .error e => return .error e
        | .ok true => return .ok (some index)
        | .ok false => pure ()
    return .ok none

/-- Whether two staged entries name the same key (any
storage combination), streamed when either side is
spilled. -/
private def stagedEntriesEqual (stateRef : IO.Ref TxState)
    (a b : StagedWrite) : IO (Result Bool) := do
  match a.keyRef, b.keyRef with
  | some ra, some rb =>
    match ← spillFileOf stateRef with
    | .error e => return .error e
    | .ok sf => sf.keysEqual ra rb
  | some _, none => stagedKeyEquals stateRef a b.key
  | none, some _ => stagedKeyEquals stateRef b a.key
  | none, none => return .ok (a.key == b.key)

/-- A staged entry's key as an owned byte string: a copy of
the staged copy, or the spill record read back whole. Used
where an operation needs the key bytes in hand (commit-time
application, scan merging) — the transient copy is the
caller's, charged there as an operation copy (07 section
2). -/
def stagedKeyMaterialise (stateRef : IO.Ref TxState)
    (entry : StagedWrite) : IO (Result ByteArray) := do
  match entry.keyRef with
  | none => return .ok entry.key
  | some r =>
    match ← spillFileOf stateRef with
    | .error e => return .error e
    | .ok sf => sf.readKey r

/-- The distinct keys with an unapplied latest staged
entry, by staged index of that latest entry: the overlay
computation of 07 section 7.2, shared by
`overlayStagedEntries` below and (in Phase 8) by the scan
stream's frozen overlay. -/
def latestUnappliedIndices (stateRef : IO.Ref TxState) :
    IO (Result (Array Nat)) := do
  let s ← stateRef.get
  let mut latest : Array Nat := #[]
  for i in [0:s.stagedWrites.size] do
    if s.stagedWrites[i]!.applied then continue
    let mut replaced := false
    for j in [0:latest.size] do
      match ← stagedEntriesEqual stateRef
          s.stagedWrites[latest[j]!]! s.stagedWrites[i]! with
      | .error e => return .error e
      | .ok true =>
        latest := latest.set! j i
        replaced := true
        break
      | .ok false => pure ()
    if !replaced then latest := latest.push i
  return .ok latest

/-- Releases every charge the transaction holds (07 section
3.2): discharging the staged entries' charges one by one —
the counter effect of the C++ entries' RAII resets — and
the per-transaction bookkeeping charge, then clearing the
staged set in the state (TxState.clearStaged). Called at
every terminal transition; the spill file OBJECT is left
alone here (its unlink is `closeSpillFile`'s, and a failed
commit deliberately leaves both the file and the handle for
the open-time cleanup). -/
private def clearStagedCharges (db : TxDb)
    (stateRef : IO.Ref TxState) : IO Unit := do
  let s ← stateRef.get
  for e in s.stagedWrites do
    let _ ← db.budget.discharge e.descriptorCharge
    let _ ← db.budget.discharge e.keyCharge
    let _ ← db.budget.discharge e.valueCharge
  let _ ← db.budget.discharge s.bookkeepingCharge
  stateRef.set (TxState.clearStaged s)

/-- Unlinks the transaction's spill file, if it has one (07
sections 6.1 and 8: the terminal-transition step). A
failure is ignored: the file is volatile staging, and a
leftover is the open-time cleanup's job, never a
correctness problem. -/
private def closeSpillFile (stateRef : IO.Ref TxState) :
    IO Unit := do
  let s ← stateRef.get
  if let some sf := s.spillFile then
    let _ ← sf.unlinkAndClose
    stateRef.set { s with spillFile := none }

/-- Removes a just-staged entry (the Delete-that-found-
nothing path: the operation is not staged after all, and
its charges are released with it). The entry must be the
most recently staged one. If it was the spill file's only
referencing entry, the file goes too — TxState's pure
surgery hands the retired file back, and it is unlinked
here (the C++ closes it inline through its
`close_spill_file`). -/
private def discardStaged (db : TxDb) (stateRef : IO.Ref TxState)
    (index : Nat) : IO Unit := do
  let s ← stateRef.get
  if let some entry := s.stagedWrites[index]? then
    let _ ← db.budget.discharge entry.descriptorCharge
    let _ ← db.budget.discharge entry.keyCharge
    let _ ← db.budget.discharge entry.valueCharge
    let (s', retired) := TxState.discardStaged s index
    stateRef.set s'
    if let some sf := retired then
      let _ ← sf.unlinkAndClose

/-- Stages one Put (07 section 5.2): the payload is the
transaction's private data, so staging happens BEFORE the
key lock is taken — spill I/O stays out of the lock's hold
time, and a transaction that goes on to wait (or to die as
a deadlock victim) already has its staged state in final
form. The staging decision (07 sections 5.1/5.2, OD-3 —
made once, never revisited):

  - a key at or above the granularity is spill-staged;
  - a value at or above it is try_charge'd: memory-staged
    when the budget admits it, spill-staged when it does
    not;
  - below the granularity, everything is memory-staged.

The entry is deferred when it is spill-staged itself, or
when the key already has an unapplied entry (the contagion
rule of 07 section 4). Returns the staged entry's index. A
spill I/O error fails the staging; the caller aborts the
transaction (07 section 9.2). Charges taken for an entry
that fails to stage are discharged again before the error
returns — the C++ entry is a local there, and its RAII
charges release on destruction. -/
private def stagePut (db : TxDb) (stateRef : IO.Ref TxState)
    (key value : ByteArray) : IO (Result Nat) := do
  let budget := db.budget
  match ← findLatestStaged stateRef key with
  | .error e => return .error e
  | .ok latest =>
  let contagion ← match latest with
    | some index =>
      pure !(← stateRef.get).stagedWrites[index]!.applied
    | none => pure false
  let descriptorCharge ← budget.charge kStagedEntryChargeBytes
  let keySpilled := key.size.toUInt64 >= kSpillGranularityBytes
  let mut valueTry : Option MemoryCharge := none
  let mut valueSpilled := false
  if value.size.toUInt64 >= kSpillGranularityBytes then
    match ← budget.tryCharge value.size.toUInt64 with
    | some c => valueTry := some c
    | none => valueSpilled := true
  let mut entry : StagedWrite :=
    { kind := .put, keyHash := TxState.hashKey key,
      descriptorCharge := descriptorCharge }
  -- The spill block's error exits discharge the charges
  -- taken so far (the descriptor charge, and the value's
  -- try-charge when the budget admitted it) before
  -- returning: the C++ entry under construction is a local
  -- there, and its RAII charges release on destruction.
  if keySpilled && valueSpilled then
    -- One record serves both references (07 section 6.3's
    -- Put-payload record carries key and value together).
    match ← ensureSpillFile db stateRef with
    | .error e =>
      let _ ← budget.discharge descriptorCharge
      return .error e
    | .ok () => pure ()
    match ← spillAppendPut stateRef key value with
    | .error e =>
      let _ ← budget.discharge descriptorCharge
      return .error e
    | .ok r => entry := { entry with keyRef := some r, valueRef := some r }
  else if keySpilled then
    match ← ensureSpillFile db stateRef with
    | .error e =>
      if let some c := valueTry then
        let _ ← budget.discharge c
      let _ ← budget.discharge descriptorCharge
      return .error e
    | .ok () => pure ()
    match ← spillAppendKeyOnly stateRef key with
    | .error e =>
      if let some c := valueTry then
        let _ ← budget.discharge c
      let _ ← budget.discharge descriptorCharge
      return .error e
    | .ok r => entry := { entry with keyRef := some r }
  else if valueSpilled then
    match ← ensureSpillFile db stateRef with
    | .error e =>
      let _ ← budget.discharge descriptorCharge
      return .error e
    | .ok () => pure ()
    match ← spillAppendPut stateRef key value with
    | .error e =>
      let _ ← budget.discharge descriptorCharge
      return .error e
    | .ok r => entry := { entry with valueRef := some r }
  if entry.keyRef.isNone then
    let keyCharge ← budget.charge key.size.toUInt64
    entry := { entry with key := key, keyCharge := keyCharge }
  if valueSpilled then
    -- Spilled whole: no payload charge (07 section 2 — a
    -- payload held in the spill file is not charged).
    pure ()
  else if let some c := valueTry then
    entry := { entry with valueCharge := c, value := value }
  else
    let valueCharge ← budget.charge value.size.toUInt64
    entry := { entry with
               valueCharge := valueCharge, value := value }
  entry := { entry with
             deferred := entry.keyRef.isSome ||
               entry.valueRef.isSome || contagion }
  let s ← stateRef.get
  let (s', index) := TxState.pushStaged s entry
  stateRef.set s'
  return .ok index

/-- Stages one Delete (07 section 5.2): only its key is
staged — at or above the granularity it is spill-staged,
below it memory-staged — plus a tombstone entry. Deferral
follows the same rules as `stagePut`. -/
private def stageDelete (db : TxDb) (stateRef : IO.Ref TxState)
    (key : ByteArray) : IO (Result Nat) := do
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
    { kind := .delete, keyHash := TxState.hashKey key,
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
  entry := { entry with
             deferred := entry.keyRef.isSome || contagion }
  let s ← stateRef.get
  let (s', index) := TxState.pushStaged s entry
  stateRef.set s'
  return .ok index

-- ------------------------------------------------------------------
-- Physiological capture (design-mvcc/03 section 2.3)
-- ------------------------------------------------------------------

/-- The capture sink's mode: a forward operation, or one
write-set entry's undo inside the abort procedure. -/
inductive CaptureMode where
  | update
  | clr
  deriving DecidableEq, BEq, Inhabited

/-- The capture sink's two out-flags, behind a reference
(the C++ sink's plain fields, read by the caller after the
tree operation returns). -/
private structure CaptureSinkState where
  /-- A data CLR has been appended (clr mode): the caller
  then owes no fallback CLR for the entry. -/
  wroteClr : Bool := false
  /-- The undo itself split a page (clr mode): the caller
  owes a dummy CLR closing that nested top action. -/
  splitHappened : Bool := false
  deriving Inhabited

/-- The PageChangeSink the transaction layer hands to the
tree (tx.cpp's `CaptureSink`): turns each page modification
into its WAL record(s) and stamps the page. Two modes:

  update (a forward operation): every modification is an
    Update record of the transaction, chained; created
    pages are published as PageImage records of the
    transaction. FPI: a page whose before-image stamp
    predates the last completed checkpoint earns a chained
    PageImage (pre-image) before its first Update (03
    section 3.1).

  clr (one write-set entry's undo inside the abort
    procedure): the data page's modification is a CLR
    carrying the entry's undo target; structural
    modifications (a split the undo itself triggered) are
    logged as transaction-0 records — redo-only system
    changes, exactly as 03 section 2.6 prescribes for splits
    during rollback — and created pages are published as
    transaction-0 PageImages. An FPI the undo needs is a
    chained record of the transaction (it is part of the
    undo's own history, and the chain walk skips it).

The C++ sink holds `TxState&` and `WriteEntry&`; here the
state is the transaction's state reference and the entry
is named by its write-set index (see the module comment).
Returns the sink and its out-flag cell. -/
def mkCaptureSink (db : TxDb) (stateRef : IO.Ref TxState)
    (entryIndex : Nat) (mode : CaptureMode) (undoTarget : Lsn) :
    IO (PageChangeSink × IO.Ref CaptureSinkState) := do
  let st ← IO.mkRef ({} : CaptureSinkState)
  let pool := db.pool
  -- The sink's writes into its write-set entry.
  let modifyEntry : (WriteEntry → WriteEntry) → IO Unit :=
    fun f => stateRef.modify fun s =>
      if entryIndex < s.writeSet.size then
        let updated := s.writeSet.set! entryIndex
          (f s.writeSet[entryIndex]!)
        { s with writeSet := updated }
      else s
  -- FSM registration (design-mvcc/05 sections 2–3): every
  -- page this sink publishes is registered in DbInner's
  -- free space map, as one combined step with dirtying the
  -- page. A tree page's entry is recomputed from the
  -- published image, figures and all, by `noteTreePage`; an
  -- overflow page registers kind/state only, its figures
  -- being page-granular (05 section 2). The kind is read off
  -- the published image's type byte.
  let noteKind : PageGuard → IO Unit := fun guard => do
    let bytes ← guard.bytes
    if !bytes.isEmpty &&
        (bytes[0]! == PageType.leaf.toByte ||
         bytes[0]! == PageType.internal.toByte) then
      db.noteTreePage guard.pageId bytes
    else
      db.treeDb.chainDb.notePageKind guard.pageId .overflow .inUse
  -- Stamps a page published by `pageRewrite` with its
  -- record's LSN, through the codec that owns the page's
  -- format (the two formats keep the field at the same
  -- offset, but each page is stamped by its own layer).
  let stampRewritten : PageGuard → Lsn → IO Unit :=
    fun guard lsn => do
      let bytes ← guard.bytes
      if OverflowPage.isOverflowImage bytes then
        guard.setBytes (OverflowPage.setPageLsn bytes lsn)
      else
        guard.setBytes (TreePage.setPageLsn bytes lsn)
  -- Appends the FPI PageImage for `before` when the trigger
  -- of 03 section 3.1 fires: the page's stamp predates the
  -- last completed checkpoint, so redo cannot trust the
  -- on-disk image past that checkpoint and needs the
  -- pre-image in the log. Chained, in both modes (see the
  -- section comment).
  let appendFpi : PageGuard → PageImage → IO (Result Unit) :=
    fun guard before => do
      if TreePage.pageLsnOf before >= (← db.lastCheckpointEndLsn) then
        return .ok ()
      let record : LogRecord :=
        { type := .pageImage, pageId := guard.pageId,
          pageImage := before }
      match ← appendRecord db stateRef record with
      | .error e => return .error e
      | .ok lsn =>
        -- The FPI is the page's first record since the last
        -- checkpoint-era clean state in the common case:
        -- report it to the dirty page table (03 section 4.1).
        pool.notePageRecord guard.pageId lsn
        -- And record it in the epoch FPI memory (Stage 8):
        -- if this page is written back and re-dirtied by a
        -- span before the next checkpoint, the snapshot seeds
        -- its DPT entry at this LSN, not the span's.
        pool.noteEpochFpi guard.pageId lsn
        if mode == .update then
          modifyEntry fun e => { e with lastLsn := lsn }
        return .ok ()
  let logChange : PageGuard → PageImage → Bool →
      IO (Result Unit) := fun guard before structural => do
    let systemRecord := structural && mode == .clr
    match ← appendFpi guard before with
    | .error e => return .error e
    | .ok () => pure ()
    let after ← guard.bytes
    let spans := diffPageSpans before after
    if spans.isEmpty then
      -- The modification rewrote identical bytes (e.g. an
      -- undo putting back the value already present): no
      -- record — the codec forbids an empty Update, and an
      -- empty CLR would say nothing the chain does not
      -- already say via the FPI above or the caller's
      -- fallback CLR.
      return .ok ()
    let mut record : LogRecord :=
      { pageId := guard.pageId, spans := spans }
    if systemRecord then
      record := { record with
                  type := .update, txId := 0, prevLsn := 0 }
      match ← db.appendLogRecord record with
      | .error e => return .error e
      | .ok lsn =>
        pool.notePageRecord guard.pageId lsn
        -- The record is redo-only; the page's stamp is its
        -- LSN like any modifying record's.
        guard.setBytes (TreePage.setPageLsn after lsn)
        guard.markDirty
        noteKind guard
        return .ok ()
    record := { record with
                type := if mode == .clr then .clr else .update,
                undoNextLsn :=
                  if mode == .clr then undoTarget
                  else record.undoNextLsn }
    match ← appendRecord db stateRef record with
    | .error e => return .error e
    | .ok lsn =>
      pool.notePageRecord guard.pageId lsn
      if mode == .update then
        modifyEntry fun e => { e with lastLsn := lsn }
        -- One more Update record in this transaction's WAL
        -- chain (design-mvcc/02 section 5.1, criterion 1) —
        -- counted here, at the append, because this sink is
        -- the one place that knows a record (not merely an
        -- operation) was written.
        stateRef.modify fun s =>
          { s with updateRecordCount := s.updateRecordCount + 1 }
      else
        st.modify fun x => { x with wroteClr := true }
      guard.setBytes (TreePage.setPageLsn after lsn)
      guard.markDirty
      noteKind guard
      return .ok ()
  let sink : PageChangeSink :=
    { dataPageChanged := fun guard before =>
        logChange guard before false
      structuralPageChanged := fun guard before => do
        if mode == .clr then
          st.modify fun x => { x with splitHappened := true }
        else
          -- The tree sink knows a split happened; record the
          -- fact in the write-set entry at write time (the
          -- abort procedure closes the nested top action with
          -- a dummy CLR and trusts this flag — it does not
          -- re-derive the fact from the log).
          modifyEntry fun e => { e with split := true }
        logChange guard before true
      pageCreated := fun guard => do
        let bytes ← guard.bytes
        -- An overflow chain page is not split machinery: its
        -- creation is an ordinary part of the operation that
        -- wrote the chain (design-mvcc/06 section 5.1), not a
        -- nested top action, so it does not set the split
        -- flags the dummy-CLR bookkeeping reads.
        let isOverflow := !bytes.isEmpty &&
          bytes[0]! == PageType.overflow.toByte
        if !isOverflow then
          if mode == .clr then
            st.modify fun x => { x with splitHappened := true }
          else
            -- A page created by a forward operation is split
            -- machinery's product (a split sibling, a chain
            -- split's new pages, a grown root): same
            -- recording as structuralPageChanged.
            modifyEntry fun e => { e with split := true }
        -- A created page is published whole, as it stands
        -- (03 section 3.1, trigger 2): the PageImage IS its
        -- first record, so it needs no FPI and does not
        -- stamp (the image's own page_lsn field travels with
        -- it — the tree leaves it 0 for a fresh page).
        let record : LogRecord :=
          { type := .pageImage, pageId := guard.pageId,
            pageImage := bytes }
        if mode == .clr then
          let record := { record with txId := 0, prevLsn := 0 }
          match ← db.appendLogRecord record with
          | .error e => return .error e
          | .ok lsn =>
            pool.notePageRecord guard.pageId lsn
            -- A first-publication image is the page's epoch
            -- FPI (Stage 8), as in the forward path below.
            pool.noteEpochFpi guard.pageId lsn
            guard.markDirty
            noteKind guard
            return .ok ()
        match ← appendRecord db stateRef record with
        | .error e => return .error e
        | .ok lsn =>
          modifyEntry fun e => { e with lastLsn := lsn }
          -- The publication is the page's first record: it
          -- is what puts the page in the dirty page table
          -- (03 section 4.1).
          pool.notePageRecord guard.pageId lsn
          -- A first-publication image is the page's epoch
          -- FPI (Stage 8): the memory names it, so a later
          -- snapshot seeds the page here even if a write-back
          -- and a span re-dirtying intervene.
          pool.noteEpochFpi guard.pageId lsn
          guard.markDirty
          noteKind guard
          return .ok ()
      pageRewrite := fun guard => do
        -- A batch copy's link switch (design-mvcc/01
        -- section 3.4): the guard's page already carries its
        -- final image, and the whole image is the record — a
        -- PageRewrite post-image (03 section 2.6), so no FPI
        -- precedes it (06 section 5.1: a PageRewrite needs
        -- none). In clr mode the rewrite is a transaction-0
        -- system record and the copy is a nested top action,
        -- so the caller owes the dummy CLR that closes it
        -- (splitHappened), exactly as for a split the undo
        -- itself triggered. Forward mode never performs a
        -- batch copy — its rewrite targets are the head,
        -- always in-leaf — but the sink stays total: a
        -- chained rewrite, with the entry marked as for a
        -- split.
        let bytes ← guard.bytes
        let record : LogRecord :=
          { type := .pageRewrite, pageId := guard.pageId,
            pageImage := bytes }
        if mode == .clr then
          st.modify fun x => { x with splitHappened := true }
          let record := { record with txId := 0, prevLsn := 0 }
          match ← db.appendLogRecord record with
          | .error e => return .error e
          | .ok lsn =>
            pool.notePageRecord guard.pageId lsn
            stampRewritten guard lsn
            guard.markDirty
            noteKind guard
            return .ok ()
        match ← appendRecord db stateRef record with
        | .error e => return .error e
        | .ok lsn =>
          modifyEntry fun e => { e with lastLsn := lsn, split := true }
          pool.notePageRecord guard.pageId lsn
          stampRewritten guard lsn
          guard.markDirty
          noteKind guard
          return .ok () }
  return (sink, st)

/-- A dummy CLR (03 section 2.6): transaction 0, no spans,
no page — the marker that a nested top action (a split) is
complete and never needs undoing. Appended unchained: it
belongs to no transaction's chain. -/
private def appendDummyClr (db : TxDb) : IO (Result Unit) := do
  let dummy : LogRecord :=
    { type := .clr, txId := 0, prevLsn := 0, pageId := 0 }
  match ← db.appendLogRecord dummy with
  | .error e => return .error e
  | .ok _ => return .ok ()

-- ------------------------------------------------------------------
-- Application: a staged entry reaches the tree (design-mvcc/01
-- sections 5–6, design-mvcc/07 sections 5.3 and 7.3)
-- ------------------------------------------------------------------

/-- Where one Put's payload comes from at application time:
the staged memory copy, or the spill file (streamed into
the overflow chain in bounded chunks — never assembled
whole, 07 section 7.3). `keySpill` likewise names the key's
spill record when the key itself is spilled, so its key
chain can stream from the file; the key string itself is
materialised by the caller for the tree's lookup path. -/
structure PutPayload where
  memory : ByteArray := ByteArray.empty
  valueSpill : Option SpillReference := none
  keySpill : Option SpillReference := none
  valueSize : UInt64 := 0
  /-- A value already written as an overflow chain
  (design-mvcc/08 sections 2.4 and 3): a stream_put's chain,
  named directly — `applyPut` writes no chain for it, and
  does NOT register the head in createdChains (the stream
  registered it at its first page). -/
  valueChain : PageId := 0

/-- The first-committer-wins check (design-mvcc/09
section 2; the rule of 01 section 6): before a write
supersedes or marks the chain head read under the key's
exclusive lock, the head's creator must not have committed
after this transaction's snapshot S(T) — and, for a Put,
neither must its deleter mark (the resurrection arm of 09
section 2.2). A conflict returns `Error.txAborted`; every
caller treats it as an apply failure and aborts the
transaction whole (09 section 3.1). The check runs before
anything is applied, so the conflicting operation itself
leaves nothing for the abort to undo on this key.

The reachability argument of 09 section 2.3 is what makes
the predicate this small. Under the lock, a non-own
creator or deleter is never active: both fields are
written only by the lock holder, and an outcome is
published before the holder's terminal transition releases
the lock. An aborted creator is reachable only as the
commit-phase-1 I/O-failure residue (07 section 7.3) and
must pass — its versions are invisible to every snapshot,
and superseding them is the only way the key becomes
writable before vacuum passes. An unknown creator reads
as committed at sequence 0 and passes. Only the
committed-after-snapshot case conflicts — which is why
the check reads the raw `TxStatus`: the version store's
`committedBy` cannot distinguish that case from active
and aborted. -/
def checkWriteConflict (db : TxDb) (state : TxState)
    (head : Tree.HeadState) (put : Bool) :
    IO (Result Unit) := do
  if !head.«exists» then return .ok ()
  if head.creator != state.id then
    let status ← db.statusOf head.creator
    if status.kind == .committed &&
        status.commitSequence > state.snapshot then
      return .error { error := .txAborted }
  if put && head.deleter != 0 && head.deleter != state.id then
    let status ← db.statusOf head.deleter
    if status.kind == .committed &&
        status.commitSequence > state.snapshot then
      return .error { error := .txAborted }
  return .ok ()

/-- Applies one Put to the tree, assuming the caller holds
the key's exclusive lock and has staged the entry. This is
the apply-at-operation-time path of 01 sections 5–6, shared
by `Tx.put` (for a memory-staged entry, during the call)
and by the commit path (for a deferred entry, in operation
order). On failure the caller decides the transaction's
fate (abort at operation time; the commit failure rules of
07 section 7.3 at commit). -/
def applyPut (db : TxDb) (stateRef : IO.Ref TxState)
    (key : ByteArray) (payload : PutPayload) :
    IO (Result Unit) := do
  let tree := db.tree
  let selfId := (← stateRef.get).id
  match ← tree.headState key with
  | .error e => return .error e
  | .ok hs =>
  -- The FCW check (09 section 2.4), before the conversion
  -- step and before any write-set entry is pushed: a
  -- conflicted Put has applied nothing.
  match ← checkWriteConflict db (← stateRef.get) hs true with
  | .error e => return .error e
  | .ok () => pure ()
  -- The writer's-view decision of 01 section 5.3:
  -- overwriting the transaction's own live version rewrites
  -- that cell in place (the chain does not grow); every
  -- other case — no chain, an own version this transaction
  -- deleted, another transaction's live or deleted head —
  -- inserts a new version at the head, leaving the old head
  -- untouched.
  let overwriteOwn :=
    hs.«exists» && hs.creator == selfId && hs.deleter == 0
  -- The conversion of design-mvcc/06 section 3.4 (insert
  -- path only). Inserting a new head over a head that holds
  -- its non-empty value inline would leave a non-newest
  -- version holding an inline value, which the
  -- representation invariant forbids — so the head's value
  -- first moves into a value chain of its own, under its
  -- own write-set entry (pushed before the insert's entry,
  -- so reverse-order undo removes the new version first and
  -- converts back second). The conversion chain's head is
  -- recorded for the abort-time freeing of 06 section 5.4
  -- as soon as its allocation lands.
  if !overwriteOwn && hs.«exists» then
    if let some headValue := hs.value then
      if headValue.chainHead == 0 && headValue.totalLength > 0 then
        let s ← stateRef.get
        let conv : WriteEntry :=
          { kind := .convertValue, key := key,
            before := some headValue,
            targetCreator := hs.creator,
            firstLsn := s.lastLsn, lastLsn := s.lastLsn }
        let convIndex ← pushWriteEntry stateRef conv
        let (sink, _) ←
          mkCaptureSink db stateRef convIndex .update 0
        let wr ← tree.chains.writeChain sink.pageCreated
          kChainKindValue headValue.stored
        match ← noteChainWrite stateRef wr with
        | .error e => return .error e
        | .ok convHead =>
          let chained : ValueData :=
            { stored := ByteArray.empty,
              totalLength := headValue.totalLength,
              chainHead := convHead }
          match ← tree.rewriteVersionValue key hs.creator
              chained sink with
          | .error e => return .error e
          | .ok () => pure ()
  -- The write-set entry, pushed BEFORE the tree applies
  -- anything, so a partially applied operation is undone by
  -- the abort (the M3 rule in the file header).
  let s ← stateRef.get
  let entry : WriteEntry :=
    { kind := if overwriteOwn then .overwriteOwn
              else .insertVersion,
      key := key,
      before := if overwriteOwn then hs.value else none,
      firstLsn := s.lastLsn, lastLsn := s.lastLsn }
  let entryIndex ← pushWriteEntry stateRef entry
  let (sink, _) ← mkCaptureSink db stateRef entryIndex .update 0
  -- The chains this operation needs, written before the
  -- cells that reference them (06 section 5.2's chain-
  -- staging rule: a chain page's publication precedes the
  -- referencing record, so no durable state ever names a
  -- chain page the log does not contain). Each head is
  -- recorded for abort-time freeing as soon as its
  -- allocation lands, so even a half-written chain is
  -- accounted for.
  let mut newValue : ValueData := { stored := ByteArray.empty }
  if payload.valueChain != 0 then
    -- The chain already exists (a stream_put wrote it) and
    -- is already in createdChains: the cell simply names it
    -- (design-mvcc/08 section 2.4).
    newValue := { stored := ByteArray.empty,
                  totalLength := payload.valueSize,
                  chainHead := payload.valueChain }
  else if payload.valueSize.toNat > kValueInlineMax then
    match payload.valueSpill with
    | some r =>
      -- Streamed from the spill file a page at a time (07
      -- section 7.3): the reader fills each page's staging
      -- from the record, so the payload is never assembled
      -- whole in memory.
      match ← spillFileOf stateRef with
      | .error e => return .error e
      | .ok sf =>
        let reader : ChainChunkReader := fun offset buf =>
          sf.readValueAt r offset buf.size
        let wr ← tree.chains.writeChainStreaming
          sink.pageCreated kChainKindValue payload.valueSize
          reader
        match ← noteChainWrite stateRef wr with
        | .error e => return .error e
        | .ok head =>
          newValue := { stored := ByteArray.empty,
                        totalLength := payload.valueSize,
                        chainHead := head }
    | none =>
      let wr ← tree.chains.writeChain sink.pageCreated
        kChainKindValue payload.memory
      match ← noteChainWrite stateRef wr with
      | .error e => return .error e
      | .ok head =>
        newValue := { stored := ByteArray.empty,
                      totalLength := payload.valueSize,
                      chainHead := head }
  else if let some r := payload.valueSpill then
    -- A spilled payload at inline size cannot occur (the
    -- spill granularity is far above the inline maximum);
    -- read it back whole rather than invent a third form.
    match ← spillFileOf stateRef with
    | .error e => return .error e
    | .ok sf =>
      match ← sf.readValue r with
      | .error e => return .error e
      | .ok bytes =>
        newValue := { stored := bytes,
                      totalLength := payload.valueSize,
                      chainHead := 0 }
  else
    newValue := { stored := payload.memory,
                  totalLength := payload.valueSize,
                  chainHead := 0 }
  let mut keyChain : PageId := 0
  if !overwriteOwn && !hs.«exists» &&
      key.size > kKeyInlineMax then
    -- A brand-new long key: its key chain holds the bytes
    -- past the stored prefix (06 section 3.2). An existing
    -- key needs none — insert_version adopts the descriptor
    -- its cells already carry.
    match payload.keySpill with
    | some r =>
      match ← spillFileOf stateRef with
      | .error e => return .error e
      | .ok sf =>
        let reader : ChainChunkReader := fun offset buf =>
          sf.readKeyAt r (offset + kKeyPrefixBytes.toUInt64)
            buf.size
        let wr ← tree.chains.writeChainStreaming
          sink.pageCreated kChainKindKey
          (key.size - kKeyPrefixBytes).toUInt64 reader
        match ← noteChainWrite stateRef wr with
        | .error e => return .error e
        | .ok head => keyChain := head
    | none =>
      let wr ← tree.chains.writeChain sink.pageCreated
        kChainKindKey
        (key.extract kKeyPrefixBytes key.size)
      match ← noteChainWrite stateRef wr with
      | .error e => return .error e
      | .ok head => keyChain := head
  -- Apply through the tree; the sink appends one
  -- physiological Update per modified page (plus FPIs and
  -- split records) and stamps each page with its record's
  -- LSN.
  if overwriteOwn then
    -- The superseded representation's chain (if any) is
    -- detached by the rewrite: recorded now, freed at
    -- commit or left referenced by the abort's undo (06
    -- section 5.3's reference-removal-first rule, at the
    -- transaction's own reclamation points).
    if let some headValue := hs.value then
      if headValue.chainHead != 0 then
        stateRef.modify fun st =>
          { st with detachedChains :=
              st.detachedChains.push headValue.chainHead }
    tree.rewriteVersionValue key selfId newValue sink
  else
    match ← tree.insertVersion key newValue keyChain selfId
        sink with
    | .error e => return .error e
    | .ok () =>
      stateRef.modify fun st =>
        { st with createdVersions := st.createdVersions.push key }
      return .ok ()

/-- Applies one Delete to the tree, assuming the caller
holds the key's exclusive lock: the deleter mark of 01
section 5.3. `Error.notFound` (no chain, or a head already
deleted in the latest state) is returned as-is — at
operation time the transaction continues; the cell is never
physically removed by a delete. -/
private def applyDelete (db : TxDb) (stateRef : IO.Ref TxState)
    (key : ByteArray) : IO (Result Unit) := do
  let tree := db.tree
  let selfId := (← stateRef.get).id
  match ← tree.headState key with
  | .error e => return .error e
  | .ok hs =>
  -- The FCW creator arm runs before the NotFound return
  -- (09 section 2.2): a head created after this
  -- transaction's snapshot aborts the transaction even
  -- when the head also carries a deleter mark — the key
  -- saw committed write activity after the snapshot. (The
  -- deleter arm is Put-only: a Delete over a tombstone is
  -- the NotFound below, never a mark over a mark.)
  if hs.«exists» then
    match ← checkWriteConflict db (← stateRef.get) hs false with
    | .error e => return .error e
    | .ok () => pure ()
  if !hs.«exists» || hs.deleter != 0 then
    return .error { error := .notFound }
  let s ← stateRef.get
  let entry : WriteEntry :=
    { kind := .deleteMark, key := key, before := hs.value,
      firstLsn := s.lastLsn, lastLsn := s.lastLsn }
  let entryIndex ← pushWriteEntry stateRef entry
  let (sink, _) ← mkCaptureSink db stateRef entryIndex .update 0
  tree.markHeadDeleted key selfId sink

/-- Applies the deferred (spill-staged and contagion-
deferred) staged entries, in operation order: commit phase
1 of design-mvcc/07 section 7.3, run before the Commit
record is appended. The caller holds every key lock
already (each was taken by its Put/Delete call). A
deferred Delete whose key does not exist is not an error
here — its NotFound was already decided at call time; the
application simply has nothing to mark. -/
private def applyDeferredEntries (db : TxDb)
    (stateRef : IO.Ref TxState) : IO (Result Unit) := do
  let count := (← stateRef.get).stagedWrites.size
  for i in [0:count] do
    let entry := (← stateRef.get).stagedWrites[i]!
    if entry.applied then continue
    match ← stagedKeyMaterialise stateRef entry with
    | .error e => return .error e
    | .ok key =>
    -- The materialised key is a transient operation copy
    -- (07 section 2), charged for the application's
    -- duration.
    let keyHold ← db.budget.charge key.size.toUInt64
    let mut applied : Result Unit := .ok ()
    if entry.kind = .put then
      let payload : PutPayload :=
        { memory := entry.value,
          valueSpill := entry.valueRef,
          keySpill := entry.keyRef,
          valueSize :=
            match entry.valueRef with
            | some r => r.valueLength
            | none =>
              match entry.valueChainHead with
              | some _ => entry.valueChainLength
              | none => entry.value.size.toUInt64,
          valueChain := entry.valueChainHead.getD 0 }
      applied ← applyPut db stateRef key payload
    else
      applied ← applyDelete db stateRef key
      if let .error e := applied then
        if e.error = .notFound then applied := .ok ()
    let _ ← db.budget.discharge keyHold
    match applied with
    | .error e => return .error e
    | .ok () => pure ()
    -- The payload now lives in pages and the WAL: release
    -- its charge and its staging (07 section 5.3). A
    -- chain-resident entry's chain stays in createdChains
    -- (the cell names it now; abort cleanup's freeing of
    -- created chains remains sound because this entry's
    -- write-set entry undoes the cell first).
    let _ ← db.budget.discharge entry.valueCharge
    let updated : StagedWrite :=
      { entry with
        applied := true, deferred := false,
        value := ByteArray.empty, valueRef := none,
        valueChainHead := none, valueChainLength := 0,
        valueCharge := MemoryCharge.discharged }
    stateRef.modify fun st =>
      { st with stagedWrites := st.stagedWrites.set! i updated }
  return .ok ()

/-- The scan overlay of 07 section 7.2: merges the staged
write set's unapplied entries into a snapshot scan's
result. For every key whose LATEST staged entry is
unapplied, that entry — not the snapshot — decides the
key's presence and value in the writer's own scan: a Put
replaces (or introduces) the entry, a Delete hides it.
Keys whose latest staged entry is applied are already
reflected in the snapshot walk through the chain. The
merge is key-ordered, so the result stays in key order. -/
private def overlayStagedEntries (db : TxDb)
    (stateRef : IO.Ref TxState) (base : Array Entry)
    (start finish : ByteArray) :
    IO (Result (Array Entry)) := do
  match ← latestUnappliedIndices stateRef with
  | .error e => return .error e
  | .ok latest =>
  if latest.isEmpty then return .ok base
  let mut merged : Array (ByteArray × ByteArray) :=
    base.map fun e => (e.key, e.value)
  for index in latest do
    let entry := (← stateRef.get).stagedWrites[index]!
    -- Range membership, streamed for a spilled key (an
    -- empty bound is unbounded on that side).
    let mut inRange := false
    match entry.keyRef with
    | some r =>
      match ← spillFileOf stateRef with
      | .error e => return .error e
      | .ok sf =>
        let mut lowOk := start.isEmpty
        let mut highOk := finish.isEmpty
        if !lowOk then
          match ← sf.keyCompare r start with
          | .error e => return .error e
          | .ok cmp => lowOk := cmp >= 0
        if !highOk then
          match ← sf.keyCompare r finish with
          | .error e => return .error e
          | .ok cmp => highOk := cmp < 0
        inRange := lowOk && highOk
    | none =>
      inRange := (start.isEmpty || byteCompare entry.key start >= 0) &&
        (finish.isEmpty || byteCompare entry.key finish < 0)
    if !inRange then continue
    match ← stagedKeyMaterialise stateRef entry with
    | .error e => return .error e
    | .ok key =>
    if entry.kind = .delete then
      merged := merged.filter fun (k, _) => k != key
      continue
    let mut value : ByteArray := entry.value
    if let some head := entry.valueChainHead then
      -- A chain-resident entry (design-mvcc/08 section
      -- 2.4): the one-shot scan materialises the chain, as
      -- it does a spill record's value.
      match ← db.chains.readChain head entry.valueChainLength
          kChainKindValue with
      | .error e => return .error e
      | .ok bytes => value := bytes
    else if let some r := entry.valueRef then
      match ← spillFileOf stateRef with
      | .error e => return .error e
      | .ok sf =>
        match ← sf.readValue r with
        | .error e => return .error e
        | .ok bytes => value := bytes
    -- Replace or insert, keeping one entry per key.
    let mut replaced := false
    for j in [0:merged.size] do
      if merged[j]!.1 == key then
        merged := merged.set! j (key, value)
        replaced := true
        break
    if !replaced then merged := merged.push (key, value)
  let sorted := merged.qsort fun a b => byteCompare a.1 b.1 < 0
  return .ok (sorted.map fun (k, v) => { key := k, value := v : Entry })

-- ------------------------------------------------------------------
-- The abort procedure (06 section 3, in ARIES form)
-- ------------------------------------------------------------------

/-- Undoes one write-set entry (the abort procedure's step
3): applies the entry's version-level inverse through the
tree with a CLR-mode CaptureSink, and closes the entry's
chain: the data CLR (or, when the undo changed no bytes, a
fallback empty CLR) carries undoNextLSN = entry.first_lsn,
and a dummy CLR closes each split — the forward
operation's (recorded in the entry at write time by the
sink, which the tree tells about structural changes
directly) and the undo's own. -/
private def finishEntry (db : TxDb) (stateRef : IO.Ref TxState)
    (index : Nat) : IO (Result Unit) := do
  let entry := (← stateRef.get).writeSet[index]!
  if entry.firstLsn == entry.lastLsn then
    return .ok ()  -- the operation appended nothing; nothing to undo
  let forwardSplit := entry.split
  let selfId := (← stateRef.get).id
  let tree := db.tree
  -- Apply the entry's inverse through the tree (no lock
  -- acquisition — this transaction still holds all its
  -- locks).
  let (sink, sinkState) ←
    mkCaptureSink db stateRef index .clr entry.firstLsn
  let attempt : IO (Result Unit) := do
    -- The version-level inverse of the forward operation
    -- (design-mvcc/01 section 5.3, recorded as the entry's
    -- kind at write time). Entries run newest-first, so the
    -- chain head is exactly the cell the forward operation
    -- left. A removal or clear that finds nothing is the
    -- desired end state already — the forward operation may
    -- have failed before its change landed (the M3 rule).
    match entry.kind with
    | .insertVersion =>
      match ← tree.eraseVersion entry.key selfId sink with
      | .error e => return .error e
      | .ok _ => return .ok ()
    | .overwriteOwn =>
      match entry.before with
      | some before =>
        tree.rewriteVersionValue entry.key selfId before sink
      | none => return .ok ()
    | .convertValue =>
      -- Restore the converted cell's inline representation
      -- (design-mvcc/06 section 3.4): the cell is named by
      -- its creator, not by this transaction.
      match entry.before with
      | some before =>
        tree.rewriteVersionValue entry.key entry.targetCreator
          before sink
      | none => return .ok ()
    | .deleteMark =>
      match ← tree.clearDeleter entry.key selfId sink with
      | .error e => return .error e
      | .ok _ => return .ok ()
  -- Error::BufferFull is transient — other transactions
  -- hold the frames the undo needs, and they release them
  -- as they finish — so it is retried: an undo that gave up
  -- on it would leave this transaction's writes visible to
  -- later transactions in this process, which no recovery
  -- pass would ever clean up (recovery only runs at open).
  -- Other errors are final: rollback is best-effort past
  -- them and recovery finishes the job (06 section 4). The
  -- retry is bounded by a generous wall-clock budget per
  -- undo step (10 s; the C++ sleeps with backoff from
  -- 100 µs up to 2 ms — IO.sleep's granularity is 1 ms, so
  -- the port's backoff runs 1 ms doubling to 2 ms, with the
  -- same budget and the same exit conditions).
  let deadline := (← IO.monoMsNow) + 10000
  let mut applied ← attempt
  let mut backoff : Nat := 1
  let mut retrying := match applied with
    | .error e => decide (e.error = Error.bufferFull)
    | .ok () => false
  while retrying do
    if (← IO.monoMsNow) >= deadline then
      retrying := false
    else
      IO.sleep backoff.toUInt32
      backoff := min (backoff * 2) 2
      applied ← attempt
      retrying := match applied with
        | .error e => decide (e.error = Error.bufferFull)
        | .ok () => false
  match applied with
  | .error e => return .error e
  | .ok () => pure ()
  if !(← sinkState.get).wroteClr then
    -- The undo changed no bytes (the before-image was
    -- already in place, or the forward operation's data
    -- update never landed): the chain still has to close
    -- at the entry's first forward record, so write the
    -- fallback CLR — empty spans, undoNextLSN = the undo
    -- target.
    let clr : LogRecord :=
      { type := .clr, pageId := 0, undoNextLsn := entry.firstLsn }
    match ← appendRecord db stateRef clr with
    | .error e => return .error e
    | .ok _ => pure ()
  -- One dummy CLR per nested top action this entry
  -- performed: the forward operation's split, and a split
  -- the undo itself performed (03 section 2.6).
  if forwardSplit then
    match ← appendDummyClr db with
    | .error e => return .error e
    | .ok () => pure ()
  if (← sinkState.get).splitHappened then
    match ← appendDummyClr db with
    | .error e => return .error e
    | .ok () => pure ()
  return .ok ()

/-- Discards the transaction's open stream, if any: called
at the terminal transitions — by the abort procedure
(which rollback, ~Tx, shutdown's abort pass and every
forced abort funnel through) and by `Tx.commit` for the
read streams it closes implicitly. This takes the slot
(TxState.takeStreamSlot); the dereference — marking the
stream state closed, releasing a scan stream's operation
ticket — is over the concrete stream states and lands with
them in Phase 8, exactly as TxState records. A put
stream's artefacts stay where they are, owned by the abort
procedure's chain cleanup (08 section 3.5). -/
private def discardOpenStream (stateRef : IO.Ref TxState) :
    IO Unit :=
  stateRef.modify fun s => (TxState.takeStreamSlot s).1

/-- The abort procedure proper: the caller holds the
terminal-transition claim (`Tx.abortTransaction` below, or
`Tx.commit` for its internal abort). Returns the first
error encountered — rollback itself is best-effort: the
transaction is released regardless, and recovery finishes
any incomplete undo from the WAL (06 section 4). -/
private def abortTransactionImpl (db : TxDb)
    (stateRef : IO.Ref TxState) : IO (Result Unit) := do
  let mut firstError : Result Unit := .ok ()
  let mut haveError := false
  -- An open stream is discarded as part of the abort
  -- (design-mvcc/08 section 1.2): its slot is released
  -- before anything else, so no stream call can observe
  -- the procedure half-run. A put stream's chain is in
  -- createdChains and is freed by the ordinary cleanup
  -- below (08 section 3.5).
  discardOpenStream stateRef
  -- Step 2 of 06 section 3, in ARIES form: the Abort record
  -- comes before the undo, so a crash during the undo
  -- leaves a transaction analysis already knows is aborting
  -- (04 section 6.2). A read-only transaction wrote no
  -- records and needs no Abort record.
  if !(← stateRef.get).writeSet.isEmpty then
    match ← appendRecord db stateRef { type := .abort } with
    | .error e =>
      if !haveError then
        firstError := .error e
        haveError := true
    | .ok _ => pure ()
  -- Step 3: undo the write set in reverse order. Everything
  -- the undo needs is in memory — the entries'
  -- before-images and split flags were recorded at write
  -- time — so no read-back of the log is needed here.
  if !(← stateRef.get).writeSet.isEmpty then
    let count := (← stateRef.get).writeSet.size
    for i in [0:count] do
      match ← finishEntry db stateRef (count - 1 - i) with
      | .error e =>
        if !haveError then
          firstError := .error e
          haveError := true
      | .ok () => pure ()
    -- The End record closes the transaction's chain (04
    -- section 6.2): with it durable or not, recovery can
    -- tell a finished abort from an interrupted one.
    match ← appendRecord db stateRef { type := .«end» } with
    | .error e =>
      if !haveError then
        firstError := .error e
        haveError := true
    | .ok _ => pure ()
  -- Release the overflow chains this transaction created
  -- (design-mvcc/06 section 5.3): the undo has removed or
  -- de-converted every cell that referenced them, and this
  -- transaction still holds all its key locks, so no other
  -- writer can have adopted them. The release is DEFERRED,
  -- not immediate: a conversion chain was referenced, until
  -- the undo above de-converted it, by a committed
  -- version's cell, and a reader may have copied its head
  -- PageID out of that cell and still be streaming it
  -- under no latch — its only pin is its liveness as an
  -- active transaction. DbInner frees each chain once
  -- every transaction that was active at this abort has
  -- ended (the deferred-free rule of 06 section 5.3). The
  -- DETACHED chains are deliberately not released here:
  -- the undo restored the representations that reference
  -- them (and a detached chain whose creating insert was
  -- itself undone is on createdChains already, so it rides
  -- the same deferral).
  let created := (← stateRef.get).createdChains
  for head in created do
    db.deferChainFree head
  stateRef.modify fun st => { st with createdChains := #[] }
  -- Publish the outcome (design-mvcc/01 section 4.3): a
  -- writer's aborted outcome is published only now, after
  -- the undo has fully run — a reader resolving this
  -- transaction as aborted must never meet a version the
  -- undo has not yet removed. A read-only transaction
  -- published nothing, so its entry is simply retired.
  let selfId := (← stateRef.get).id
  if !(← stateRef.get).writeSet.isEmpty then
    db.publishAborted selfId
  else
    db.retireTxStatus selfId
  -- Step 4: locks are released last (06 section 5).
  releaseLocks db stateRef
  stateRef.modify fun st => { st with phase := .aborted }
  -- The spill file is unlinked and every memory charge
  -- released (design-mvcc/07 sections 7.4 and 8): unapplied
  -- staged entries needed no undo at all — nothing was
  -- logged or paged for them — and applied ones are undone
  -- above.
  closeSpillFile stateRef
  clearStagedCharges db stateRef
  stateRef.modify TxState.markTerminalDone
  -- Pump the deferred chain frees (06 section 5.3): this
  -- transaction's outcome is published and it is no longer
  -- active, so deferrals whose only remaining witness was
  -- this transaction — including, when no contemporary is
  -- left, the ones recorded above — drain now.
  let _ ← db.releaseDeferredChainFrees
  return firstError

namespace Tx

/-- The abort procedure (tx.cpp's `abort_transaction`):
append the Abort record, undo the write set in reverse
order — each entry's version-level inverse applied through
the tree with CLR logging, split closures written as dummy
CLRs — append the End record, publish the aborted outcome
(only after the undo has run), release all locks, and mark
the state aborted. Used by explicit rollback, by every
forced abort, by `Tx.destroy`, and by DbInner's
force-roll-back / shutdown abort pass.

The terminal-transition claim (design-mvcc/02 section
5.3's shutdown hazard): the procedure can be entered for
the same state from two threads at once — the owner thread
unwinding out of an interrupted lock wait, and DbInner's
shutdown/close abort pass — and it mutates shared
per-transaction state, so it must run exactly once. The
first caller claims it (here, under the handle's claim
mutex — the C++ exchanges an atomic flag); a later caller
waits for the claim owner to finish (the C++ spins on
`terminal_done`; the port polls it at 1 ms) and then
returns, rather than running the procedure twice. -/
def abortTransaction (tx : Tx) : IO (Result Unit) := do
  let claimed ← do
    tx.claimMutex.lock
    try
      let s ← tx.state.get
      match TxState.claimAbort s with
      | some s' =>
        tx.state.set s'
        pure true
      | none => pure false
    finally
      tx.claimMutex.unlock
  if claimed then
    abortTransactionImpl tx.db tx.state
  else
    while !(← tx.state.get).terminalDone do
      IO.sleep 1
    return .ok ()

/-- The `Type` parts of a begun transaction: everything
`begin`'s IO phase produces. The handle itself lives in
`Type 1` (its `TxDb` embeds `TreeDb`, whose ticket scope
quantifies over `Type`), and `IO` actions in this toolchain
return only `Type` payloads — so the IO phase returns the
parts and `Tx.ofParts` assembles the handle purely. The
C++ has no such split: `Db::begin` returns the `Tx`
directly. -/
structure BeginParts where
  /-- The registered transaction state. -/
  state : IO.Ref TxState
  /-- The terminal-transition claim mutex (see `Tx`). -/
  claimMutex : Std.BaseMutex

/-- Assembles the transaction handle from `begin`'s parts. -/
def ofParts (db : TxDb) (parts : BeginParts) : Tx :=
  { db := db, state := parts.state,
    claimMutex := parts.claimMutex }

/-- `Db::begin`: starts a transaction on the database. A
closed or closing Db answers DbClosed (registration
re-checks the state under the registry mutex, so no
transaction can slip in behind shutdown's abort pass), and
a poisoned Db (the log manager's sticky error latched)
starts no new transactions. -/
def begin (db : TxDb) : IO (Result BeginParts) := do
  if (← db.isClosed) || (← db.isClosing) then
    return .error { error := .dbClosed }
  -- A poisoned Db starts no new transactions (see
  -- checkUsable).
  match ← db.log.stickyError with
  | some e => return .error e
  | none => pure ()
  let claimMutex ← Std.BaseMutex.new
  let stateRef ← IO.mkRef ({} : TxState)
  let id ← db.allocateTxId
  -- The fixed per-transaction bookkeeping charge
  -- (design-mvcc/07 section 2): held for the transaction's
  -- life and released at its terminal transition (or by
  -- the state's destruction if registration below fails —
  -- discharged explicitly here, the port's rendering of
  -- that destruction).
  let bookkeepingCharge ←
    db.budget.charge kTxBookkeepingChargeBytes
  stateRef.set { id := id, bookkeepingCharge := bookkeepingCharge }
  -- Registration comes FIRST, the snapshot second.
  -- Registration re-checks the closing state under the
  -- registry mutex: a shutdown() that began after the
  -- is_closed() check above has either snapshotted this
  -- state for its abort pass (impossible — it is not
  -- registered yet) or refuses the registration here, so no
  -- transaction can slip in behind the abort pass and
  -- survive it. And while this state sits in the registry
  -- with its snapshot not yet taken, its snapshot field
  -- still reads 0, so oldest_active_snapshot() can only
  -- ever see a horizon that is too old, never too new: no
  -- version this transaction might still come to see can
  -- be reclaimed out from under it in the gap.
  match ← db.tryRegisterTx id stateRef with
  | false =>
    let _ ← db.budget.discharge bookkeepingCharge
    return .error { error := .dbClosed }
  | true => pure ()
  -- The snapshot (01 sections 2 and 4.2): registering in
  -- the status table and reading the current commit
  -- sequence are one step, so the snapshot can never name
  -- a commit sequence whose publication this transaction
  -- could have missed.
  let snapshot ← db.beginSnapshot id
  stateRef.modify fun st => { st with snapshot := snapshot }
  return .ok { state := stateRef, claimMutex := claimMutex }

/-- The destructor's counterpart (~Tx): a still-active
transaction is rolled back (a rollback failure here is
left for recovery to finish, which is safe by 06 section
4), and the transaction is unregistered. -/
def destroy (tx : Tx) : IO Unit := do
  let s ← tx.state.get
  if s.isActive then
    let _ ← tx.abortTransaction
  tx.db.unregisterTx s.id tx.state

/-- `Tx::put`: stages the entry, takes the key's exclusive
lock, and — for a memory-staged entry — applies it now.
See the module header for the full operation protocol. -/
def put (tx : Tx) (key value : ByteArray) :
    IO (Result Unit) := do
  let db := tx.db
  let stateRef := tx.state
  match ← checkUsable db stateRef with
  | .error e => return .error e
  | .ok () => pure ()
  -- The stream exclusions of design-mvcc/08 sections 1.2
  -- and 5.1, before staging or locking anything.
  match TxState.checkStreamExclusion (← stateRef.get) key with
  | .error e => return .error e
  | .ok () => pure ()
  -- The configured size limits come first (design-mvcc/06
  -- section 1.1): a key above storage.max_key_bytes fails
  -- with KeyTooLarge and a value above
  -- storage.max_value_bytes with ValueTooLarge, even when
  -- the payload would also exceed the format's inline
  -- capacity. Argument errors leave the transaction active
  -- and untouched (07 section 3).
  if key.size.toUInt64 > db.config.storage_max_key_bytes then
    return .error { error := .keyTooLarge }
  if value.size.toUInt64 >
      db.config.storage_max_value_bytes then
    return .error { error := .valueTooLarge }
  match validateKeyArg key false with
  | .error e => return .error e
  | .ok () => pure ()
  -- Stage the entry BEFORE the lock (design-mvcc/07
  -- section 5.2). A spill I/O failure fails the operation
  -- with Error::Io and aborts the transaction — and does
  -- not poison the WAL (07 section 9.2).
  let stagedIndex ← match ← stagePut db stateRef key value with
    | .error e =>
      let _ ← tx.abortTransaction
      return .error e
    | .ok index => pure index
  -- The exclusive key lock (01 section 6, 02): the request
  -- waits; on a deadlock-victim, timeout, or interruption
  -- outcome the transaction aborts before anything is
  -- logged.
  let lock ← acquireLock db stateRef key .exclusive
  if lock != .granted then
    let _ ← tx.abortTransaction
    return .error { error := lockFailureError lock }
  let entry := (← stateRef.get).stagedWrites[stagedIndex]!
  if entry.deferred then
    -- Spill-staged (or deferred by the contagion rule): the
    -- staged entry alone carries the write until commit
    -- applies it in operation order (07 sections 5.3/7.3).
    return .ok ()
  -- Memory-staged: apply now, from the staged copy (07
  -- section 5.3). Any error aborts the transaction (the M3
  -- rule, noted in 06 section 3): the write set already
  -- holds this operation's entry, so rollback undoes the
  -- partial application, and no silent partial success
  -- survives.
  let payload : PutPayload :=
    { memory := entry.value, valueSize := entry.value.size.toUInt64 }
  match ← applyPut db stateRef entry.key payload with
  | .error e =>
    let _ ← tx.abortTransaction
    return .error e
  | .ok () => pure ()
  -- The value's bytes now live in pages and the WAL, which
  -- are not charged (07 section 2): release its charge and
  -- its staging. The key charge is retained with the entry
  -- until the transaction ends.
  let _ ← db.budget.discharge entry.valueCharge
  let updated : StagedWrite :=
    { entry with
      applied := true, value := ByteArray.empty,
      valueCharge := MemoryCharge.discharged }
  stateRef.modify fun st =>
    { st with stagedWrites :=
        st.stagedWrites.set! stagedIndex updated }
  return .ok ()

/-- `Tx::get`: own writes first (the staged overlay), then
the snapshot chain through the version store. No key lock
(design-mvcc/01 section 6): a reader never waits for a
writer and is never aborted by one; a storage-level failure
aborts as before. A missing key is `Error.notFound` and the
transaction continues. -/
def get (tx : Tx) (key : ByteArray) :
    IO (Result ByteArray) := do
  let db := tx.db
  let stateRef := tx.state
  match ← checkUsable db stateRef with
  | .error e => return .error e
  | .ok () => pure ()
  match validateKeyArg key false with
  | .error e => return .error e
  | .ok () => pure ()
  -- Own writes first (design-mvcc/07 section 7.2): when the
  -- key's latest staged entry is unapplied, it — not the
  -- snapshot chain — is this transaction's value for the
  -- key. A spill read failure is Error::Io and aborts the
  -- transaction (07 section 9.2).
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
        -- A chain-resident staged entry (design-mvcc/08
        -- section 2.4): the value is read from the chain
        -- the stream wrote, as a spill-resident entry's is
        -- read from its file.
        match ← db.chains.readChain head
            entry.valueChainLength kChainKindValue with
        | .error e =>
          let _ ← tx.abortTransaction
          return .error e
        | .ok bytes =>
          -- The assembled value is a transient operation
          -- copy, charged while the library holds it (07
          -- section 2) — the charge releases as the value
          -- is handed over, which is this return.
          let hold ← db.budget.charge bytes.size.toUInt64
          let _ ← db.budget.discharge hold
          return .ok bytes
      if let some r := entry.valueRef then
        match ← spillFileOf stateRef with
        | .error e =>
          let _ ← tx.abortTransaction
          return .error e
        | .ok sf =>
          match ← sf.readValue r with
          | .error e =>
            let _ ← tx.abortTransaction
            return .error e
          | .ok bytes =>
            let hold ← db.budget.charge bytes.size.toUInt64
            let _ ← db.budget.discharge hold
            return .ok bytes
      let hold ← db.budget.charge entry.value.size.toUInt64
      let _ ← db.budget.discharge hold
      return .ok entry.value
  -- No key lock (design-mvcc/01 section 6): the version
  -- store evaluates the key's chain against this
  -- transaction's snapshot.
  let s ← stateRef.get
  match ← db.versionStore.get s.id s.snapshot key with
  | .error e =>
    let _ ← tx.abortTransaction
    return .error e
  | .ok none => return .error { error := .notFound }
  | .ok (some value) =>
    -- The materialised result is charged as a transient
    -- copy while the library assembles it (07 section 2).
    let hold ← db.budget.charge value.size.toUInt64
    let _ ← db.budget.discharge hold
    return .ok value

/-- `Tx::delete_`: stages the tombstone, takes the key's
exclusive lock, and — for a memory-staged entry — applies
the deleter mark now. A key that does not exist in the
writer's view is `Error.notFound`: the staged entry is
discarded and the transaction continues. -/
def delete_ (tx : Tx) (key : ByteArray) :
    IO (Result Unit) := do
  let db := tx.db
  let stateRef := tx.state
  match ← checkUsable db stateRef with
  | .error e => return .error e
  | .ok () => pure ()
  -- The stream exclusions, as in put (design-mvcc/08
  -- sections 1.2 and 5.1).
  match TxState.checkStreamExclusion (← stateRef.get) key with
  | .error e => return .error e
  | .ok () => pure ()
  -- The configured key limit comes first, as in Put
  -- (design-mvcc/06 section 1.1): Error::KeyTooLarge.
  if key.size.toUInt64 > db.config.storage_max_key_bytes then
    return .error { error := .keyTooLarge }
  match validateKeyArg key false with
  | .error e => return .error e
  | .ok () => pure ()
  -- Stage before the lock (design-mvcc/07 section 5.2); a
  -- spill I/O failure aborts the transaction (07 section
  -- 9.2), as in Put.
  let stagedIndex ← match ← stageDelete db stateRef key with
    | .error e =>
      let _ ← tx.abortTransaction
      return .error e
    | .ok index => pure index
  let lock ← acquireLock db stateRef key .exclusive
  if lock != .granted then
    let _ ← tx.abortTransaction
    return .error { error := lockFailureError lock }
  let entry := (← stateRef.get).stagedWrites[stagedIndex]!
  if entry.deferred then
    -- The delete applies at commit; its NotFound semantics
    -- are decided NOW, against the writer's view: the
    -- latest earlier staged entry for the key when there is
    -- one (a staged Put stands, a staged Delete hides),
    -- else the chain head under the lock (01 section 5.3's
    -- delete rows).
    let mut found := false
    match ← findEarlierStaged stateRef key stagedIndex with
    | .error e =>
      let _ ← tx.abortTransaction
      return .error e
    | .ok (some earlier) =>
      found :=
        (← stateRef.get).stagedWrites[earlier]!.kind = .put
    | .ok none =>
      match ← db.tree.headState key with
      | .error e =>
        let _ ← tx.abortTransaction
        return .error e
      | .ok hs => found := hs.«exists» && hs.deleter == 0
    if !found then
      -- Not staged after all: the entry and its charges are
      -- discarded, and the transaction continues (07
      -- section 2's NotFound rule).
      discardStaged db stateRef stagedIndex
      return .error { error := .notFound }
    return .ok ()
  -- Memory-staged: apply now. applyDelete's NotFound (no
  -- chain, or a head already deleted in the latest state)
  -- is not an error that aborts: the staged entry is
  -- discarded and the transaction continues, exactly as
  -- the pre-enhancement delete behaved. Any other failure
  -- aborts (the M3 rule).
  match ← applyDelete db stateRef key with
  | .error e =>
    if e.error = .notFound then
      discardStaged db stateRef stagedIndex
      return .error e
    let _ ← tx.abortTransaction
    return .error e
  | .ok () => pure ()
  let updated : StagedWrite := { entry with applied := true }
  stateRef.modify fun st =>
    { st with stagedWrites :=
        st.stagedWrites.set! stagedIndex updated }
  return .ok ()

/-- `Tx::scan_range`: the snapshot scan through the
version store, with the staged overlay merged in (07
section 7.2). No key locks (design-mvcc/01 section 6): the
result is the snapshot's fixed version set — repeatable
within the transaction, and free of phantoms. Bounds are
[start, end), each empty bound unbounded; an empty range
answers empty. -/
def scanRange (tx : Tx) (start finish : ByteArray) :
    IO (Result (Array Entry)) := do
  let db := tx.db
  let stateRef := tx.state
  match ← checkUsable db stateRef with
  | .error e => return .error e
  | .ok () => pure ()
  match validateKeyArg start true with
  | .error e => return .error e
  | .ok () => pure ()
  match validateKeyArg finish true with
  | .error e => return .error e
  | .ok () => pure ()
  if !start.isEmpty && !finish.isEmpty &&
      byteCompare start finish >= 0 then
    return .ok #[]
  let s ← stateRef.get
  match ← db.versionStore.scanRange s.id s.snapshot start finish with
  | .error e =>
    let _ ← tx.abortTransaction
    return .error e
  | .ok entries =>
  -- The staged overlay (design-mvcc/07 section 7.2): the
  -- transaction's own unapplied writes merge into the
  -- snapshot result. A spill read failure aborts, as in
  -- Get.
  match ← overlayStagedEntries db stateRef entries start finish with
  | .error e =>
    let _ ← tx.abortTransaction
    return .error e
  | .ok overlaid =>
  -- The accumulated result entries are the call's scan
  -- state, charged while the library holds them (07
  -- section 2); the charge releases when the call returns
  -- and the result becomes the host's memory.
  let scanBytes := overlaid.foldl
    (fun acc e => acc + e.key.size.toUInt64 +
      e.value.size.toUInt64) 0
  let hold ← db.budget.charge scanBytes
  let _ ← db.budget.discharge hold
  return .ok overlaid

/-- `Tx::commit`: applies the deferred staged entries,
appends the Commit record and flushes the WAL through its
end (the durability point), publishes the outcome —
allocating the commit sequence, the single instant the
transaction's versions become visible — frees the
detached chains, and appends the End record off the
critical path. The failure rules are 07 sections 2 and
7.3; see the step comments. -/
def commit (tx : Tx) : IO (Result Unit) := do
  let db := tx.db
  let stateRef := tx.state
  match ← checkUsable db stateRef with
  | .error e => return .error e
  | .ok () => pure ()
  -- Ending the transaction with a stream open
  -- (design-mvcc/08 section 1.2), ruled by what the stream
  -- carries: an open PutStream is unfinished, which is
  -- abandonment — the transaction aborts and commit
  -- reports TxAborted, publishing nothing. An open read
  -- stream carries no effects, so it is closed implicitly —
  -- here, before the apply phase below, so a staged entry
  -- it is bound to is never applied under it — and the
  -- commit proceeds.
  let slotKind := (← stateRef.get).streamSlot.kind
  if slotKind = .put then
    let _ ← tx.abortTransaction
    return .error { error := .txAborted }
  if slotKind ≠ .empty then
    discardOpenStream stateRef
  -- Claim the terminal transition (see TxState): if a
  -- concurrent abort (shutdown's abort pass) already
  -- claimed it, that procedure owns the transaction's
  -- ending and this commit reports the abort; if this
  -- commit claims it, a concurrent abort waits for the
  -- commit to finish instead of undoing state the commit
  -- is publishing.
  let claimed ← do
    tx.claimMutex.lock
    try
      let s ← stateRef.get
      match TxState.claimAbort s with
      | some s' =>
        stateRef.set s'
        pure true
      | none => pure false
    finally
      tx.claimMutex.unlock
  if !claimed then
    return .error { error := .txAborted }
  -- Phase 1 of design-mvcc/07 section 7.3: apply the
  -- deferred (spill-staged and contagion-deferred) entries,
  -- in operation order, before the Commit record is
  -- appended. An I/O failure here fails the commit the way
  -- a commit-flush failure does: no runtime rollback — the
  -- WAL decides the outcome at the next recovery, the spill
  -- file is left in place for the open-time cleanup, and
  -- if the WAL is involved its sticky poison applies. A
  -- non-I/O failure (a transient BufferFull, say) instead
  -- takes the ordinary abort path, which undoes whatever
  -- the phase applied.
  match ← applyDeferredEntries db stateRef with
  | .error e =>
    if e.error = .io then
      -- Resolve the transaction as ABORTED for visibility
      -- (07 section 7.3): phase 1 precedes the Commit
      -- record, so no Commit record for this transaction
      -- can ever reach the WAL — recovery will find a loser
      -- and undo it, deterministically. Publishing the
      -- aborted outcome here makes the in-process
      -- resolution the same one: the versions the phase
      -- managed to apply before the failure (and any
      -- applied at call time) stay physically in their
      -- chains — no runtime undo runs on this path — but
      -- with the creator resolved as aborted, no snapshot
      -- can ever see them. This differs from the two
      -- failure paths below (Commit-record append / flush)
      -- precisely in that the outcome there is genuinely
      -- undecided — the record may already be durable — so
      -- those publish nothing and let the WAL decide; here
      -- there is nothing left for the WAL to decide.
      let selfId := (← stateRef.get).id
      if !(← stateRef.get).writeSet.isEmpty then
        db.publishAborted selfId
      else
        db.retireTxStatus selfId
      releaseLocks db stateRef
      stateRef.modify fun st => { st with phase := .aborted }
      clearStagedCharges db stateRef
      stateRef.modify TxState.markTerminalDone
      return .error e
    let _ ← abortTransactionImpl db stateRef
    return .error e
  | .ok () => pure ()
  if !(← stateRef.get).writeSet.isEmpty then
    -- Append the Commit record, then flush the WAL up to
    -- and including its end: the durability point (03
    -- section 2.4).
    let record : LogRecord := { type := .commit }
    let recordSize := (encodeLogRecord record).size
    let appended ← match ← appendRecord db stateRef record with
      | .error e =>
        -- The transaction is aborted; its outcome is
        -- decided by the WAL content at the next recovery
        -- (07 section 2). No runtime rollback is attempted
        -- — the record may already be in the file.
        releaseLocks db stateRef
        stateRef.modify fun st => { st with phase := .aborted }
        clearStagedCharges db stateRef
        stateRef.modify TxState.markTerminalDone
        return .error e
      | .ok lsn => pure lsn
    match ← db.log.flushUpTo (appended + recordSize.toUInt64) with
    | .error e =>
      releaseLocks db stateRef
      stateRef.modify fun st => { st with phase := .aborted }
      clearStagedCharges db stateRef
      stateRef.modify TxState.markTerminalDone
      return .error e
    | .ok () => pure ()
    -- Publish the outcome (01 section 5.1): allocating the
    -- commit sequence and recording committed@csn in the
    -- status table is the single instant this transaction's
    -- versions become visible to snapshots taken from now
    -- on. (On the two failure paths above, no outcome is
    -- published: the WAL decides at recovery, in-process
    -- readers keep resolving the still-active creator as
    -- invisible, and check_usable's poisoned-Db rule keeps
    -- any snapshot read from observing the limbo state.)
    let selfId := (← stateRef.get).id
    let _ ← db.publishCommitted selfId
    -- Vacuum's delete-pressure bookkeeping (design-mvcc/05
    -- section 6): the scheduler's delete-count trigger arm
    -- measures the deletes committed since vacuum last ran.
    -- Counted here, at publication — the first moment the
    -- deletes are irrevocable — so a transaction that later
    -- aborts (or is still running) never arms the trigger
    -- for deletes that may yet be undone. One count per
    -- write-set entry of kind kDeleteMark: one per key
    -- this transaction marked deleted.
    let deleteMarks := (← stateRef.get).writeSet.foldl
      (fun acc e => if e.kind = .deleteMark then acc + 1
                    else acc) 0
    if deleteMarks > 0 then
      db.noteCommittedDeletes deleteMarks
    -- Free the overflow chains this transaction's
    -- overwrites detached (design-mvcc/06 section 5.3):
    -- publication is the point after which no rollback can
    -- restore the representations that referenced them.
    -- (The two failure paths above deliberately do NOT
    -- free: the WAL decides those transactions' outcomes at
    -- recovery, and their chains must survive for it.)
    -- Freeing is the unlogged bookkeeping update; a failure
    -- is ignored — a leaked chain is reclaimed by Phase 3's
    -- FSM rebuild, never a corruption.
    let detached := (← stateRef.get).detachedChains
    if !detached.isEmpty then
      let tree := db.tree
      for head in detached do
        let _ ← tree.chains.freeChain head
      stateRef.modify fun st => { st with detachedChains := #[] }
    -- The End record, off the critical path (03 section
    -- 2.4): the commit is already durable, so an append
    -- failure here does not uncommit it — the transaction
    -- is marked committed and its locks released, the error
    -- is reported to the caller, and recovery writes the
    -- missing End (04 section 3's Committing state exists
    -- for exactly this).
    let endAppended ← appendRecord db stateRef { type := .«end» }
    releaseLocks db stateRef
    stateRef.modify fun st => { st with phase := .committed }
    -- The terminal transition (07 section 8): the spill
    -- file — consumed by phase 1 — is unlinked and every
    -- memory charge released.
    closeSpillFile stateRef
    clearStagedCharges db stateRef
    stateRef.modify TxState.markTerminalDone
    match endAppended with
    | .error e => return .error e
    | .ok _ =>
      -- The commit is complete. Pump the deferred chain
      -- frees (06 section 5.3): this transaction has
      -- ended, so deferrals that were waiting on it drain
      -- now.
      let _ ← db.releaseDeferredChainFrees
      return .ok ()
  -- A read-only commit is a no-op apart from lock release
  -- (06 section 7); its status entry is retired — it
  -- published no versions and no deleter marks, so no
  -- reader can ever need its outcome.
  let selfId := (← stateRef.get).id
  db.retireTxStatus selfId
  releaseLocks db stateRef
  stateRef.modify fun st => { st with phase := .committed }
  closeSpillFile stateRef
  clearStagedCharges db stateRef
  stateRef.modify TxState.markTerminalDone
  -- A read-only transaction is exactly the witness
  -- deferred chain frees wait on (06 section 5.3): pump
  -- them now that it has ended.
  let _ ← db.releaseDeferredChainFrees
  return .ok ()

/-- `Tx::rollback`: the abort procedure, run under the
terminal-transition claim. -/
def rollback (tx : Tx) : IO (Result Unit) := do
  match ← checkUsable tx.db tx.state with
  | .error e => return .error e
  | .ok () => pure ()
  -- A rollback appends as much WAL as a commit does; the
  -- scheduler's workload notification in the append funnel
  -- covers it the same way (00 section 6.2).
  tx.abortTransaction

end Tx

end JomoDB
