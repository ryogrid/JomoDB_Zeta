/-
TxState — port of `src/core/tx_state.hpp` (design-mvcc/06
section 1): the internal per-transaction state behind the public
Tx handle. The header is a plain struct; all of the transaction
machinery — the operation protocol, the abort procedure, commit —
lives in `src/core/tx.cpp` and operates on it, and lands in
`JomoDB/Tx.lean`. This module owns the state itself and the pure
state transitions the header's data supports: the FNV-1a overlay
hash, staged-set push / discard / clear, the resident-key overlay
lookup, the lock-key bookkeeping rule, the one-stream slot's
release and exclusion check, and the terminal-transition claim.
The procedures that interleave this state with the budget, the
spill file's I/O, the tree and the WAL stay with Tx.lean, exactly
as they stay in tx.cpp.

Three types the header includes land here with their first
consumer (the `LogSpan` / `PageKind` precedent of PageDiff and
OverflowChain): `MemoryCharge` (from `src/tx/memory_budget.hpp`
— the RAII charge handle, here its data carrier; `MemoryBudget`
itself and the counter effects land in `JomoDB/Spill.lean`), and
`SpillReference` / the `SpillFile` state (from
`src/tx/spill_file.hpp`; the file's operations land in
`JomoDB/Spill.lean`).

Lean notes (see PORTING.md): the C++ `DbInner*` back-pointer is
wiring, not state — the Tx handle and every operation receive
the DbInner slices they need, as with the `DbInner&` members of
the classes ported earlier — so it has no field here. The two
`std::atomic<bool>` flags are plain fields: the claim step is
the pure transition `claimAbort`, and the wait on `terminalDone`
is a spin in the C++ abort procedure, which is Tx.lean's. The
`std::atomic` update-record counter is likewise a plain field,
incremented at the append site in Tx.lean's capture sink.
-/
import Std.Data.HashMap
import JomoDB.Api
import JomoDB.Page
import JomoDB.File

namespace JomoDB

-- ------------------------------------------------------------------
-- Memory charges (src/tx/memory_budget.hpp; the budget lands in
-- JomoDB/Spill.lean)
-- ------------------------------------------------------------------

/-- One RAII charge against the database's `MemoryBudget`
(design-mvcc/07 section 3.2): construction adds bytes to the
budget's total, destruction (or `reset()`) subtracts them exactly
once, and a default-constructed or moved-from handle charges
nothing. The C++ handle is a (budget pointer, byte count) pair;
the port's carrier keeps exactly the observable state — the byte
count and whether a budget stands behind it (`active` is the
C++ predicate: a budget and a positive count). The counter
effects themselves are `MemoryBudget` operations in
`JomoDB/Spill.lean`: the budget is the owning DbInner's, reached
at the charge and discharge sites through the injected DbInner
slices, as everywhere in this port. -/
structure MemoryCharge where
  /-- The charged byte count (0 once discharged). -/
  bytes : UInt64 := 0
  /-- Whether a budget stands behind the handle (the C++
  `budget_ != nullptr`). -/
  engaged : Bool := false
  deriving DecidableEq, Inhabited

namespace MemoryCharge

/-- The C++ `active()`: a budget is held and the count is
positive. -/
def active (c : MemoryCharge) : Bool := c.engaged && c.bytes > 0

/-- The discharged handle — the state the C++ `reset()` and a
move leave behind (no budget, no bytes). The matching counter
decrement is the budget operation the discharging site performs
(see the type's comment). -/
def discharged : MemoryCharge := {}

end MemoryCharge

-- ------------------------------------------------------------------
-- Spill references and the spill file's state
-- (src/tx/spill_file.hpp; the operations land in JomoDB/Spill.lean)
-- ------------------------------------------------------------------

/-- What a staged write-set entry keeps for a spilled payload
(design-mvcc/07 section 6.3): the record's absolute file offset
plus its key/value lengths and kind, duplicated from the record
header so a read can pread exactly the payload and sanity-check
the header it lands on. A few dozen bytes: charged as
bookkeeping, never as payload. -/
structure SpillReference where
  /-- Absolute offset of the record header. -/
  offset : UInt64 := 0
  keyLength : UInt64 := 0
  /-- 0 for a key-only record. -/
  valueLength : UInt64 := 0
  /-- The record kind (`kSpillPutPayload` / `kSpillKeyOnly`). -/
  kind : UInt8 := 0
  deriving DecidableEq, Inhabited

/-- `SpillRecordKind::kSpillPutPayload`: key bytes followed by
value bytes. -/
def kSpillPutPayload : UInt8 := 1

/-- `SpillRecordKind::kSpillKeyOnly`: key bytes only (a Delete's
key, or the retained oversized key of a Put whose value is
staged elsewhere). -/
def kSpillKeyOnly : UInt8 := 2

/-- The state of one transaction's spill file (design-mvcc/07
section 6): the volatile on-disk staging of its oversized
payloads, named `filepath + ".spill." + <txid>` next to the DB
file, created lazily at the transaction's first spill and
unlinked at its terminal transition. The C++ class's operations
(append, read back, streaming key comparisons, unlink) land in
`JomoDB/Spill.lean`; this is the state they operate on — the
owned file, its path, the owning transaction, and the append
point (records are written at the tracked end offset and never
modified). -/
structure SpillFile where
  file : File
  path : String
  owner : TxId
  /-- The append point (after the header). -/
  endOffset : UInt64 := 0
  deriving Inhabited

-- ------------------------------------------------------------------
-- The transaction state (src/core/tx_state.hpp)
-- ------------------------------------------------------------------

/-- The transaction lifecycle (`TxState::Phase`): active, then
exactly one terminal transition. -/
inductive TxPhase where
  | active
  | committed
  | aborted
  deriving DecidableEq, Repr, Inhabited

/-- The kind of a write-set entry (`TxState::WriteEntry::Kind`):
the version-level inverse of the forward operation that pushed
it (design-mvcc/01 sections 4.3 rule 2 and 5.3). -/
inductive WriteEntryKind where
  /-- The operation inserted a new version cell (creator = this
  transaction). Undo removes that cell, exposing the previous
  head again. -/
  | insertVersion
  /-- The operation rewrote this transaction's own live version
  in place. Undo rewrites the cell's value back to the entry's
  `before` representation. -/
  | overwriteOwn
  /-- The operation set the head version's deleter field to this
  transaction. Undo clears the mark. -/
  | deleteMark
  /-- The operation converted ANOTHER transaction's head version
  from its inline value representation to a chained one
  (design-mvcc/06 section 3.4). Undo rewrites the cell named by
  `targetCreator` back to `before`. The entry is pushed BEFORE
  the `insertVersion` entry of the same Put, so reverse-order
  undo removes the new version first and converts back second. -/
  | convertValue
  deriving DecidableEq, Repr, Inhabited

/-- One entry of the write set (`TxState::WriteEntry`): one per
Put/Delete that modified a page, in operation order. Entries are
processed in reverse order at undo, so when an entry's undo runs,
every later operation on the same key has already been undone and
the chain head is exactly the cell the entry's operation left
behind. -/
structure WriteEntry where
  kind : WriteEntryKind := .insertVersion
  key : ByteArray := ByteArray.empty
  /-- The value REPRESENTATION the undo restores (design-mvcc/06
  section 3.1: stored bytes plus chain head), not just bytes —
  undoing an overwrite or a conversion must restore the cell's
  chain head too. Unused (`none`) for `insertVersion`;
  informational for `deleteMark`. -/
  before : Option ValueData := Option.none
  /-- `convertValue` only: the creator of the converted cell. -/
  targetCreator : TxId := 0
  /-- The chain head before the operation: the compensating
  CLR's undo-next LSN. -/
  firstLsn : Lsn := 0
  /-- The operation's last forward record. -/
  lastLsn : Lsn := 0
  /-- Whether the forward operation performed a split (a nested
  top action the abort procedure closes with a dummy CLR). -/
  split : Bool := false
  deriving DecidableEq, Inhabited

/-- The kind of a staged write (`TxState::StagedWrite::Kind`). -/
inductive StagedWriteKind where
  | put
  | delete
  deriving DecidableEq, Repr, Inhabited

/-- One entry of the staged write set (`TxState::StagedWrite`):
one per Put/Delete, in operation order (design-mvcc/07 section
4). This is the STAGING record of the operation — where its key
and payload live until they are applied — distinct from the
write set, which is the rollback record of the operations that
DID apply. A memory-staged entry is applied during the
Put/Delete call and then releases its value charge; a
spill-staged entry is NOT applied during the call — it applies
at commit, in operation order — and once a key has an unapplied
entry, every later entry for that key defers too (the contagion
rule, 07 sections 4 and 5.3). Own reads resolve through the
latest entry (07 section 7.2). -/
structure StagedWrite where
  kind : StagedWriteKind := .put
  /-- The retained key, when memory-resident. When the entry is
  spilled, `keyRef` names its spill record and the entry keeps
  no second copy (07 invariant 2). -/
  key : ByteArray := ByteArray.empty
  keyRef : Option SpillReference := Option.none
  /-- For a Put, the payload when memory-resident. Resident
  whole or spilled whole, never split (07 invariant 3). Cleared
  when the entry applies. -/
  value : ByteArray := ByteArray.empty
  valueRef : Option SpillReference := Option.none
  /-- The third payload home (design-mvcc/08 section 2.4):
  chain-resident. A stream_put whose finish() deferred behind
  an earlier unapplied entry leaves its value in the overflow
  chain the stream already wrote; the entry names that chain
  instead of staged bytes or a spill reference. Mutually
  exclusive with `value` / `valueRef` as the payload's home.
  The chain is in the transaction's `createdChains`, so an
  abort before commit frees it by the ordinary rule. Cleared
  when the entry applies, like the other homes. -/
  valueChainHead : Option PageId := Option.none
  /-- The chain-resident payload's total length (with
  `valueChainHead`). -/
  valueChainLength : UInt64 := 0
  /-- FNV-1a hash of the key bytes: the overlay index's bucket
  key. The index stores no key bytes itself, so a spilled key
  is retained exactly once (in its file). -/
  keyHash : UInt64 := 0
  /-- The tree has seen this entry. -/
  applied : Bool := false
  /-- Application is deferred to commit: the entry is
  spill-staged, or an earlier entry for the same key is
  unapplied and the contagion rule defers this one too. -/
  deferred : Bool := false
  /-- RAII charges (07 section 3.2): the entry's descriptor (a
  fixed bookkeeping amount), its resident key bytes, and its
  resident value bytes. The value charge is discharged when
  the entry applies; the rest when the staged set is cleared
  at the terminal transition. -/
  descriptorCharge : MemoryCharge := {}
  keyCharge : MemoryCharge := {}
  valueCharge : MemoryCharge := {}
  deriving DecidableEq, Inhabited

/-- The identity of a stream state object, for the one-stream
slot's `owner`. The C++ slot holds a `void*` to the stream's
state object (`PutStreamState` / `GetStreamState` /
`ScanStreamState` of `src/core/stream_state.hpp`) and the
transaction layer compares it by pointer identity — a slot is
released only by the stream that holds it, and the terminal
transitions reach the object through it to discard or close
the stream. The port's stream states land in Phase 8
(`JomoDB/Stream.lean`); the slot carries this token, minted one
per stream state and stored in both, so the identity
comparison is preserved exactly. The dereference — marking the
stream closed, releasing a scan stream's ticket — is over the
concrete states and lands with them. -/
structure StreamOwner where
  id : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Which stream, if any, holds the one-stream slot
(`TxState::StreamSlot::Kind`). -/
inductive StreamSlotKind where
  | empty
  | put
  | get
  | scan
  deriving DecidableEq, Repr, Inhabited

/-- The one-stream slot (design-mvcc/08 section 1.2): at most
one stream is open on a transaction at any moment — any kind,
any key. The slot records the open stream's kind and what the
transaction layer's own checks need without the stream object:
a put stream's key (the same-key exclusion for put/delete_) and
a scan stream's range bounds (the in-range write refusal of 08
section 5.1). Claimed only when an open succeeds; released by
finish()/close()/destruction, or by the discard at the terminal
transition. -/
structure StreamSlot where
  kind : StreamSlotKind := .empty
  /-- `put` only: the stream's key. -/
  key : ByteArray := ByteArray.empty
  /-- `scan` only: the bounds as given (empty = unbounded, as
  in scan_range). -/
  scanStart : ByteArray := ByteArray.empty
  scanEnd : ByteArray := ByteArray.empty
  /-- The stream state object's identity (see `StreamOwner`). -/
  owner : Option StreamOwner := Option.none
  deriving DecidableEq, Inhabited

/-- The internal per-transaction state (`TxState`). Owned by
the Tx handle; the DbInner registry of live transactions refers
to these states. The C++ struct's `DbInner* db` back-pointer has
no field here: it is wiring, and the handle and operations
receive the DbInner slices they need (see the module comment
and PORTING.md). -/
structure TxState where
  id : TxId := 0
  phase : TxPhase := .active
  /-- The terminal-transition claim (design-mvcc/02 section
  5.3's shutdown hazard): `abort_transaction` can be entered for
  the same state from two threads at once, and the procedure
  mutates shared per-transaction state, so it must run exactly
  once. The first caller claims it here; a later caller waits
  on `terminalDone` for the claim owner to finish. The C++
  fields are `std::atomic<bool>`; see `claimAbort`. -/
  abortClaimed : Bool := false
  /-- Set when a terminal transition has fully run: releases
  any `abort_transaction` caller waiting on the claim above. -/
  terminalDone : Bool := false
  /-- The MVCC snapshot sequence S(T) (design-mvcc/01 sections
  2 and 4.2): the commit sequence at Db::begin, fixed for the
  transaction's life. Get/ScanRange resolve every key's version
  chain against it; writes ignore it (they act on the latest
  state under the key lock, 01 section 5.3). -/
  snapshot : UInt64 := 0
  /-- The rollback record: one entry per Put/Delete that
  modified a page, in operation order (see `WriteEntry`). -/
  writeSet : Array WriteEntry := #[]
  /-- The number of Update WAL records this transaction has
  appended (design-mvcc/02 section 5.1, victim criterion 1:
  "fewest Update records written"). Counted at the append site
  in tx.cpp's capture sink — NOT derived from the write set,
  which counts operations, not records. The C++ field is
  `std::atomic`: the lock manager's victim selection reads it
  from another thread while the owning thread appends. -/
  updateRecordCount : UInt64 := 0
  /-- Overflow chains this transaction created (design-mvcc/06
  sections 5.3 and 5.4): the heads of the key chains, value
  chains and conversion chains its operations wrote, in
  creation order. On abort they are released after the undo
  completes (the undo may still read them — a conversion's
  undo restores the inline representation, after which the
  conversion chain is unreferenced) — released, not freed:
  DbInner's deferred-free rule (06 section 5.3) frees each
  one only once every transaction that was active at the
  abort has ended, because a reader may hold a conversion
  chain's address under no latch. On commit they stay: the
  committed cells reference them. -/
  createdChains : Array PageId := #[]
  /-- Overflow chains this transaction's operations detached
  from their cells (the superseded value chain of an in-place
  overwrite). They are freed at commit (after publication) or
  after an abort's undo completes — never earlier: until then,
  a rollback may still restore the representation that
  references them. -/
  detachedChains : Array PageId := #[]
  /-- The keys for which this transaction inserted a version
  cell, in operation order (design-mvcc/01 section 4.2): the
  created-version list exists so commit/abort bookkeeping and
  vacuum can find the transaction's versions without scanning
  pages. (The write set is the rollback mechanism; this list
  is the census.) -/
  createdVersions : Array ByteArray := #[]
  /-- Keys this transaction holds locks on, in acquisition
  order, each at most once (re-requests do not duplicate the
  entry). Release-all iterates this list (06 section 2.4). -/
  lockKeys : Array ByteArray := #[]
  /-- LSN of this transaction's most recent WAL record (0 =
  none yet): the prev-LSN chain head for the next record the
  transaction appends (Update, CLR, Commit, Abort, End). -/
  lastLsn : Lsn := 0
  /-- The staged write set (design-mvcc/07 section 4; see
  `StagedWrite`). -/
  stagedWrites : Array StagedWrite := #[]
  /-- The overlay index of 07 section 7.2: key hash -> the
  staged-write indices with that hash, in operation order. The
  latest entry for a key is the last index in its bucket whose
  key actually equals the query (hash collisions are verified
  by comparison, against the staged copy or the spill record).
  Reads never walk a key's earlier entries. -/
  stagedIndex : Std.HashMap UInt64 (Array Nat) := ∅
  /-- This transaction's spill file, created lazily at its
  first spill (07 section 6.1). Unlinked at the terminal
  transition; a commit that fails midway leaves it for the
  open-time cleanup (07 section 7.3). -/
  spillFile : Option SpillFile := Option.none
  /-- The fixed per-transaction bookkeeping charge (07 section
  2): taken at Begin, released at the terminal transition (or
  by destruction for a transaction that never began cleanly). -/
  bookkeepingCharge : MemoryCharge := {}
  /-- The one-stream slot (design-mvcc/08 section 1.2). -/
  streamSlot : StreamSlot := {}

instance : Inhabited TxState := ⟨{}⟩

namespace TxState

/-- Whether the transaction is still active (the guard every
operation checks first: a non-active transaction's operations
report `TxNotActive`). -/
def isActive (s : TxState) : Bool := s.phase == .active

-- ------------------------------------------------------------------
-- The overlay hash and index (src/core/tx.cpp's file-local helpers)
-- ------------------------------------------------------------------

/-- FNV-1a over the key bytes: the overlay index's bucket hash.
The index stores hashes and entry indices only — never a second
copy of the key bytes (07 invariant 2); collisions are resolved
by comparing against the staged copy or the spill record. -/
def hashKey (key : ByteArray) : UInt64 :=
  key.data.foldl (fun h b => (h ^^^ b.toUInt64) * 1099511628211)
    14695981039346656037

/-- Appends a fully formed staged entry and indexes it under
its key hash, returning the updated state and the entry's
index: the common tail of tx.cpp's `stage_put`, `stage_delete`
and `stage_streamed`. The staging decision itself — where the
key and payload live, and the entry's `deferred` flag (spill
staging, or the contagion rule over the previously latest
entry) — is the caller's, made with the budget and the spill
file in hand (07 sections 5.1/5.2); the entry arrives with
every field set. -/
def pushStaged (s : TxState) (e : StagedWrite) :
    TxState × Nat :=
  let index := s.stagedWrites.size
  let bucket := (s.stagedIndex.get? e.keyHash).getD #[]
  ({ s with
     stagedWrites := s.stagedWrites.push e
     stagedIndex := s.stagedIndex.insert e.keyHash (bucket.push index) },
   index)

/-- The index of the latest staged entry for `key` among the
entries whose key is memory-resident, or `none`: the bucket for
the key's hash is walked from the back, and the first entry
whose staged key copy equals the query wins (07 section 7.2 —
reads never consult earlier entries). This is the pure core of
tx.cpp's `find_latest_staged`: an entry whose key is spilled
keeps no copy here, so it cannot be compared without the spill
file — the transaction layer's IO form compares those through
the file (`staged_key_equals`) and is the one operations use.
A spilled entry is therefore skipped here, never matched. -/
def findLatestStagedResident (s : TxState) (key : ByteArray) :
    Option Nat := do
  let bucket ← s.stagedIndex.get? (hashKey key)
  bucket.findSomeRev? fun index =>
    match s.stagedWrites[index]? with
    | Option.some entry =>
      if entry.keyRef.isNone && entry.key == key then
        Option.some index
      else
        Option.none
    | Option.none => Option.none

/-- Whether any staged entry still references the spill file
(through a spilled key or a spilled value): the condition under
which `discardStaged` retires the file. -/
def spillReferenced (s : TxState) : Bool :=
  s.stagedWrites.any fun e => e.keyRef.isSome || e.valueRef.isSome

/-- Removes a staged entry (tx.cpp's `discard_staged` — the
Delete-that-found-nothing path: the operation is not staged
after all, and its charges are released with it). The C++
requires the entry to be the most recently staged one; the
surgery itself is general — the index is removed from its hash
bucket (an emptied bucket is dropped) and the entry from the
staged array. If the transaction has a spill file and no
remaining entry references it, the file slot is cleared and
the file is handed back for the caller to unlink and close
(the C++ closes it inline through `close_spill_file`); the
entry's charges are the caller's to discharge against the
budget, as everywhere in this port. An out-of-range index
leaves the state unchanged. -/
def discardStaged (s : TxState) (index : Nat) :
    TxState × Option SpillFile :=
  match s.stagedWrites[index]? with
  | Option.none => (s, Option.none)
  | Option.some entry =>
    let bucket :=
      ((s.stagedIndex.get? entry.keyHash).getD #[]).filter (· != index)
    let stagedIndex :=
      if bucket.isEmpty then s.stagedIndex.erase entry.keyHash
      else s.stagedIndex.insert entry.keyHash bucket
    let stagedWrites :=
      (s.stagedWrites.extract 0 index) ++
        s.stagedWrites.extract (index + 1) s.stagedWrites.size
    let s := { s with stagedWrites, stagedIndex }
    if s.spillFile.isSome && !spillReferenced s then
      ({ s with spillFile := Option.none }, s.spillFile)
    else
      (s, Option.none)

/-- The total charge the terminal transition's staged-set clear
releases (tx.cpp's `clear_staged_charges`, the RAII side):
every staged entry's descriptor, key and value charges, plus
the per-transaction bookkeeping charge. The caller discharges
this total against the budget as it performs the clear. -/
def heldChargeBytes (s : TxState) : UInt64 :=
  s.stagedWrites.foldl
    (fun acc e =>
      acc + e.descriptorCharge.bytes + e.keyCharge.bytes +
        e.valueCharge.bytes)
    s.bookkeepingCharge.bytes

/-- Clears the staged write set and its overlay index, and
discharges the bookkeeping charge (tx.cpp's
`clear_staged_charges`): called at every terminal transition.
The spill file OBJECT is left alone here — its unlink is the
terminal transition's separate step, and a failed commit
deliberately leaves both the file and the handle for the
open-time cleanup. The charges' counter release is the
caller's (see `heldChargeBytes`). -/
def clearStaged (s : TxState) : TxState :=
  { s with
    stagedWrites := #[]
    stagedIndex := ∅
    bookkeepingCharge := MemoryCharge.discharged }

/-- Records a lock acquisition in the lock list (tx.cpp's
acquisition bookkeeping): the key is appended in acquisition
order only if the transaction does not already hold it —
re-requests do not duplicate the entry. -/
def noteLockKey (s : TxState) (key : ByteArray) : TxState :=
  if s.lockKeys.contains key then s
  else { s with lockKeys := s.lockKeys.push key }

-- ------------------------------------------------------------------
-- The one-stream slot (design-mvcc/08 section 1.2)
-- ------------------------------------------------------------------

/-- Releases the stream slot when it is held by `owner`:
finish()/close() and the stream destructors call this (tx.cpp's
`release_stream_slot`); a slot held by another stream, or by
none, is left alone. -/
def releaseStreamSlot (s : TxState) (owner : StreamOwner) :
    TxState :=
  if s.streamSlot.owner == Option.some owner then
    { s with streamSlot := {} }
  else
    s

/-- Takes the open stream's slot, if any, clearing it: the
state half of tx.cpp's `discard_open_stream`, which the
terminal transitions call. The returned slot's kind and owner
tell the caller which stream state to mark closed (and, for a
scan stream, whose operation ticket to release) — that
dereference is over the concrete stream states and lands with
them (Phase 8); a put stream's artefacts stay where they are,
owned by the abort procedure's chain cleanup (08 section 3.5). -/
def takeStreamSlot (s : TxState) : TxState × StreamSlot :=
  ({ s with streamSlot := {} }, s.streamSlot)

/-- `memcmp` ordering over two byte strings: the first
differing byte decides (as unsigned bytes), then the shorter
string sorts first. (The tree layer's private copy is the same
function.) -/
private def byteCompare (a b : ByteArray) : Int := Id.run do
  let n := min a.size b.size
  for i in [0:n] do
    if a[i]! != b[i]! then
      return if a[i]! < b[i]! then -1 else 1
  if a.size < b.size then return -1
  if a.size > b.size then return 1
  return 0

/-- The stream exclusions put/delete_ check before staging or
locking anything (tx.cpp's `check_stream_exclusion`; 08
sections 1.2 and 5.1): while a put stream is open on a key, a
regular put/delete_ of that key is `InvalidArgument`; while a
scan stream is open, a put/delete_ of an in-range key is. Read
streams exclude nothing. The rejections change no state and
never abort. -/
def checkStreamExclusion (s : TxState) (key : ByteArray) :
    Result Unit :=
  match s.streamSlot.kind with
  | .put =>
    if s.streamSlot.key == key then
      .error { error := .invalidArgument }
    else
      .ok ()
  | .scan =>
    let start := s.streamSlot.scanStart
    let stop := s.streamSlot.scanEnd
    -- An empty range (non-empty start >= end) refuses nothing;
    -- membership is the bound convention of 08 section 5.1:
    -- start inclusive, end exclusive, empty bound = unbounded.
    let emptyRange :=
      !start.isEmpty && !stop.isEmpty && byteCompare start stop >= 0
    let inRange := !emptyRange &&
      (start.isEmpty || byteCompare key start >= 0) &&
      (stop.isEmpty || byteCompare key stop < 0)
    if inRange then
      .error { error := .invalidArgument }
    else
      .ok ()
  | _ => .ok ()

-- ------------------------------------------------------------------
-- The terminal-transition claim (design-mvcc/02 section 5.3)
-- ------------------------------------------------------------------

/-- The claim step of the terminal-transition protocol
(tx.cpp's `abort_transaction` prologue): `some` state with the
claim taken, if this caller is the first — it runs the
procedure. `none` if a caller already claimed the transition:
that caller waits for `terminalDone` instead of running the
procedure twice (the wait is a spin in the C++ procedure and
lands with it in Tx.lean). -/
def claimAbort (s : TxState) : Option TxState :=
  if s.abortClaimed then Option.none
  else Option.some { s with abortClaimed := true }

/-- Marks the terminal transition fully run, releasing any
caller waiting on the claim. -/
def markTerminalDone (s : TxState) : TxState :=
  { s with terminalDone := true }

end TxState

end JomoDB
