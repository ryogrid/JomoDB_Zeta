/-
DbInner — port of `src/core/db_inner.hpp` / `src/core/db_inner.cpp`:
the shared internal state behind the Db handle (decision D12). It
holds the disk manager, the (segmented, ARIES) log manager, the
buffer pool and the lock manager; the page allocator lives here
(02 section 6), the root latch guards the in-memory root PageId
(01 section 4), and a registry tracks live transactions so the
internal close can force-roll-back the ones still active and
shutdown can abort and account for every one of them (06
section 1). Restart state lives in the meta page (03 section 6):
two copies inside the DB file, published alternately with
increasing generations; the checkpoint protocol of 03 section 4
runs through `takeCheckpoint` (sharp) and `runCheckpoint` (fuzzy)
over the `CheckpointDb` slice assembled here; recovery is
`JomoDB/Recovery.lean`. The configuration the instance was
opened with (00 section 4) is stored here and consumed by the
scheduler (00 section 6), the text logger, and the components'
own settings.

The static open procedures of db_inner.cpp — `create` and
`open_existing`, with the fresh-file writer, the option checks
and the 03 section 6.5 ladder — are the Open task and land in
`JomoDB/Open.lean`; this module is the constructor those
procedures call and every member operation they (and every
other layer) consume, including the concrete
`ChainDb` / `TreeDb` / `CheckpointDb` / `RecoveryDb` / `TxDb` /
`VacuumDb` slices the earlier phases injected. See PORTING.md
for the representation notes.
-/
import Std.Data.TreeMap
import JomoDB.Api
import JomoDB.Config
import JomoDB.TextLog
import JomoDB.Page
import JomoDB.DiskManager
import JomoDB.BufferPool
import JomoDB.MetaPage
import JomoDB.FreeSpaceMap
import JomoDB.OverflowChain
import JomoDB.Tree
import JomoDB.LogRecord
import JomoDB.LogManager
import JomoDB.Checkpoint
import JomoDB.Recovery
import JomoDB.TxState
import JomoDB.VersionStore
import JomoDB.Spill
import JomoDB.LockManager
import JomoDB.Tx
import JomoDB.Scheduler
import JomoDB.Vacuum

namespace JomoDB

-- ------------------------------------------------------------------
-- Page-kind bookkeeping vocabulary (db_inner.hpp)
-- ------------------------------------------------------------------

/-- One page's kind/state record as the bookkeeping's callers
see it (C++ `DbInner::PageKindEntry`): the FSM entry for the
page, translated back — the FSM's Empty and Quarantined states
read as `inTree` (the page is in the tree; emptiness is the
FSM's finer distinction), and a page the FSM knows nothing
about reads as the default, an in-use overflow page. The
`PageKind` / `PageState` types themselves landed in
`JomoDB/OverflowChain.lean` with their first consumer. -/
structure PageKindEntry where
  kind : PageKind := .overflow
  state : PageState := .inUse
  deriving DecidableEq, Repr, Inhabited

/-- Bookkeeping kind → FSM kind (db_inner.cpp's `to_fsm_kind`). -/
private def toFsmKind : PageKind → FsmKind
  | .treeLeaf => .treeLeaf
  | .treeInternal => .treeInternal
  | .overflow => .overflow

/-- Bookkeeping state → FSM state (db_inner.cpp's
`to_fsm_state`). -/
private def toFsmState : PageState → FsmState
  | .inTree => .inTree
  | .inUse => .inUse
  | .free => .free

/-- FSM kind → bookkeeping kind (db_inner.cpp's
`to_page_kind`): a `none` kind — a page the FSM knows nothing
about — reads as the bookkeeping's own default, overflow. -/
private def toPageKind : FsmKind → PageKind
  | .treeLeaf => .treeLeaf
  | .treeInternal => .treeInternal
  | .overflow => .overflow
  | .none => .overflow

/-- FSM state → bookkeeping state (db_inner.cpp's
`to_page_state`): Empty, Quarantined and None all read back
as `inTree`. -/
private def toPageState : FsmState → PageState
  | .inTree => .inTree
  | .empty => .inTree
  | .quarantined => .inTree
  | .none => .inTree
  | .inUse => .inUse
  | .free => .free

-- ------------------------------------------------------------------
-- State
-- ------------------------------------------------------------------

/-- One status-table entry (the C++ private
`DbInner::StatusEntry`): the published kind and, for a
committed outcome, its commit sequence. -/
private structure StatusEntry where
  kind : TxStatusKind := .active
  commitSequence : UInt64 := 0
  deriving Inhabited

/-- DbInner's compound mutable state, held in one `IO.Ref`
behind the per-group mutexes of the C++ (att_mutex_,
status_mutex_, registry_mutex_, allocator_mutex_ for the
meta page and its current-copy marker, op_ticket_mutex_,
quarantine_mutex_, the root latch, close_mutex_ for the two
termination flags). The C++ atomics (closed_, closing_,
next_tx_id_, the epoch counter, the delete counters, the
checkpoint bookkeeping) are separate refs beside it, as in
the port's other stateful components. -/
private structure DbInnerState where
  /-- The current meta page content (under allocatorMutex). -/
  metaPage : MetaPage
  /-- The physical copy holding `meta` as the newest valid
  generation; a publish writes the other one (under
  allocatorMutex). -/
  metaCopy : MetaCopy
  /-- The in-memory root PageID (under the root latch). -/
  rootId : PageId
  /-- The in-memory active transaction table (under
  attMutex): one entry per transaction that has appended at
  least one record and not yet its End record. -/
  att : Std.TreeMap TxId AttEntry := ∅
  /-- The MVCC status table (under statusMutex). -/
  statusTable : Std.TreeMap TxId StatusEntry := ∅
  /-- The commit sequence (under statusMutex): 0 at open,
  publication allocates by incrementing first. -/
  commitSeq : UInt64 := 0
  /-- Aborted outcomes whose drop is deferred until the
  operation epoch passes a recorded point (under
  statusMutex): TxId → the largest release point among the
  quarantined batches that named the transaction. -/
  deferredAbortedDrops : Std.TreeMap TxId UInt64 := ∅
  /-- The live-transaction registry (under registryMutex),
  keyed by transaction ID (the port's registration signature
  passes the ID with the state ref, and IDs are unique). -/
  registry : Array (TxId × IO.Ref TxState) := #[]
  /-- Ticket numbers currently in flight (under
  opTicketMutex). -/
  activeOpTickets : Array UInt64 := #[]
  /-- Quarantined tree PageID → its release point (under
  quarantineMutex). -/
  quarantine : Std.TreeMap PageId UInt64 := ∅
  /-- Deferred chain frees (06 section 5.3, under
  deferredChainMutex): chain heads an abort released, each
  with the transaction-ID bound of its deferral — a chain
  is freed once no active transaction below the bound
  remains. In-memory only, like the quarantine's release
  points. -/
  deferredChainFrees : Array (PageId × TxId) := #[]
  /-- The highest append end the append path has already
  notified the scheduler about (under attMutex). -/
  walNotifiedLsn : Lsn := 0
  /-- The internal close has run its protocol (under
  closeMutex). -/
  closeAttempted : Bool := false
  /-- A graceful shutdown has completed (under closeMutex). -/
  shutdownDone : Bool := false
  deriving Inhabited

/-- The shared internal state behind the Db handle (C++
`DbInner`). The subsystem handles are the C++ public members
(`disk`, `log`, `pool`, `locks`) and the accessors the header
exposes (`fsm()`, `config()`, `memory_budget()`, `text_log()`,
`scheduler()`, `path()`); everything else is the private
bookkeeping the operations below serialise. -/
structure DbInner where
  disk : DiskManager
  log : LogManager
  pool : BufferPool
  locks : LockManager
  /-- The free space map (05 section 2), owned here next to
  the buffer pool, as the design prescribes. -/
  fsm : FreeSpaceMap
  /-- The database file path (the log segments and spill
  files derive their names from it). -/
  path : String
  /-- The configuration this instance was opened with (00
  section 4.3). -/
  config : Config
  /-- Where that configuration came from (the file read, or
  empty for the compiled-in defaults). -/
  configSource : String
  textLog : TextLog
  /-- The transaction memory budget (07 section 3), built
  from the loaded configuration's
  `memory_transaction_limit_bytes`. -/
  budget : MemoryBudget
  /-- The background scheduler (00 section 6); its thread is
  started by `startScheduler` at the end of a successful
  open and stopped at the beginning of `shutdown` / `close`. -/
  scheduler : Scheduler
  attMutex : Std.BaseMutex
  allocatorMutex : Std.BaseMutex
  checkpointMutex : Std.BaseMutex
  registryMutex : Std.BaseMutex
  statusMutex : Std.BaseMutex
  opTicketMutex : Std.BaseMutex
  quarantineMutex : Std.BaseMutex
  deferredChainMutex : Std.BaseMutex
  closeMutex : Std.BaseMutex
  /-- The root latch (the C++ `std::shared_mutex`; the port
  takes it exclusively for reads too — see PORTING.md). -/
  rootMutex : Std.BaseMutex
  closedRef : IO.Ref Bool
  closingRef : IO.Ref Bool
  nextTxIdRef : IO.Ref UInt64
  lastCkptEndLsnRef : IO.Ref Lsn
  checkpointWalBaseRef : IO.Ref Lsn
  opTicketsIssuedRef : IO.Ref UInt64
  committedDeletesRef : IO.Ref UInt64
  vacuumDeleteBaselineRef : IO.Ref UInt64
  state : IO.Ref DbInnerState

namespace DbInner

-- ------------------------------------------------------------------
-- Lock helpers (the C++ lock_guard scopes)
-- ------------------------------------------------------------------

private def withAttLock (inner : DbInner) (k : IO α) : IO α := do
  inner.attMutex.lock
  try k finally inner.attMutex.unlock

private def withAllocatorLock (inner : DbInner) (k : IO α) :
    IO α := do
  inner.allocatorMutex.lock
  try k finally inner.allocatorMutex.unlock

private def withCheckpointLock (inner : DbInner) (k : IO α) :
    IO α := do
  inner.checkpointMutex.lock
  try k finally inner.checkpointMutex.unlock

private def withRegistryLock (inner : DbInner) (k : IO α) :
    IO α := do
  inner.registryMutex.lock
  try k finally inner.registryMutex.unlock

private def withStatusLock (inner : DbInner) (k : IO α) :
    IO α := do
  inner.statusMutex.lock
  try k finally inner.statusMutex.unlock

private def withOpTicketLock (inner : DbInner) (k : IO α) :
    IO α := do
  inner.opTicketMutex.lock
  try k finally inner.opTicketMutex.unlock

private def withQuarantineLock (inner : DbInner) (k : IO α) :
    IO α := do
  inner.quarantineMutex.lock
  try k finally inner.quarantineMutex.unlock

private def withDeferredChainLock (inner : DbInner)
    (k : IO α) : IO α := do
  inner.deferredChainMutex.lock
  try k finally inner.deferredChainMutex.unlock

private def withCloseLock (inner : DbInner) (k : IO α) :
    IO α := do
  inner.closeMutex.lock
  try k finally inner.closeMutex.unlock

private def withRootLock (inner : DbInner) (k : IO α) :
    IO α := do
  inner.rootMutex.lock
  try k finally inner.rootMutex.unlock

-- ------------------------------------------------------------------
-- Atomic accessors
-- ------------------------------------------------------------------

/-- Whether the internal close / a completed shutdown has
sealed the instance (C++ `is_closed`). -/
def isClosed (inner : DbInner) : IO Bool := inner.closedRef.get

/-- The closing state (C++ `is_closing`): set before
shutdown's abort pass; refuses new transactions while the
tree stays usable for the aborts' undo. -/
def isClosing (inner : DbInner) : IO Bool := inner.closingRef.get

/-- Transaction IDs come from this counter (06 section 1):
the fetch-and-add the C++ performs on `next_tx_id_`. The
meta page's `nextTxId` is refreshed from it whenever the
meta page is rewritten, and the open path seeds the counter
past the log's maximum, so an ID is never reused. -/
def allocateTxId (inner : DbInner) : IO TxId :=
  inner.nextTxIdRef.modifyGet fun n => (n, n + 1)

/-- The FPI reference point of 03 section 3.1: the end LSN
of the last completed checkpoint (C++
`last_checkpoint_end_lsn`). -/
def lastCheckpointEndLsn (inner : DbInner) : IO Lsn :=
  inner.lastCkptEndLsnRef.get

/-- Advances the FPI reference point to a completed
checkpoint's End LSN (C++ `note_checkpoint_end`). Set by
`takeCheckpoint`'s protocol (through the CheckpointDb slice)
and, at open, from the meta page. The pool's epoch FPI memory
is pruned at the same moment (Stage 8): entries for pages
clean at this completion are dropped, since such a page's
next first modification fires the FPI trigger against the
new reference point and records a fresh entry, while pages
still dirty keep theirs. At open the pool is fresh and the
memory empty, so the prune there is a no-op; at the
recovery-end checkpoint it is what empties the memory the
recovery sinks recorded, so the epoch restarts coherently
with the open. -/
def noteCheckpointEnd (inner : DbInner) (endLsn : Lsn) :
    IO Unit := do
  inner.lastCkptEndLsnRef.set endLsn
  inner.pool.pruneEpochFpi

/-- WAL bytes appended since the last completed checkpoint
(any kind): the append position now minus the append
position captured when that checkpoint completed (00
section 6.2). Measured from the completion point, so a
checkpoint's own End record never counts toward
re-triggering its successor. -/
def walAppendedSinceCheckpoint (inner : DbInner) : IO UInt64 := do
  let next ← inner.log.nextLsn
  let base ← inner.checkpointWalBaseRef.get
  return if next >= base then next - base else 0

/-- Reports the deletes transactions have COMMITTED since
vacuum last ran (05 section 6): the transaction layer calls
this at publication time, so aborted or still-running
deletes never arm the trigger. -/
def noteCommittedDeletes (inner : DbInner) (count : UInt64) :
    IO Unit :=
  inner.committedDeletesRef.modify fun n => n + count

/-- The delete-count trigger's counter (C++
`committed_delete_count`). -/
def committedDeleteCount (inner : DbInner) : IO UInt64 :=
  inner.committedDeletesRef.get

/-- The counter's value at the end of the last vacuum round
(C++ `vacuum_delete_baseline`). -/
def vacuumDeleteBaseline (inner : DbInner) : IO UInt64 :=
  inner.vacuumDeleteBaselineRef.get

/-- Records the delete-count baseline a vacuum round leaves
(C++ `set_vacuum_delete_baseline`). -/
def setVacuumDeleteBaseline (inner : DbInner) (value : UInt64) :
    IO Unit :=
  inner.vacuumDeleteBaselineRef.set value

/-- The number of operation tickets issued so far: the
epoch counter vacuum reads at a splice (C++
`op_tickets_issued`). -/
def opTicketsIssued (inner : DbInner) : IO UInt64 :=
  inner.opTicketsIssuedRef.get

-- ------------------------------------------------------------------
-- Live-transaction registry (06 section 1)
-- ------------------------------------------------------------------

/-- Registers a live transaction's state. Registration
re-checks the closing / closed state under the registry
mutex: once shutdown (or the internal close) has set it, no
registration can slip in behind the abort pass — a begin
that loses that race fails with `Error.dbClosed` instead
(C++ `try_register_tx`). -/
def tryRegisterTx (inner : DbInner) (id : TxId)
    (stateRef : IO.Ref TxState) : IO Bool := do
  inner.withRegistryLock do
    if (← inner.closingRef.get) || (← inner.closedRef.get) then
      return false
    inner.state.modify fun s =>
      { s with registry := s.registry.push (id, stateRef) }
    return true

/-- Drops a finished transaction's registration (C++
`unregister_tx`, called by `Tx.destroy`). -/
def unregisterTx (inner : DbInner) (id : TxId)
    (_stateRef : IO.Ref TxState) : IO Unit := do
  inner.withRegistryLock do
    inner.state.modify fun s =>
      { s with registry :=
          s.registry.filter (fun (txId, _) => txId != id) }

/-- How many registered transactions are still active:
shutdown verifies through this that its abort pass left
none (C++ `active_tx_count`). -/
def activeTxCount (inner : DbInner) : IO Nat := do
  inner.withRegistryLock do
    let registry := (← inner.state.get).registry
    let mut count : Nat := 0
    for (_, stateRef) in registry do
      if (← stateRef.get).phase == .active then
        count := count + 1
    return count

/-- The lock manager's victim-selection work input (02
section 5.1, criterion 1): the named transaction's own count
of the Update WAL records it has appended, read from the
live-transaction registry; 0 for an unregistered ID. -/
private def updateCountOf (inner : DbInner) (id : TxId) :
    IO UInt64 := do
  inner.withRegistryLock do
    let registry := (← inner.state.get).registry
    for (txId, stateRef) in registry do
      if txId == id then
        return (← stateRef.get).updateRecordCount
    return 0

-- ------------------------------------------------------------------
-- Construction (the C++ DbInner constructor)
-- ------------------------------------------------------------------

/-- Assembles the instance over an already-open disk manager
and log start (C++ `DbInner::DbInner`): the log manager over
`path` with the recorded segment geometry, the buffer pool
over the disk manager with the WAL-rule hook, the text
logger and memory budget and scheduler from the loaded
configuration, the FSM blank-sized to the meta page's page
count, and the lock manager's wiring (the per-request wait
budget, the victim-selection work input over this instance's
registry, the text-log event sink — all set before any
transaction can begin, as the lock manager's setters
require).

`logStart` is the log manager's starting offset (0 for a new
database, recovery's valid log end when reopening) and
`txIdSeed` the first transaction ID to hand out. `meta` is
the current meta page content and `metaCopy` the physical
copy holding it (the next publish writes the other one, 03
section 6.1). -/
def new (disk : DiskManager) (frameCount : Nat)
    (metaPage : MetaPage)
    (metaCopy : MetaCopy) (path : String) (segmentSize : UInt64)
    (logStart : Lsn) (txIdSeed : UInt64) (loaded : LoadedConfig) :
    IO DbInner := do
  let config := loaded.config
  let log ← LogManager.new path segmentSize logStart
  let pool ← BufferPool.new disk frameCount
    -- The WAL rule (04 section 5): before a dirty page is
    -- written back, the WAL must be durable through the end
    -- of the record the page's stamp names. Page stamps are
    -- record START LSNs (03 section 3.2), so flushing to the
    -- page's stamp alone would stop one record short; the
    -- hook therefore flushes through the current append
    -- point, which covers the stamping record (and anything
    -- appended since — group-commit style, always safe). The
    -- hook only runs on write-back, after construction has
    -- completed and the log exists.
    (fun _ => do log.flushUpTo (← log.nextLsn))
  let textLog ← TextLog.open (TextLogSettings.fromConfig config)
  let budget ← MemoryBudget.new
    config.memory_transaction_limit_bytes
  let scheduler ← Scheduler.new textLog
    (config.scheduler_backoff_max_seconds * 1000).toNat
  let fsm ← FreeSpaceMap.new
  -- The FSM starts as one blank entry per page of the file;
  -- open_existing installs the loaded snapshot and then the
  -- reachability correction over it, and create registers
  -- its root before the initial checkpoint snapshots the map.
  fsm.reset metaPage.pageCount
  let locks ← LockManager.new
  let inner : DbInner :=
    { disk := disk
      log := log
      pool := pool
      locks := locks
      fsm := fsm
      path := path
      config := config
      configSource := loaded.source
      textLog := textLog
      budget := budget
      scheduler := scheduler
      attMutex := ← Std.BaseMutex.new
      allocatorMutex := ← Std.BaseMutex.new
      checkpointMutex := ← Std.BaseMutex.new
      registryMutex := ← Std.BaseMutex.new
      statusMutex := ← Std.BaseMutex.new
      opTicketMutex := ← Std.BaseMutex.new
      quarantineMutex := ← Std.BaseMutex.new
      deferredChainMutex := ← Std.BaseMutex.new
      closeMutex := ← Std.BaseMutex.new
      rootMutex := ← Std.BaseMutex.new
      closedRef := ← IO.mkRef false
      closingRef := ← IO.mkRef false
      nextTxIdRef := ← IO.mkRef txIdSeed
      lastCkptEndLsnRef := ← IO.mkRef 0
      checkpointWalBaseRef := ← IO.mkRef logStart
      opTicketsIssuedRef := ← IO.mkRef 0
      committedDeletesRef := ← IO.mkRef 0
      vacuumDeleteBaselineRef := ← IO.mkRef 0
      state := ← IO.mkRef
        { metaPage := metaPage
          metaCopy := metaCopy
          rootId := metaPage.rootPageId } }
  locks.setLockWaitTimeoutMs config.tx_lock_wait_timeout_ms
  locks.setUpdateCountFn (fun id => inner.updateCountOf id)
  locks.setEventFn (fun message => textLog.warn "deadlock" message)
  return inner

-- ------------------------------------------------------------------
-- Operation epochs and tree-page quarantine (05 sections
-- 5.3/5.4)
-- ------------------------------------------------------------------

/-- Takes the ticket a tree operation holds for its whole
duration (C++ `begin_op_ticket`): one counter increment and
a push onto the in-flight set. Tickets are numbered by a
monotone counter starting at 1. -/
def beginOpTicket (inner : DbInner) : IO UInt64 := do
  inner.withOpTicketLock do
    let number ←
      inner.opTicketsIssuedRef.modifyGet fun n => (n + 1, n + 1)
    inner.state.modify fun s =>
      { s with activeOpTickets := s.activeOpTickets.push number }
    return number

/-- Returns one operation ticket (C++ `end_op_ticket`, the
`OpTicket` destructor's work). -/
def endOpTicket (inner : DbInner) (number : UInt64) : IO Unit := do
  inner.withOpTicketLock do
    inner.state.modify fun s =>
      { s with activeOpTickets := s.activeOpTickets.erase number }

/-- The smallest ticket number still in flight, or the
current `opTicketsIssued` when none is (05 section 5.3's
formula) — the value a quarantine release point is compared
against (C++ `oldest_active_op_ticket`). -/
def oldestActiveOpTicket (inner : DbInner) : IO UInt64 := do
  inner.withOpTicketLock do
    let active := (← inner.state.get).activeOpTickets
    if active.isEmpty then
      inner.opTicketsIssuedRef.get
    else
      return active.foldl min active[0]!

/-- Records `id` as quarantined with the given release
point, and publishes the FSM's Quarantined state for it
(figures zeroed: the page holds nothing any more) (C++
`note_page_quarantined`). -/
def notePageQuarantined (inner : DbInner) (id : PageId)
    (releaseAfter : UInt64) : IO Unit := do
  inner.withQuarantineLock do
    inner.state.modify fun s =>
      { s with quarantine := s.quarantine.insert id releaseAfter }
  -- The FSM half: the page leaves the tree's accounting with
  -- zeroed figures in the Quarantined state — in no free
  -- set, claimable by nobody, until
  -- `releaseQuarantinedPages` moves it to Free.
  let current := (← inner.fsm.entry id).getD {}
  inner.fsm.setEntry id
    { current with freeBytes := 0, garbageBytes := 0, state := .quarantined }

/-- Moves every quarantined page whose release point has
passed to Free; returns how many moved (C++
`release_quarantined_pages`). Called at the start of a
vacuum round and by the page allocator before it consults
the free set, so a passed page is never stranded behind a
quiet database. -/
def releaseQuarantinedPages (inner : DbInner) : IO UInt64 := do
  let oldest ← inner.oldestActiveOpTicket
  let ready ← inner.withQuarantineLock do
    -- The kept map is computed inside the atomic modifyGet:
    -- building it from a state read taken before the modify
    -- would erase entries other threads quarantined in
    -- between.
    inner.state.modifyGet fun s =>
      let step := fun
          (acc : Array PageId × Std.TreeMap PageId UInt64)
          (kv : PageId × UInt64) =>
        let (ready, kept) := acc
        -- The release rule: strictly past the recorded
        -- point — every operation that held a ticket at the
        -- splice (numbered <= the point) has returned its
        -- ticket exactly when the oldest active ticket is
        -- greater than the point.
        if kv.2 < oldest then
          (ready.push kv.1, kept.erase kv.1)
        else
          (ready, kept)
      let (ready, kept) := s.quarantine.toList.foldl step
        (#[], s.quarantine)
      (ready, { s with quarantine := kept })
  -- The FSM updates happen outside the quarantine mutex
  -- (the map entry is already gone, so no second releaser
  -- can pick the same page up).
  for id in ready do
    let current := (← inner.fsm.entry id).getD {}
    inner.fsm.setEntry id
      { current with freeBytes := 0, garbageBytes := 0, state := .free }
  return ready.size.toUInt64

/-- Open-path seeding (C++ `seed_quarantine_from_fsm`): a
checkpoint snapshot can carry Quarantined entries across a
restart, but the release points are in-memory only. After a
restart no operation from before the crash can still hold a
PageID, so every such page is seeded with release point 0 —
releasable at the first release pass. -/
def seedQuarantineFromFsm (inner : DbInner) : IO Unit := do
  let entries ← inner.fsm.entries
  inner.withQuarantineLock do
    inner.state.modify fun s =>
      let quarantine := (List.range entries.size).foldl
        (fun q i =>
          if entries[i]!.state == .quarantined then
            q.insert i.toUInt64 0
          else q) s.quarantine
      { s with quarantine := quarantine }

-- ------------------------------------------------------------------
-- Deferred chain frees (06 section 5.3)
-- ------------------------------------------------------------------

/-- Records a chain for deferred freeing (C++
`defer_chain_free`): runtime abort cleanup frees no chain
on the spot. A conversion chain was referenced, between
the conversion and the abort's undo, by a committed
version's cell, and a reader may have copied its head
PageID out of that cell and still be streaming the chain
under no latch — its only pin is its liveness as an active
transaction. The chain is therefore recorded with the
transaction-ID bound of the moment (every transaction then
in existence has a smaller ID), and
`releaseDeferredChainFrees` frees it only once the status
table holds no active transaction below its bound — every
transaction that was active at the abort has ended, so no
such reader remains. (The whole cleanup list rides the
same deferral, not just the conversion chains that
strictly need it: the distinction would cost more
bookkeeping than the delay costs pages.) In-memory only: a
crash forgets the list, the chains stay marked in use, and
the open-time FSM rebuild reclaims them by reachability —
a leak, never a corruption. -/
def deferChainFree (inner : DbInner) (head : PageId) :
    IO Unit := do
  if head == kNoPage then return
  -- The bound is the ID counter's current value: every
  -- transaction in existence was handed a smaller ID, and
  -- every transaction created later gets one at or past
  -- it — and can never resolve the chain form, because the
  -- abort that records this deferral has already undone
  -- the representation that named the chain.
  let bound ← inner.nextTxIdRef.get
  inner.withDeferredChainLock do
    inner.state.modify fun s =>
      { s with deferredChainFrees :=
          s.deferredChainFrees.push (head, bound) }

/-- The length of the drained prefix of a deferred-free
list at the given oldest-active ID (`none` = no active
transaction, everything drains): an entry drains iff its
bound is at or below the smallest active ID. Bounds are
non-decreasing along the list (each is the ID counter's
value at its deferral, and the counter never decreases)
and the test is monotone in the bound, so the drained
entries always form a prefix — and a pump that can drain
nothing costs one comparison. (The C++ walks the whole
vector per pump; on this port's allocation path that is
the difference between a constant and a quadratic in the
list's length, for identical results.) -/
private def drainedPrefixLength (list : Array (PageId × TxId))
    (oldestActive : Option TxId) : Nat := Id.run do
  let mut n := 0
  while n < list.size &&
      (match oldestActive with
       | none => true
       | some o => list[n]!.2 <= o) do
    n := n + 1
  return n

/-- Removes and returns every deferred chain whose bound
has drained — the bookkeeping half of C++
`release_deferred_chain_frees`, split from the freeing
half (`releaseDeferredChainFrees`, beside the page-kind
bookkeeping below) because the chain walk needs the
allocator and page-kind definitions this section predates.
The drain test, per entry: no active status below its
bound. Activeness only shrinks as IDs grow, so the whole
list is decided by the smallest active ID (or none). The
partition is computed inside the atomic modifyGet, as in
`releaseQuarantinedPages`, so no second releaser can pick
the same chain up. -/
def takeDrainedDeferredChainFrees (inner : DbInner) :
    IO (Array PageId) := do
  -- The table is ordered by ID, so the first active entry
  -- met is the smallest active ID — the scan stops there,
  -- as the C++'s does.
  let oldestActive ← inner.withStatusLock do
    let table := (← inner.state.get).statusTable
    let mut oldest : Option TxId := none
    for (id, entry) in table.toList do
      if entry.kind == .active then
        oldest := some id
        break
    return oldest
  inner.withDeferredChainLock do
    inner.state.modifyGet fun s =>
      let n := drainedPrefixLength s.deferredChainFrees
        oldestActive
      let ready :=
        (s.deferredChainFrees.extract 0 n).map (·.1)
      let kept := s.deferredChainFrees.extract n
        s.deferredChainFrees.size
      (ready, { s with deferredChainFrees := kept })

-- ------------------------------------------------------------------
-- MVCC status table and snapshots (01 section 4)
-- ------------------------------------------------------------------

/-- Begin's snapshot assignment (C++ `begin_snapshot`):
registers `tx` as active and returns the current commit
sequence as its snapshot S(T). Called before
`tryRegisterTx`; a begin that then fails retires the entry
with `retireTxStatus`. -/
def beginSnapshot (inner : DbInner) (tx : TxId) : IO UInt64 := do
  inner.withStatusLock do
    -- One atomic modifyGet, not a get/set pair: the state
    -- record is shared by every lock group, so a set built
    -- from a stale get would silently revert another
    -- group's concurrent update (a status entry lost this
    -- way reads back as unknown — committed at 0 — and an
    -- active or aborted transaction's versions become
    -- visible: a dirty read).
    inner.state.modifyGet fun s =>
      (s.commitSeq,
        { s with statusTable :=
            s.statusTable.insert tx { kind := .active } })

/-- Commit's publication step (01 section 4.3, rule 1) (C++
`publish_committed`): runs after the Commit record's WAL
flush — allocates the next commit sequence and records
committed@csn. From this moment, snapshots at or past the
returned sequence resolve the transaction's versions as
visible. -/
def publishCommitted (inner : DbInner) (tx : TxId) :
    IO UInt64 := do
  inner.withStatusLock do
    inner.state.modifyGet fun s =>
      let csn := s.commitSeq + 1
      let entry : StatusEntry :=
        { kind := .committed, commitSequence := csn }
      (csn, { s with commitSeq := csn, statusTable := s.statusTable.insert tx entry })

/-- Abort's publication step (01 section 4.3, rule 2) (C++
`publish_aborted`): records the aborted outcome. The abort
procedure calls this only after its undo has fully run; the
one exception — commit phase 1's I/O failure (07 section
7.3) — publishes without undo, deliberately, and the
aborted arm of `dropStatusOutcomesBelow` carries the
conditions that keep that sound. -/
def publishAborted (inner : DbInner) (tx : TxId) : IO Unit := do
  inner.withStatusLock do
    inner.state.modify fun s =>
      { s with statusTable :=
          s.statusTable.insert tx { kind := .aborted } }

/-- Drops a transaction's status entry without an outcome
(C++ `retire_tx_status`): only for endings that provably
published no versions and no deleter marks — a read-only
transaction's commit or rollback, a failed begin — where
"unknown" (committed at 0) can never be consulted about
this ID. -/
def retireTxStatus (inner : DbInner) (tx : TxId) : IO Unit := do
  inner.withStatusLock do
    inner.state.modify fun s =>
      { s with statusTable := s.statusTable.erase tx }

/-- The status table's answer for one ID (01 section 5.1's
status(x)) (C++ `status_of`): an ID with no entry reads as
unknown — committed at sequence 0. -/
def statusOf (inner : DbInner) (tx : TxId) : IO TxStatus := do
  inner.withStatusLock do
    let table := (← inner.state.get).statusTable
    match table.get? tx with
    | some entry =>
      return { kind := entry.kind,
               commitSequence := entry.commitSequence }
    | none => return {}

/-- The current commit sequence (the value a begin right now
would snapshot) (C++ `commit_sequence`). -/
def commitSequence (inner : DbInner) : IO UInt64 := do
  inner.withStatusLock do
    return (← inner.state.get).commitSeq

/-- The vacuum horizon of 01 section 7 (C++
`oldest_active_snapshot`): the oldest snapshot among live
(still-active) transactions, or the current commit sequence
when none is live. Versions a live snapshot can still
resolve to are never reclaimed. -/
def oldestActiveSnapshot (inner : DbInner) : IO UInt64 := do
  let oldest ← inner.withRegistryLock do
    let registry := (← inner.state.get).registry
    let mut oldest : Option UInt64 := none
    for (_, stateRef) in registry do
      let st ← stateRef.get
      if st.phase == .active then
        oldest := match oldest with
          | none => some st.snapshot
          | some o => some (min o st.snapshot)
    return oldest
  match oldest with
  | some o => return o
  | none => inner.commitSequence

/-- The IDs whose outcome is currently published as aborted
(C++ `aborted_tx_ids`): a vacuum round snapshots this set at
its start as the eligibility set for the aborted arm of the
outcome drop. -/
def abortedTxIds (inner : DbInner) : IO (Array TxId) := do
  inner.withStatusLock do
    let table := (← inner.state.get).statusTable
    let mut ids : Array TxId := #[]
    for (id, entry) in table.toList do
      if entry.kind == .aborted then
        ids := ids.push id
    return ids

/-- Records that the aborted outcome of `tx` must not be
dropped until the operation epoch passes `releaseAfter`,
the release point of a spill batch vacuum unlinked while
the batch still named the transaction (C++
`defer_aborted_outcome_drop`). Repeated calls keep the
largest point, so an ID named by several released batches
waits for all of them. -/
def deferAbortedOutcomeDrop (inner : DbInner) (tx : TxId)
    (releaseAfter : UInt64) : IO Unit := do
  inner.withStatusLock do
    inner.state.modify fun s =>
      let point := match s.deferredAbortedDrops.get? tx with
        | some old => max old releaseAfter
        | none => releaseAfter
      { s with deferredAbortedDrops :=
          s.deferredAbortedDrops.insert tx point }

/-- Drops finished status outcomes a vacuum round at
`horizon` no longer needs (01 section 4.3, rule 3) (C++
`drop_status_outcomes_below`):

- A COMMITTED outcome with csn <= horizon drops
  unconditionally: after the drop the ID reads as unknown —
  committed at sequence 0 — which is exact for every
  snapshot that can still exist, because every live snapshot
  is at or past the horizon.
- An ABORTED outcome drops only when the round ran a
  COMPLETE collection pass and the ID is in
  `abortedAtRoundStart`, the set snapshotted when that pass
  began (a complete pass physically retires the aborted
  versions and clears the aborted deleter marks of the one
  abort path that publishes without undo); and, even then,
  not while a deferral recorded by
  `deferAbortedOutcomeDrop` is still short of the operation
  epoch's drain point — re-checked here on every call, and
  forgotten once it has drained.

Active entries are never dropped. -/
def dropStatusOutcomesBelow (inner : DbInner) (horizon : UInt64)
    (abortedAtRoundStart : Array TxId) (completePass : Bool) :
    IO Unit := do
  -- The epoch's drain state, read before the status lock is
  -- taken (the ticket path never takes the status lock, so
  -- the order is safe either way; reading it first keeps the
  -- status critical section free of other locks).
  let oldestTicket ← inner.oldestActiveOpTicket
  inner.withStatusLock do
    inner.state.modify fun s =>
      let step := fun
          (acc : Std.TreeMap TxId StatusEntry ×
            Std.TreeMap TxId UInt64)
          (kv : TxId × StatusEntry) =>
        let (table, deferred) := acc
        let (id, entry) := kv
        let droppable0 :=
          (entry.kind == .committed &&
            entry.commitSequence <= horizon) ||
          (entry.kind == .aborted && completePass &&
            abortedAtRoundStart.contains id)
        let (droppable, deferred) :=
          if droppable0 && entry.kind == .aborted then
            match deferred.get? id with
            | some point =>
              if oldestTicket > point then
                (true, deferred.erase id)
              else
                (false, deferred)
            | none => (true, deferred)
          else
            (droppable0, deferred)
        (if droppable then table.erase id else table, deferred)
      let (table, deferred) := s.statusTable.toList.foldl step
        (s.statusTable, s.deferredAbortedDrops)
      { s with statusTable := table, deferredAbortedDrops := deferred }

-- ------------------------------------------------------------------
-- The log append funnel and the ATT (03 section 4.1)
-- ------------------------------------------------------------------

/-- The ATT transition of one appended record (03 section
4.1, 04 section 3.1): Update/PageImage/PageRewrite create
the entry if absent and advance lastLsn; CLR marks
Aborting; Commit marks Committing; Abort marks Aborting;
End removes the entry. Precondition: attMutex held. -/
private def noteAttLocked (inner : DbInner) (record : LogRecord)
    (lsn : Lsn) : IO Unit := do
  if record.txId == 0 then return  -- system record: no ATT entry
  match record.type with
  | .«end» =>
    inner.state.modify fun s =>
      { s with att := s.att.erase record.txId }
  | .commit | .abort | .clr | .update | .pageImage | .pageRewrite =>
    inner.state.modify fun s =>
      -- The entry is created on the transaction's first
      -- record; its firstLsn is that record, by the same
      -- rule analysis applies (04 section 4.2). An existing
      -- entry only advances its lastLsn; the record type
      -- then moves the status (Commit → Committing, Abort
      -- and CLR → Aborting).
      let created : AttEntry :=
        { txId := record.txId, status := .running,
          firstLsn := lsn, lastLsn := lsn }
      let base := ((s.att.get? record.txId).getD created)
      let advanced := { base with lastLsn := lsn }
      let entry : AttEntry :=
        if record.type == .commit then
          { advanced with status := .committing }
        else if record.type == .abort || record.type == .clr then
          { advanced with status := .aborting }
        else advanced
      { s with att := s.att.insert record.txId entry }
  | .beginCheckpoint | .endCheckpoint | .fsmSnapshot =>
    return  -- checkpoint records carry tx 0 regardless

/-- `appendLogRecord` with attMutex already held: encodes,
appends, and applies the ATT transition the record implies.
Also the scheduler's workload notification (00 section
6.2): every append funnels through here, so this is the
single integer compare the design assigns to the append
path — the scheduler is woken only when the appended volume
since the last completed checkpoint crosses the configured
threshold, and only once per crossing (the watermark
suppresses re-notification until a checkpoint completes and
a fresh threshold's worth has accumulated). -/
private def appendLogRecordLocked (inner : DbInner)
    (record : LogRecord) : IO (Result Lsn) := do
  let encoded := encodeLogRecord record
  match ← inner.log.append encoded with
  | .error e => return .error e
  | .ok lsn =>
    inner.noteAttLocked record lsn
    let threshold := inner.config.checkpoint_wal_threshold_bytes
    if threshold > 0 then
      let endLsn := lsn + encoded.size.toUInt64
      let base ← inner.checkpointWalBaseRef.get
      let notified := (← inner.state.get).walNotifiedLsn
      if endLsn > notified && endLsn - base >= threshold &&
          (← inner.walAppendedSinceCheckpoint) >= threshold then
        inner.state.modify fun s =>
          { s with walNotifiedLsn := endLsn }
        inner.scheduler.notify
    return .ok lsn

/-- Encodes `record` with the ARIES codec and appends it to
the log; returns its LSN (C++ `append_log_record`). The
caller fills every field, including txId and prevLsn (chain
bookkeeping belongs to the transaction layer and to
recovery, not to this raw append). The append also
maintains the in-memory ATT under the same mutex, so the
table is always consistent with the log prefix — the
atomicity that makes the fuzzy checkpoint's ATT snapshot
sound. -/
def appendLogRecord (inner : DbInner) (record : LogRecord) :
    IO (Result Lsn) := do
  inner.withAttLock (inner.appendLogRecordLocked record)

/-- A snapshot of the in-memory active transaction table
(C++ `att_snapshot`): one entry per transaction that has
appended at least one record and not yet its End record,
with the status its latest record implies and its first
and last record LSNs — exactly the ATT an EndCheckpoint
record carries (03 section 4.1). Sorted by transaction ID,
so checkpoint records are deterministic. -/
def attSnapshot (inner : DbInner) : IO (Array AttEntry) := do
  inner.withAttLock do
    let att := (← inner.state.get).att
    return att.toList.map (·.2) |>.toArray

/-- Appends an EndCheckpoint record for the checkpoint
writer (C++ `append_end_checkpoint`): like
`appendLogRecord`, but when the record's DPT snapshot is
empty its `redoStartLsn` is first set to the LSN the record
itself lands at (03 section 4.2 — the redo point of an
empty-DPT checkpoint is its own EndCheckpoint). Doing this
inside the append's critical section is what makes the
value exact. -/
def appendEndCheckpoint (inner : DbInner) (record : LogRecord) :
    IO (Result Lsn) := do
  inner.withAttLock do
    let mut record := record
    if record.dpt.isEmpty then
      record := { record with redoStartLsn := ← inner.log.nextLsn }
    inner.appendLogRecordLocked record

-- ------------------------------------------------------------------
-- Meta page publishing (03 sections 6.1/6.3)
-- ------------------------------------------------------------------

/-- Publishes the meta state as the next generation (C++
`write_meta_locked`): flushes the WAL through the current
append point first (the meta page names state the WAL
defines, so every byte appended so far must be durable
before the publish is), refreshes `nextTxId` from the live
counter, writes to the copy that does NOT hold the current
newest content with generation + 1, and fsyncs the DB file
before returning. On failure the in-memory generation and
current-copy marker are rolled back, so a later publish
retries the same target. Precondition: allocatorMutex held
(or the object is still being constructed). -/
private def writeMetaLocked (inner : DbInner) :
    IO (Result Unit) := do
  match ← inner.log.flushUpTo (← inner.log.nextLsn) with
  | .error e => return .error e
  | .ok () => pure ()
  let nextTx ← inner.nextTxIdRef.get
  let (updated, savedGeneration, target) ←
    inner.state.modifyGet fun s =>
      let updated : MetaPage :=
        { s.metaPage with nextTxId := nextTx, generation := s.metaPage.generation + 1 }
      ((updated, s.metaPage.generation, otherMetaCopy s.metaCopy),
        { s with metaPage := updated })
  let rollback : IO Unit :=
    inner.state.modify fun st =>
      { st with metaPage := { st.metaPage with generation := savedGeneration } }
  match ← inner.disk.writePage (metaCopyPageId target)
      (encodeMetaPage updated) with
  | .error e =>
    rollback
    return .error e
  | .ok () => pure ()
  match ← inner.disk.syncDb with
  | .error e =>
    -- The bytes may or may not be durable; either way the
    -- on-disk copy is a complete, checksummed generation, so
    -- leaving the in-memory state at the previous generation
    -- is safe — a reopen would accept the new copy as a
    -- valid (merely unacknowledged) publish, and the next
    -- publish here retries the same target with the same
    -- generation.
    rollback
    return .error e
  | .ok () => pure ()
  inner.state.modify fun st => { st with metaCopy := target }
  return .ok ()

/-- Publishes the meta page for a completed checkpoint (03
sections 4.1 step 5 and 6.3) (C++
`publish_checkpoint_meta`): last completed checkpoint, redo
start, the log start the truncation step is about to
produce, and the fsmSnapshotLsn naming the FsmSnapshot
chunk set this checkpoint emitted just before its
EndCheckpoint (0 when it emitted none), in one generation,
fsynced before returning — the fsync is what licenses the
unlinks that follow it. -/
def publishCheckpointMeta (inner : DbInner) (endLsn : Lsn)
    (redoStart : Lsn) (logStartCandidate : Lsn)
    (fsmSnapshotLsn : Lsn) : IO (Result Unit) := do
  inner.withAllocatorLock do
    inner.state.modify fun s =>
      { s with metaPage :=
          { s.metaPage with lastCheckpointLsn := endLsn, redoStartLsn := redoStart, logStartLsn := logStartCandidate, fsmSnapshotLsn := fsmSnapshotLsn, cleanShutdown := false, logEndAtShutdown := 0 } }
    inner.writeMetaLocked

/-- Publishes the current meta content once more (to the
other copy, next generation) (C++ `republish_meta`). Used
by the open path after a ladder reconstruction, which must
rewrite BOTH meta copies (03 section 6.5). -/
def republishMeta (inner : DbInner) : IO (Result Unit) := do
  inner.withAllocatorLock inner.writeMetaLocked

/-- The current meta page content, exposed for the layers
that consume its restart fields (recovery reads the
checkpoint pointers, 03 section 6.4) (C++ `meta_snapshot`).
A snapshot copy; `nextTxId` is refreshed from the live
counter, as in a publish. -/
def metaSnapshot (inner : DbInner) : IO MetaPage := do
  inner.withAllocatorLock do
    let s ← inner.state.get
    let nextTx ← inner.nextTxIdRef.get
    return { s.metaPage with nextTxId := nextTx }

/-- The file's page count (the meta page's `page_count`). -/
def pageCount (inner : DbInner) : IO UInt64 := do
  inner.withAllocatorLock do
    return (← inner.state.get).metaPage.pageCount

/-- The in-memory root PageID, copied out under the root
latch (C++ `root_page_id`). The in-memory copy is
authoritative while the DB is open; the latch never guards
page bytes. -/
def rootPageId (inner : DbInner) : IO PageId := do
  inner.withRootLock do
    return (← inner.state.get).rootId

/-- Root installation (03 section 5) (C++
`swap_root_page_id`): under the root latch's exclusive
lock, if the current root is still `expected`, swap it to
`newRoot` and rewrite the meta page; `ok false` if the root
had already changed (the caller then posts its separator by
re-descent instead, and the prepared root page becomes
unreachable). Lock order is root latch → allocator mutex;
no path takes them in the reverse order. -/
def swapRootPageId (inner : DbInner) (expected : PageId)
    (newRoot : PageId) : IO (Result Bool) := do
  inner.withRootLock do
    if (← inner.state.get).rootId != expected then
      return .ok false
    let published : Result Unit ← inner.withAllocatorLock do
      inner.state.modify fun s =>
        { s with metaPage := { s.metaPage with rootPageId := newRoot } }
      match ← inner.writeMetaLocked with
      | .error e =>
        inner.state.modify fun s =>
          { s with metaPage := { s.metaPage with rootPageId := expected } }
        return .error e
      | .ok () => return .ok ()
    match published with
    | .error e => return .error e
    | .ok () =>
      inner.state.modify fun s => { s with rootId := newRoot }
      return .ok true

-- ------------------------------------------------------------------
-- Page allocator (02 section 6, 05 section 5.5)
-- ------------------------------------------------------------------

/-- Hands out one PageID (C++ `allocate_page`): the lowest
Free page the FSM knows about first — a reused PageID needs
no meta page rewrite, the file does not grow — and only
extends the file (meta pageCount, rewritten as before) when
no reusable page exists. The caller formats the page itself
via `BufferPool.newPage`. -/
def allocatePage (inner : DbInner) : IO (Result PageId) := do
  if (← inner.closedRef.get) then
    return .error { error := .dbClosed }
  -- A quarantined tree page whose operation epoch has
  -- passed rejoins the free set before the allocator
  -- consults it (05 section 5.3) — done here, ahead of the
  -- allocator mutex, so the release pass never nests its
  -- mutexes inside the allocator's.
  let _ ← inner.releaseQuarantinedPages
  inner.withAllocatorLock do
    -- Re-check under the mutex: close may have run between
    -- the fast-path check above and taking the allocator
    -- lock, and allocating into a closing database must not
    -- slip through.
    if (← inner.closedRef.get) then
      return .error { error := .dbClosed }
    -- Reuse before extension (05 section 5.5): the FSM
    -- claims the lowest Free page out of its free set in the
    -- same critical section that hands it out, so the page
    -- can never be allocated twice. A reused page costs no
    -- meta write; the claim state inTree is the tree
    -- allocator's (the publication that follows recomputes
    -- the full entry from the image).
    match ← inner.fsm.takeFree .inTree with
    | some reused => return .ok reused
    | none =>
      -- The pageCount claim is one atomic modifyGet: a
      -- get/set pair here would hand the same PageID out
      -- twice whenever another lock group's update landed
      -- between the get and the set (and would revert that
      -- group's update in return).
      let id ← inner.state.modifyGet fun s =>
        (s.metaPage.pageCount,
          { s with metaPage :=
              { s.metaPage with
                pageCount := s.metaPage.pageCount + 1 } })
      match ← inner.writeMetaLocked with
      | .error e =>
        inner.state.modify fun st =>
          { st with metaPage :=
              { st.metaPage with pageCount := st.metaPage.pageCount - 1 } }
        return .error e
      | .ok () =>
        -- Order per 05 section 5.5: meta page, then the FSM
        -- entry — a crash between them leaves the FSM one
        -- page short, which the open-time rebuild repairs
        -- (the page is unreached, hence Free).
        inner.fsm.setEntry id {}
        return .ok id

/-- The batch form (C++ `allocate_pages`): `count` PageIDs
under one meta page rewrite (for the extension part).
Overflow chain creation (06 section 3.3) allocates a whole
chain this way — the chain's pages must all be named before
any is filled, because each page carries its successor's
PageID. The IDs are NOT necessarily consecutive: reused
Free pages (lowest first) precede the freshly extended
range. -/
def allocatePages (inner : DbInner) (count : Nat) :
    IO (Result (Array PageId)) := do
  if (← inner.closedRef.get) then
    return .error { error := .dbClosed }
  -- Quarantine release before the free set is measured (05
  -- section 5.3), as in `allocatePage`.
  let _ ← inner.releaseQuarantinedPages
  inner.withAllocatorLock do
    if (← inner.closedRef.get) then
      return .error { error := .dbClosed }
    -- Extend FIRST, claim second: the extension is the only
    -- step that can fail (the meta write), and it must
    -- happen before any Free page is claimed, so a failure
    -- leaves the FSM untouched and the rollback is the page
    -- count alone. The extension covers only the shortfall
    -- past the free set.
    let freeAvailable ← inner.fsm.freePageCount
    let extend := if count > freeAvailable then
      count - freeAvailable else 0
    let firstNew := (← inner.state.get).metaPage.pageCount
    if extend > 0 then
      inner.state.modify fun s =>
        { s with metaPage :=
            { s.metaPage with
              pageCount := s.metaPage.pageCount + extend.toUInt64 } }
      match ← inner.writeMetaLocked with
      | .error e =>
        inner.state.modify fun st =>
          { st with metaPage := { st.metaPage with pageCount := firstNew } }
        return .error e
      | .ok () =>
        for i in [0 : extend] do
          inner.fsm.setEntry (firstNew + i.toUInt64)
            { kind := .overflow, state := .inUse }
    let mut ids : Array PageId := #[]
    for _ in [0 : count - extend] do
      -- The free set provably holds this many pages (the
      -- count was read under this same allocator mutex, and
      -- claims serialise on it), so the claim cannot come up
      -- empty.
      match ← inner.fsm.takeFree .inUse with
      | some id => ids := ids.push id
      | none => return .error { error := .corrupt }
    for i in [0 : extend] do
      ids := ids.push (firstNew + i.toUInt64)
    return .ok ids

-- ------------------------------------------------------------------
-- Page-kind bookkeeping (05 section 2, 06 section 5.4)
-- ------------------------------------------------------------------

/-- Registers a page's kind and state in the FSM entry that
backs the bookkeeping (C++ `note_page_kind`). -/
def notePageKind (inner : DbInner) (id : PageId) (kind : PageKind)
    (state : PageState) : IO Unit :=
  inner.fsm.noteKindState id (toFsmKind kind) (toFsmState state)

/-- The transaction-status resolver the FSM's entry
computation runs against (db_inner.cpp's
`fsm_resolver_for`): DbInner's status table, restated in
the FSM's own terms (01 section 4.3 — an ID with no entry
resolves unknown, committed at sequence 0). The port
snapshots the table under its mutex once per computation,
where the C++ locks per `status_of` call; see PORTING.md. -/
private def fsmResolverFor (inner : DbInner) :
    IO FsmStatusResolver := do
  let table ← inner.withStatusLock do
    return (← inner.state.get).statusTable
  return fun tx =>
    match table.get? tx with
    | none => { outcome := .unknown }
    | some entry =>
      match entry.kind with
      | .active => { outcome := .active }
      | .committed =>
        { outcome := .committed,
          commitSequence := entry.commitSequence }
      | .aborted => { outcome := .aborted }
      | .unknown => { outcome := .unknown }

/-- Recomputes a tree page's FSM entry from its
(post-operation) image and publishes it (C++
`note_tree_page`): kind from the header, state, and the
exact free/garbage figures of 05 section 2, with version
collectability resolved against the status table and the
current vacuum horizon. The logging sinks call it for every
tree page they publish, so dirtying a page and updating its
FSM entry are one combined step. -/
def noteTreePage (inner : DbInner) (id : PageId)
    (image : PageImage) : IO Unit := do
  let resolver ← inner.fsmResolverFor
  let horizon ← inner.oldestActiveSnapshot
  let entry := computeTreePageEntry image resolver horizon
  inner.fsm.setEntry id entry

/-- Marks a page Free, preserving its recorded kind (C++
`mark_page_free`): an unrecorded page is taken to be an
overflow page — chain freeing is the only caller, and
freeing is idempotent (06 section 5.3). -/
def markPageFree (inner : DbInner) (id : PageId) : IO Unit :=
  inner.fsm.markFree id

/-- The bookkeeping's record for a page, if the FSM knows
anything about it (C++ `page_kind`). -/
def pageKind (inner : DbInner) (id : PageId) :
    IO (Option PageKindEntry) := do
  match ← inner.fsm.entry id with
  | none => return none
  | some entry =>
    if entry.kind == .none && entry.state == .none then
      return none  -- a page the FSM knows nothing about
    return some
      { kind := toPageKind entry.kind,
        state := toPageState entry.state }

/-- Frees every deferred chain whose bound has drained;
returns how many chains were freed (C++
`release_deferred_chain_frees`). The freeing half of the
pair whose bookkeeping half is
`takeDrainedDeferredChainFrees` above: the chains are
walked through the buffer pool and marked Free in the
FSM, outside both mutexes. A failure is ignored, as at
every chain free — a chain that stays marked in use is a
leak the open-time FSM rebuild reclaims, never a
corruption. Pumped wherever `releaseQuarantinedPages` is
pumped — the page allocator (through the `treeDb` /
`chainDb` allocation wrappers below, the boundary every
allocation crosses) and the start of a vacuum round — and
additionally at the end of every abort and commit and
once at shutdown, after the abort pass has brought the
active count to zero and every entry drains. -/
def releaseDeferredChainFrees (inner : DbInner) :
    IO UInt64 := do
  let ready ← inner.takeDrainedDeferredChainFrees
  if !ready.isEmpty then
    let chains : OverflowChains :=
      { db := { pool := inner.pool
                allocatePages := fun n => inner.allocatePages n
                notePageKind := fun id kind state =>
                  inner.notePageKind id kind state
                markPageFree := fun id => inner.markPageFree id
                pageCount := inner.pageCount } }
    for head in ready do
      let _ ← chains.freeChain head
  return ready.size.toUInt64

-- ------------------------------------------------------------------
-- The open-time FSM correction (05 section 7)
-- ------------------------------------------------------------------

/-- Rebuilds the FSM entry array by a reachability walk from
the root (C++ `rebuild_fsm`): tree pages and the pages of
every chain a retained cell or header references are reached
and get entries computed from their images (overflow pages
keep the garbage figure the loaded snapshot carried, the one
figure that is not image-derived); every other page is Free.
This is the catch-all that recovers leaked chain pages (06
section 5.3).

When no snapshot was loaded (`snapshotLoaded = false`) the
same walk IS the section 7 rebuild, and a torn page met
while classifying fails the open with `Error.corrupt`. With
a snapshot loaded, classification of an unreached page is
best-effort — but a torn TREE page makes the walk
incomplete, and an incomplete walk frees nothing: pages it
could not reach keep their snapshot entries, because "not
reached" no longer proves "not live". Run once by
open_existing after recovery (and on the fast path, where
it is the only pass). -/
def rebuildFsm (inner : DbInner) (snapshotLoaded : Bool) :
    IO (Result Unit) := do
  -- The walk's resolution context is the open's own: the
  -- status table is empty (every recovered version reads as
  -- committed at 0) and no snapshot is live (the horizon is
  -- 0) — the same resolver the runtime path uses, so the
  -- figures agree by construction.
  let resolver ← inner.fsmResolverFor
  let horizon ← inner.oldestActiveSnapshot
  let count ← inner.pageCount
  -- Pass 1: the tree walk, mirroring recovery's chain-head
  -- collection: from the root, follow right links and
  -- internal children, reading every page's image, and
  -- gather every chain head a retained page references —
  -- leaf key, value and version chains, internal separator
  -- key chains, and the high-key chains of both.
  let mut visited : Std.TreeMap PageId Unit := ∅
  let mut treePages : Std.TreeMap PageId Unit := ∅
  let mut treeImages : Std.TreeMap PageId PageImage := ∅
  let mut chainHeads : Std.TreeMap PageId Unit := ∅
  -- Pages the walk could not read (correction mode only),
  -- and whether the walk is complete. An incomplete walk
  -- proves nothing about the pages it could not reach, and
  -- the compose step honours that.
  let mut unreadable : Std.TreeMap PageId Unit := ∅
  let mut walkFailed := false
  let mut pending : Array PageId := #[← inner.rootPageId]
  while !pending.isEmpty do
    let id := pending.back!
    pending := pending.pop
    if (visited.get? id).isSome then continue
    visited := visited.insert id ()
    match ← inner.pool.fetch id .read with
    | .error e =>
      if !snapshotLoaded then
        -- The pure rebuild IS the section 7 scan: a torn
        -- page met by it fails the open.
        return .error e
      -- Correction mode: a torn tree page does not fail the
      -- open — the damage surfaces at access (03 section
      -- 3.2), the root excepted, and open_existing verifies
      -- the root itself after this pass. The page keeps its
      -- snapshot entry, the walk does not descend through
      -- it, and the walk is incomplete from here on.
      unreadable := unreadable.insert id ()
      walkFailed := true
    | .ok guard =>
      let image ← guard.bytes
      guard.release
      if OverflowPage.isOverflowImage image then
        continue  -- defensive, as in recovery's walk
      treePages := treePages.insert id ()
      treeImages := treeImages.insert id image
      if TreePage.highKeyChainHead image != kNoPage then
        chainHeads :=
          chainHeads.insert (TreePage.highKeyChainHead image) ()
      if TreePage.rightLink image != kNoPage then
        pending := pending.push (TreePage.rightLink image)
      if TreePage.type image == .leaf then
        for slot in [0 : TreePage.cellCount image] do
          let cell := TreePage.leafCell image slot
          if cell.keyChainHead != kNoPage then
            chainHeads := chainHeads.insert cell.keyChainHead ()
          if cell.valueChainHead != kNoPage then
            chainHeads := chainHeads.insert cell.valueChainHead ()
          if cell.versionChainHead != kNoPage then
            chainHeads :=
              chainHeads.insert cell.versionChainHead ()
      else
        for slot in [0 : TreePage.cellCount image] do
          let cell := TreePage.internalCell image slot
          if cell.keyChainHead != kNoPage then
            chainHeads := chainHeads.insert cell.keyChainHead ()
          pending := pending.push cell.child
  -- Pass 2: the chains. Each head's chain is followed
  -- through its next pointers; a page that cannot be read,
  -- or is not an overflow page, ends that chain only — the
  -- rest of the chain stays unreached and is classified
  -- Free below, and the damage surfaces when the chain is
  -- actually accessed. A version chain's FIRST page also
  -- enqueues its previous-batch head (06 section 5.4):
  -- batch reachability runs through the batch links, not
  -- only through the leaf that names the newest batch.
  let mut chainPages : Std.TreeMap PageId Unit := ∅
  let mut pendingChains : Array PageId :=
    (chainHeads.toList.map (·.1)).toArray
  while !pendingChains.isEmpty do
    let head := pendingChains.back!
    pendingChains := pendingChains.pop
    let mut current := head
    let mut firstPage := true
    while current != kNoPage &&
        (chainPages.get? current).isNone do
      match ← inner.pool.fetch current .read with
      | .error _ => break
      | .ok guard =>
        let image ← guard.bytes
        guard.release
        if !OverflowPage.isOverflowImage image then break
        chainPages := chainPages.insert current ()
        if firstPage &&
            OverflowPage.kind image == kChainKindVersion &&
            OverflowPage.previousBatchHead image != kNoPage then
          pendingChains :=
            pendingChains.push (OverflowPage.previousBatchHead image)
        firstPage := false
        current := OverflowPage.nextPage image
  -- Compose the rebuilt array. Reached tree pages get
  -- entries computed from their images; reached overflow
  -- pages are InUse with the garbage figure the
  -- pre-existing map carried (0 for a fresh map) — the one
  -- figure that is not image-derived (05 section 2: a
  -- retained chain's garbage is 0 by definition, so this
  -- preserves exactly the cases where a snapshot said
  -- otherwise).
  let mut rebuilt : Array FsmEntry := Array.replicate count.toNat {}
  for (id, _) in treePages.toList do
    if id.toNat < rebuilt.size then
      rebuilt := rebuilt.set! id.toNat
        (computeTreePageEntry (treeImages.get! id) resolver horizon)
  for (id, _) in chainPages.toList do
    if id.toNat < rebuilt.size then
      let mut garbage : UInt16 := 0
      match ← inner.fsm.entry id with
      | some prior =>
        if prior.kind == .overflow then
          garbage := prior.garbageBytes
      | none => pure ()
      rebuilt := rebuilt.set! id.toNat
        { garbageBytes := garbage, kind := .overflow,
          state := .inUse }
  -- An unreadable page keeps the entry the snapshot carried
  -- for it, verbatim: nothing better is knowable about it
  -- until it is repaired or accessed.
  for (id, _) in unreadable.toList do
    if id.toNat < rebuilt.size then
      match ← inner.fsm.entry id with
      | some prior => rebuilt := rebuilt.set! id.toNat prior
      | none => pure ()
  -- Everything else is Free (05 section 7: any page not
  -- reached and not meta). At open no operation is in
  -- flight, so no page can be mid-detach: Free is exact
  -- here, and a leaked chain page is recovered by this loop
  -- alone. The kind is the pre-existing entry's when there
  -- is one, else read from the page's own header — in
  -- pure-rebuild mode a page that cannot even be classified
  -- is the torn page of section 7's rule and fails the
  -- open; in correction mode the kind is a don't-care (the
  -- page is Free either way) and the classification is
  -- best-effort. The one exception: when the walk was
  -- incomplete, "not reached" no longer proves "not live",
  -- so unreached pages keep their snapshot entries rather
  -- than being freed on a guess.
  for n in [kFirstTreePageId.toNat : count.toNat] do
    let id := n.toUInt64
    if (treePages.get? id).isSome || (chainPages.get? id).isSome ||
        (unreadable.get? id).isSome then
      continue
    if snapshotLoaded && walkFailed then
      match ← inner.fsm.entry id with
      | some prior => rebuilt := rebuilt.set! n prior
      | none => pure ()
      continue
    let mut entry : FsmEntry := { state := .free }
    match ← inner.fsm.entry id with
    | some prior =>
      if prior.kind != .none then
        entry := { entry with kind := prior.kind }
      else
        match ← inner.pool.fetch id .read with
        | .error e =>
          if !snapshotLoaded then
            return .error e
        | .ok guard =>
          let bytes ← guard.bytes
          guard.release
          entry := { entry with kind :=
            match bytes[0]! with
            | 1 => .treeLeaf
            | 2 => .treeInternal
            | 3 => .overflow
            | _ => .none }
    | none =>
      match ← inner.pool.fetch id .read with
      | .error e =>
        if !snapshotLoaded then
          return .error e
      | .ok guard =>
        let bytes ← guard.bytes
        guard.release
        entry := { entry with kind :=
          match bytes[0]! with
          | 1 => .treeLeaf
          | 2 => .treeInternal
          | 3 => .overflow
          | _ => .none }
    rebuilt := rebuilt.set! n entry
  inner.fsm.install rebuilt
  if !snapshotLoaded then
    inner.textLog.info "db"
      "fsm: no usable snapshot; rebuilt by the reachability scan of design-mvcc/05 section 7"
  return .ok ()

-- ------------------------------------------------------------------
-- Checkpoints of this instance (03 section 4)
-- ------------------------------------------------------------------

/-- The checkpoint protocol's slice of this instance (the
C++ `run_checkpoint(*this, ...)` parameter). -/
def checkpointDb (inner : DbInner) : CheckpointDb :=
  { pool := inner.pool
    disk := inner.disk
    log := inner.log
    fsm := inner.fsm
    textLog := inner.textLog
    appendLogRecord := fun record => inner.appendLogRecord record
    appendEndCheckpoint := fun record =>
      inner.appendEndCheckpoint record
    attSnapshot := inner.attSnapshot
    rootPageId := inner.rootPageId
    pageCount := inner.pageCount
    stopRequested := inner.scheduler.stopRequested
    noteCheckpointEnd := fun endLsn =>
      inner.noteCheckpointEnd endLsn
    publishCheckpointMeta := fun endLsn redoStart candidate fsmLsn =>
      inner.publishCheckpointMeta endLsn redoStart candidate
        fsmLsn }

/-- The sharp checkpoint of 03 section 4 (C++
`take_checkpoint`), for the call sites that run quiesced
(creation, recovery end, shutdown): the checkpoint
protocol's degenerate case — flush every dirty page and
sync the DB file first, then the ordinary protocol, whose
snapshots are then truthfully empty with redoStartLsn = the
EndCheckpoint's own LSN. With `cleanShutdown` it then
publishes the meta page once more with the clean-shutdown
flag and the log end, the certificate the fast restart path
verifies (03 section 6.3). The precondition — no active
transaction, no appends in flight from other threads — is
the callers' to establish. Serialised against every other
checkpoint of this instance. -/
def takeCheckpoint (inner : DbInner) (cleanShutdown : Bool) :
    IO (Result Unit) := do
  inner.withCheckpointLock do
    match ← runCheckpoint inner.checkpointDb .sharp
        "sharp" with
    | .error e => return .error e
    | .ok _ =>
      -- The workload counter of 00 section 6.2 restarts at
      -- every completed checkpoint, this one included.
      inner.checkpointWalBaseRef.set (← inner.log.nextLsn)
      if cleanShutdown then
        -- The second publish of 03 section 6.3: the flag and
        -- the log end it certifies, written only after the
        -- checkpoint above is durable.
        inner.withAllocatorLock do
          let logEnd ← inner.log.nextLsn
          inner.state.modify fun s =>
            { s with metaPage := { s.metaPage with cleanShutdown := true, logEndAtShutdown := logEnd } }
          inner.writeMetaLocked
      else
        return .ok ()

/-- The fuzzy runtime checkpoint of 03 section 4 (C++
`run_checkpoint`): callable while transactions run.
Serialised against every other checkpoint of this instance.
The one-argument form is a manual run (the trigger name its
log lines carry); the scheduler's checkpoint task passes
the arm that fired. -/
def runCheckpoint (inner : DbInner) (trigger : String := "manual") :
    IO (Result CheckpointOutcome) := do
  inner.withCheckpointLock do
    match ← JomoDB.runCheckpoint inner.checkpointDb .fuzzy
        trigger with
    | .error e => return .error e
    | .ok outcome =>
      if !outcome.abandoned then
        -- The workload counter of 00 section 6.2 restarts at
        -- every completed checkpoint. An abandoned run
        -- completed nothing, so the counter — and the WAL
        -- bytes it measures — carries over to the next
        -- completed checkpoint.
        inner.checkpointWalBaseRef.set (← inner.log.nextLsn)
      return .ok outcome

-- ------------------------------------------------------------------
-- The DbInner slices the other layers consume
-- ------------------------------------------------------------------

/-- The chain layer's slice of this instance (the C++
`OverflowChains(inner)` construction site): the pool, the
batch allocator, the page-kind bookkeeping and the page
count. -/
def chainDb (inner : DbInner) : ChainDb :=
  { pool := inner.pool
    allocatePages := fun n => do
      -- The deferred chain frees of 06 section 5.3 are
      -- pumped at the allocator, as in the C++
      -- `allocate_pages`: a drained chain's pages rejoin
      -- the free set before it is consulted, so they are
      -- never stranded behind a quiet database. (The C++
      -- pumps inside the allocator; every allocation in
      -- the port crosses this wrapper, which is the same
      -- boundary.)
      let _ ← inner.releaseDeferredChainFrees
      inner.allocatePages n
    notePageKind := fun id kind state =>
      inner.notePageKind id kind state
    markPageFree := fun id => inner.markPageFree id
    pageCount := inner.pageCount }

/-- The tree layer's slice of this instance: the chain
slice, the single-page allocator, the root pair under its
latch, the operation-epoch tickets (the RAII ticket as a
scope, with the raw begin/end pair beside it for the scan
stream that holds a ticket across calls), the quarantine
bookkeeping, and the closed flag. -/
def treeDb (inner : DbInner) : TreeDb :=
  { chainDb := inner.chainDb
    allocatePage := do
      -- The deferred-free pump of the single-page
      -- allocator, as in chainDb.allocatePages above.
      let _ ← inner.releaseDeferredChainFrees
      inner.allocatePage
    rootPageId := inner.rootPageId
    swapRootPageId := fun expected newRoot =>
      inner.swapRootPageId expected newRoot
    withOpTicket := fun body => do
      let number ← inner.beginOpTicket
      try body finally inner.endOpTicket number
    beginOpTicket := inner.beginOpTicket
    endOpTicket := fun number => inner.endOpTicket number
    opTicketsIssued := inner.opTicketsIssued
    notePageQuarantined := fun id point =>
      inner.notePageQuarantined id point
    isClosed := inner.isClosed }

/-- Recovery's slice of this instance (the C++
`run_recovery(*this, ...)` parameter). -/
def recoveryDb (inner : DbInner) : RecoveryDb :=
  { treeDb := inner.treeDb
    appendLogRecord := fun record => inner.appendLogRecord record
    lastCheckpointEndLsn := inner.lastCheckpointEndLsn
    noteTreePage := fun id image => inner.noteTreePage id image
    takeCheckpoint := fun clean => inner.takeCheckpoint clean }

/-- The transaction layer's slice of this instance: the
tree slice, the status table's accessors, the registry,
the append funnel, and the subsystem handles the operations
carry as values. -/
def txDb (inner : DbInner) : TxDb :=
  { treeDb := inner.treeDb
    statusOf := fun id => inner.statusOf id
    locks := inner.locks
    budget := inner.budget
    log := inner.log
    config := inner.config
    path := inner.path
    appendLogRecord := fun record => inner.appendLogRecord record
    lastCheckpointEndLsn := inner.lastCheckpointEndLsn
    noteTreePage := fun id image => inner.noteTreePage id image
    isClosed := inner.isClosed
    isClosing := inner.isClosing
    allocateTxId := inner.allocateTxId
    tryRegisterTx := fun id stateRef =>
      inner.tryRegisterTx id stateRef
    unregisterTx := fun id stateRef =>
      inner.unregisterTx id stateRef
    beginSnapshot := fun id => inner.beginSnapshot id
    publishCommitted := fun id => inner.publishCommitted id
    publishAborted := fun id => inner.publishAborted id
    retireTxStatus := fun id => inner.retireTxStatus id
    noteCommittedDeletes := fun n => inner.noteCommittedDeletes n
    deferChainFree := fun head => inner.deferChainFree head
    releaseDeferredChainFrees := inner.releaseDeferredChainFrees }

/-- One vacuum round's slice of this instance (the C++
`run_vacuum_round(*this, ...)` parameter). -/
def vacuumDb (inner : DbInner) : VacuumDb :=
  { treeDb := inner.treeDb
    fsm := inner.fsm
    config := inner.config
    textLog := inner.textLog
    scheduler := inner.scheduler
    appendLogRecord := fun record => inner.appendLogRecord record
    lastCheckpointEndLsn := inner.lastCheckpointEndLsn
    noteTreePage := fun id image => inner.noteTreePage id image
    statusOf := fun id => inner.statusOf id
    oldestActiveSnapshot := inner.oldestActiveSnapshot
    abortedTxIds := inner.abortedTxIds
    dropStatusOutcomesBelow := fun horizon atStart complete =>
      inner.dropStatusOutcomesBelow horizon atStart complete
    deferAbortedOutcomeDrop := fun id point =>
      inner.deferAbortedOutcomeDrop id point
    releaseQuarantinedPages := inner.releaseQuarantinedPages
    releaseDeferredChainFrees := inner.releaseDeferredChainFrees
    committedDeleteCount := inner.committedDeleteCount
    vacuumDeleteBaseline := inner.vacuumDeleteBaseline
    setVacuumDeleteBaseline := fun value =>
      inner.setVacuumDeleteBaseline value }

-- ------------------------------------------------------------------
-- Termination (07 section 1)
-- ------------------------------------------------------------------

/-- Snapshots the registry and aborts every still-active
transaction in it, through the abort procedure of tx.cpp
(C++ `force_rollback_all`). Best-effort: the internal close
proceeds regardless, and recovery finishes any incomplete
undo (06 section 4). -/
private def forceRollbackAll (inner : DbInner) : IO Unit := do
  let registry ← inner.withRegistryLock do
    return (← inner.state.get).registry
  for (_, stateRef) in registry do
    if (← stateRef.get).phase == .active then
      let claimMutex ← Std.BaseMutex.new
      let tx : Tx :=
        Tx.ofParts inner.txDb { state := stateRef, claimMutex }
      let _ ← tx.abortTransaction

/-- The internal close protocol of 07 section 1 (C++
`DbInner::close`): force-roll-back every still-active
transaction, write back all dirty pages, sync the DB file,
flush and sync the WAL, close the files. Idempotent. Not
part of the public API: it is the open paths' cleanup and
the explicit counterpart of the C++ destructor's
best-effort fallback (the port has no destructor — see
PORTING.md); programs terminate a Db with `shutdown`. -/
def close (inner : DbInner) : IO (Result Unit) := do
  inner.withCloseLock do
    let already ← inner.state.modifyGet fun s =>
      (s.closeAttempted, { s with closeAttempted := true })
    if already then return .ok ()
    -- Stop the scheduler first (00 section 6.4), before the
    -- files below are closed under a task that may still be
    -- running.
    inner.scheduler.stop
    -- Enter the closing state first, so no new transaction
    -- can begin while the roll-back below runs (the tree
    -- stays usable for the undo until closed is set).
    inner.closingRef.set true
    -- Wake any transaction blocked in a lock wait before
    -- the roll-back, and wait until the woken waiters have
    -- actually left the lock manager: the roll-back must not
    -- wait behind a lock request that may never be granted.
    inner.locks.interruptAllWaits
    inner.locks.waitForWaitsToDrain
    -- Force-roll-back first, while the tree and the WAL are
    -- still usable; only then is the Db marked closed.
    inner.forceRollbackAll
    inner.closedRef.set true
    let mut firstError : Result Unit := .ok ()
    let mut haveError := false
    match ← inner.pool.flushAll with
    | .error e =>
      if !haveError then
        firstError := .error e
        haveError := true
    | .ok () => pure ()
    match ← inner.disk.syncDb with
    | .error e =>
      if !haveError then
        firstError := .error e
        haveError := true
    | .ok () => pure ()
    -- Flush and sync the WAL through the log manager:
    -- everything appended up to nextLsn becomes durable.
    match ← inner.log.flushUpTo (← inner.log.nextLsn) with
    | .error e =>
      if !haveError then
        firstError := .error e
        haveError := true
    | .ok () => pure ()
    inner.disk.closeFiles
    inner.log.close
    return firstError

/-- The graceful shutdown protocol of 07 section 1 (C++
`shutdown`) — the ONLY public termination operation: enter
the closing state FIRST (so no new transaction can begin),
abort every still-active transaction, verify that none
remains active, then take the shutdown checkpoint (with the
clean-shutdown flag, which makes the DB file durable and
complete before the certificate is published) and close the
files. On success the instance is fully terminated (a later
`close` becomes a no-op). A successful shutdown is
idempotent; a failed one returns the first error
encountered, leaves the Db closing WITH THE FILES STILL
OPEN, and may be retried. -/
def shutdown (inner : DbInner) : IO (Result Unit) := do
  inner.withCloseLock do
    let s ← inner.state.get
    if s.shutdownDone then return .ok ()
    if s.closeAttempted then
      -- The internal close already ran its protocol and
      -- closed the files: the verified protocol below — and
      -- in particular its checkpoint — can no longer be
      -- performed.
      return .error { error := .dbClosed }
    -- Step 0 (00 section 6.4): stop the scheduler before
    -- anything it drives is wound down. A run in flight
    -- finishes (boundedly) first; a FAILED shutdown's retry
    -- runs the same protocol, but the background tasks stay
    -- stopped.
    inner.scheduler.stop
    -- Step 1a: enter the closing state FIRST, before any
    -- abort. From here on begin fails with dbClosed and
    -- every Tx operation answers dbClosed through its usable
    -- check. The tree layer is deliberately NOT sealed yet —
    -- it refuses raw operations only once closed is set, and
    -- the aborts below still need it for their undo.
    inner.closingRef.set true
    -- Step 1a': wake every transaction blocked in a lock
    -- wait (02 section 5.3) before the abort pass, and wait
    -- for the drain, so the abort pass finds none of them
    -- still inside the lock manager.
    inner.locks.interruptAllWaits
    inner.locks.waitForWaitsToDrain
    let mut firstError : Result Unit := .ok ()
    let mut haveError := false
    -- Step 1b: abort every still-active transaction, with
    -- the same procedure the internal close's force-roll-back
    -- uses. Unlike it, errors are collected: a transaction
    -- is finished regardless of them (recovery completes any
    -- partial undo), but shutdown reports the first one
    -- rather than claiming a clean stop.
    let registry ← inner.withRegistryLock do
      return (← inner.state.get).registry
    for (_, stateRef) in registry do
      if (← stateRef.get).phase == .active then
        let claimMutex ← Std.BaseMutex.new
        let tx : Tx :=
          Tx.ofParts inner.txDb { state := stateRef, claimMutex }
        match ← tx.abortTransaction with
        | .error e =>
          if !haveError then
            firstError := .error e
            haveError := true
        | .ok () => pure ()
    -- Step 1c: confirm the active count is zero — verified,
    -- not inferred from step 1b. Unreachable by construction
    -- (registrations are refused once the closing state is
    -- set, and the abort procedure marks every state it
    -- touches aborted); if it ever fired, flushing on a
    -- false premise would be worse than refusing.
    let remaining ← inner.activeTxCount
    if remaining != 0 then
      return .error { error := .corrupt }
    -- Deferred chain frees (06 section 5.3): with no
    -- active transaction left, every deferral the abort
    -- pass recorded drains here, before the checkpoint
    -- below snapshots the FSM. (Anything a failed free
    -- leaves behind stays marked in use and is reclaimed
    -- by the next open's FSM rebuild.)
    let _ ← inner.releaseDeferredChainFrees
    -- Spill files (07 section 8): every live transaction has
    -- been rolled back above, and each rollback unlinks its
    -- own spill file — so a spill file still present now is
    -- a bug, not a state. Log it at ERROR and unlink
    -- defensively rather than failing the shutdown.
    if ← anySpillFilePresent inner.path then
      inner.textLog.error "db"
        "spill file remained after the shutdown abort pass; unlinking defensively"
      cleanupSpillFiles inner.path (some inner.textLog)
    -- The abort pass is done and verified: seal the tree
    -- layer before the checkpoint, as close does after its
    -- roll-back.
    inner.closedRef.set true
    -- Step 2: the shutdown checkpoint: flush + sync first,
    -- then the Begin/EndCheckpoint records, then the meta
    -- publish and the clean-shutdown certificate publish. A
    -- failed flush means no certificate is appended or
    -- published — a missing certificate is always safe (the
    -- next open simply runs full recovery), while a false
    -- one would not be.
    match ← inner.takeCheckpoint true with
    | .error e =>
      if !haveError then
        firstError := .error e
        haveError := true
    | .ok () => pure ()
    if haveError then return firstError
    -- The text log's shutdown line (00 section 5.3), written
    -- while the logger is certainly still usable.
    inner.textLog.info "db" "shutdown complete"
    -- Step 3: the protocol is complete and its certificate
    -- is durable — release the files, exactly as the
    -- internal close would. closeAttempted is set so a later
    -- close becomes a no-op — it must never flush to
    -- already-closed files. A FAILED shutdown does not reach
    -- this step: it returns above with the files still open,
    -- so it may be retried.
    inner.disk.closeFiles
    inner.log.close
    inner.state.modify fun st =>
      { st with closeAttempted := true, shutdownDone := true }
    return .ok ()

-- ------------------------------------------------------------------
-- Scheduler startup and the open line (00 sections 5.3/6.1)
-- ------------------------------------------------------------------

/-- Registers the three built-in scheduler tasks of 00
section 6.1 (checkpoint, the vacuum placeholder, the
deadlock sweep) over this instance's components, wires the
WAL-poison check, and starts the scheduler thread (C++
`start_scheduler`). Called at the very end of create /
open_existing, after recovery has completed and the open
line is logged — the scheduler's tasks assume a fully open
database. The vacuum registration is a placeholder (its run
body reports nothing-to-do): the vacuum task of 05 replaces
it by name through `registerVacuumTask`. -/
def startScheduler (inner : DbInner) : IO Unit := do
  let cfg := inner.config
  -- The poison predicate of 00 section 6.3: once the log
  -- manager's sticky I/O error is latched, WAL-dependent
  -- tasks cannot succeed and the scheduler suspends them.
  inner.scheduler.setWalPoisonCheck
    (do return (← inner.log.stickyError).isSome)
  -- The checkpoint task (00 sections 6.1 and 6.2): two
  -- triggers — the time interval, and the workload
  -- predicate over the bytes appended since the last
  -- completed checkpoint. The workload arm is registered
  -- only when its threshold is enabled; the append path's
  -- metered notification is what wakes the scheduler
  -- promptly when the predicate turns true.
  let checkpointSpec : TaskSpec :=
    { name := "checkpoint"
      intervalMs := (cfg.checkpoint_interval_seconds * 1000).toNat
      priority := 1  -- after vacuum (00 section 6.1)
      walDependent := true
      workloadDue :=
        if cfg.checkpoint_wal_threshold_bytes > 0 then
          some (do
            return (← inner.walAppendedSinceCheckpoint) >=
              cfg.checkpoint_wal_threshold_bytes)
        else none
      run := fun trigger => do
        let triggerName := match trigger with
          | .interval => "interval"
          | .workload => "wal_threshold"
          | .requested => "manual"
        let logStartBefore ← inner.log.logStartLsn
        match ← inner.runCheckpoint triggerName with
        | .error e => return .error e
        | .ok outcome =>
          -- An abandoned run (00 section 6.4 — the stop flag
          -- cut it before the End record) is neither work nor
          -- failure: the run reports idle so no backoff or
          -- error line follows it out.
          if outcome.abandoned then return .ok .idle
          -- Idle, in 00 section 6.3's words, when nothing was
          -- dirty and nothing could be truncated; anything
          -- else is work done.
          let idle := outcome.dptPages == 0 &&
            outcome.logStartLsn == logStartBefore
          return .ok (if idle then .idle else .didWork) }
  inner.scheduler.registerTask checkpointSpec
  -- The vacuum task's slot (00 section 6.1, 05 section 6):
  -- registered now so the schedule, the backoff state, and
  -- runTaskNow("vacuum") all exist, with a body that reports
  -- nothing-to-do. The vacuum implementation of 05 replaces
  -- this registration BY NAME — same name "vacuum", same
  -- priority 0 (it runs before the checkpoint task, so a
  -- checkpoint persists vacuum's compacted pages), its real
  -- body, and its garbage-share / delete-count workload
  -- predicate over the FSM — without touching this function
  -- or the scheduler.
  inner.scheduler.registerTask
    { name := "vacuum"
      intervalMs := (cfg.vacuum_interval_seconds * 1000).toNat
      priority := 0
      walDependent := true
      run := fun _ => return .ok .idle }
  -- The deadlock sweep (02 sections 3 and 5.3): no workload
  -- trigger — wait-for cycles are not visible in any cheap
  -- counter — so the cadence is the configured interval
  -- alone. Not WAL-dependent: it keeps running on a poisoned
  -- database (00 section 6.3).
  inner.scheduler.registerTask
    { name := "deadlock"
      intervalMs := cfg.deadlock_detection_interval_ms.toNat
      priority := 2
      walDependent := false
      run := fun _ => do
        let n ← inner.locks.detectDeadlocks
        return .ok (if n > 0 then .didWork else .idle) }
  -- Spawns the thread iff some task can trigger (00 section
  -- 6.1); a configuration that disables every interval and
  -- threshold runs threadless.
  inner.scheduler.start

/-- The text log's open line (00 section 5.3): the database
path, the effective configuration source, and the format
version. Emitted once per successful create / open, after
recovery has run (C++ `log_open_line`). -/
def logOpenLine (inner : DbInner) : IO Unit :=
  inner.textLog.info "db"
    ("opened " ++ inner.path ++ " (config=" ++
      (if inner.configSource.isEmpty then "defaults"
       else inner.configSource) ++
      ") format_version=" ++ toString kFormatVersion)

end DbInner

end JomoDB
