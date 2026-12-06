/-
Vacuum: the reclamation pass of design-mvcc/05 sections 4-6
(C++ `src/scheduler/vacuum.hpp` / `vacuum.cpp`).

Vacuum is the only consumer that REMOVES things other
components left behind: dead MVCC versions in leaves (01
section 7's rules, judged against the horizon — the oldest
live snapshot), the overflow chains those versions and
deleted keys referenced (06 section 5.4: the logged leaf
rewrite drops the references first, then the chain pages are
freed directly through the FSM), and empty leaves themselves
(05 section 5.4: unlinked through the tree's structural
machinery, their PageIDs quarantined for one operation epoch
before reuse, 05 section 5.3).

It runs as the scheduler's "vacuum" task (00 section 6.1):
`registerVacuumTask` replaces the placeholder registration
DbInner's scheduler start installed, by name, with the real
body and the workload predicate of 05 section 6 (garbage
share of the database, or committed deletes since the last
round). One run is one bounded round (`runVacuumRound`): the
configured page quantum and time quantum bound it, and it
polls the scheduler's stop flag between steps, so a shutdown
never waits long for it and a busy database is never stalled
by it. Tests drive rounds synchronously through
`Scheduler.runTaskNow "vacuum"` or by calling
`runVacuumRound` directly.

The C++ runs over `DbInner&`; here it runs over a `VacuumDb`,
the DbInner slice the pass touches, in the injected-interface
style of `ChainDb` / `TreeDb` / `RecoveryDb`: the subsystems
the port has already landed (buffer pool and FSM through the
tree slice, scheduler, text log, config) are carried as
values, and the operations that are DbInner's own — the log
append, the status table and its vacuum-facing bookkeeping
(horizon, aborted set, outcome drop and its deferral), the
quarantine release, the delete counters — are injected as
functions, to be supplied by the Phase 9 DbInner assembly.
-/
import JomoDB.Api
import JomoDB.Config
import JomoDB.TextLog
import JomoDB.Page
import JomoDB.BufferPool
import JomoDB.FreeSpaceMap
import JomoDB.OverflowChain
import JomoDB.PageDiff
import JomoDB.Tree
import JomoDB.LogRecord
import JomoDB.VersionStore
import JomoDB.Scheduler

namespace JomoDB

/-- What one round did, for the scheduler body's idle/work
distinction and for tests. C++ `VacuumRoundResult`. -/
structure VacuumRoundResult where
  /-- Versions removed from leaves by rewrite. -/
  versionsReclaimed : UInt64 := 0
  /-- Leaves rewritten in place, plus leaves unlinked. -/
  pagesTouched : UInt64 := 0
  /-- Overflow chain pages marked Free after their references
  were dropped by a logged rewrite or unlink. -/
  chainPagesFreed : UInt64 := 0
  /-- Quarantined tree pages released to Free at round start. -/
  quarantinedReleased : UInt64 := 0
  deriving DecidableEq, Repr, Inhabited

namespace VacuumRoundResult

/-- Whether the round did anything the scheduler counts as
work (C++ `VacuumRoundResult::did_work`). -/
def didWork (r : VacuumRoundResult) : Bool :=
  r.versionsReclaimed > 0 || r.pagesTouched > 0 ||
    r.chainPagesFreed > 0 || r.quarantinedReleased > 0

end VacuumRoundResult

/-- The DbInner slice one vacuum round runs over (the C++
`DbInner&` parameter of `run_vacuum_round`), in the
injected-interface style of `RecoveryDb`. -/
structure VacuumDb where
  /-- The tree layer's DbInner slice; the pool is
  `treeDb.chainDb.pool`, the chain operations and the tree
  are built over it, and the operation-ticket / quarantine
  pair (`opTicketsIssued`, `notePageQuarantined`) is the
  C++ DbInner's epoch bookkeeping the batch release and the
  unlink record through it. -/
  treeDb : TreeDb
  /-- The free space map (the C++ `DbInner::fsm()`). -/
  fsm : FreeSpaceMap
  /-- The parsed configuration (the C++ `DbInner::config()`):
  the round's quanta and the task's thresholds. -/
  config : Config
  /-- The text logger (the C++ `DbInner::text_log()`). -/
  textLog : TextLog
  /-- The scheduler (the C++ `DbInner::scheduler()`): the
  round polls its stop flag between steps. -/
  scheduler : Scheduler
  /-- `DbInner::append_log_record`: encodes the record and
  appends it to the log, maintaining the in-memory ATT under
  the same mutex; returns the record's LSN. Vacuum appends
  only transaction-0 records (PageImage, Update, PageRewrite,
  the dummy CLR), already chained as such. -/
  appendLogRecord : LogRecord → IO (Result Lsn)
  /-- `DbInner::last_checkpoint_end_lsn`: the FPI reference
  point (03 section 3.1) — the End LSN of the last completed
  checkpoint. -/
  lastCheckpointEndLsn : IO Lsn
  /-- `DbInner::note_tree_page`: registers a tree page's FSM
  entry, recomputed from the published image. -/
  noteTreePage : PageId → PageImage → IO Unit
  /-- `DbInner::status_of`: the status table's answer about
  one transaction, taken fresh at each ask. -/
  statusOf : TxId → IO TxStatus
  /-- `DbInner::oldest_active_snapshot`: the vacuum horizon
  of 01 section 7 — the oldest snapshot among live
  transactions, or the current commit sequence when none is
  live. Read once, at round start. -/
  oldestActiveSnapshot : IO UInt64
  /-- `DbInner::aborted_tx_ids`: the IDs whose outcome is
  currently published as aborted — the round-end outcome
  drop's eligibility set, snapshotted before any phase runs. -/
  abortedTxIds : IO (Array TxId)
  /-- `DbInner::drop_status_outcomes_below`: drops finished
  status outcomes a round at the given horizon no longer
  needs (01 section 4.3, rule 3). The aborted arm is gated
  on the round having run a complete pass and on the
  round-start eligibility set; IDs named by
  `deferAbortedOutcomeDrop` are re-gated inside the drop on
  their recorded release points. -/
  dropStatusOutcomesBelow : UInt64 → Array TxId → Bool → IO Unit
  /-- `DbInner::defer_aborted_outcome_drop`: records that an
  aborted outcome must not be dropped until the operation
  epoch passes the given release point (a spill batch
  vacuum unlinked while the batch still named the
  transaction). Repeated calls keep the largest point. -/
  deferAbortedOutcomeDrop : TxId → UInt64 → IO Unit
  /-- `DbInner::release_quarantined_pages`: moves every
  quarantined page whose release point has passed to Free;
  returns how many moved. -/
  releaseQuarantinedPages : IO UInt64
  /-- `DbInner::release_deferred_chain_frees`: frees every
  deferred chain free whose transaction-ID bound has
  drained (06 section 5.3); returns how many chains were
  freed. -/
  releaseDeferredChainFrees : IO UInt64
  /-- `DbInner::committed_delete_count`: the delete-count
  trigger's counter. -/
  committedDeleteCount : IO UInt64
  /-- `DbInner::vacuum_delete_baseline`: the counter value
  the last round left as the delete-count baseline. -/
  vacuumDeleteBaseline : IO UInt64
  /-- `DbInner::set_vacuum_delete_baseline`. -/
  setVacuumDeleteBaseline : UInt64 → IO Unit

namespace VacuumDb

/-- The buffer pool (the C++ `DbInner::pool` member). -/
def pool (db : VacuumDb) : BufferPool := db.treeDb.chainDb.pool

/-- The chain operations over the same slice (the C++
`OverflowChains(inner)`). -/
def chains (db : VacuumDb) : OverflowChains := ⟨db.treeDb.chainDb⟩

/-- The tree over the same slice (the C++ `Tree(inner)`). -/
def tree (db : VacuumDb) : Tree := Tree.new db.treeDb

/-- `DbInner::page_count`: the file's page count. -/
def pageCount (db : VacuumDb) : IO UInt64 := db.treeDb.chainDb.pageCount

end VacuumDb

-- ------------------------------------------------------------------
-- Shared helpers (vacuum.cpp)
-- ------------------------------------------------------------------

/-- The status resolution vacuum judges versions by:
DbInner's status table, with an unknown ID read as committed
at sequence 0 (01 section 4.3). This is the same mapping
DbInner::note_tree_page hands to compute_tree_page_entry
(db_inner.cpp's fsm_resolver_for), so the collection walk
and the FSM's garbage accounting — which selected the round's
candidates — cannot disagree about a version. C++
`resolve_status`. -/
private def resolveStatus (db : VacuumDb) (tx : TxId) :
    IO FsmTxResolution := do
  let status ← db.statusOf tx
  return match status.kind with
    | .active => { outcome := .active }
    | .committed =>
      { outcome := .committed, commitSequence := status.commitSequence }
    | .aborted => { outcome := .aborted }
    | .unknown => { outcome := .unknown }

/-- The commit sequence a resolution contributes (0 for
unknown, as in free_space_map.cpp). C++ `resolution_csn`. -/
private def resolutionCsn (r : FsmTxResolution) : UInt64 :=
  if r.outcome == .committed then r.commitSequence else 0

/-- C++ `resolution_committed`. -/
private def resolutionCommitted (r : FsmTxResolution) : Bool :=
  r.outcome == .committed || r.outcome == .unknown

/-- Two leaf cells carry the same key when their key
descriptors agree in full — the grouping rule of
compute_tree_page_entry (total length, chain head, stored
bytes), transcribed so the walk below groups exactly as the
FSM accounted. C++ `same_key`. -/
private def sameKey (a b : TreePage.LeafCell) : Bool :=
  a.keyLength == b.keyLength && a.keyChainHead == b.keyChainHead &&
    a.key == b.key

/-- Copies a guard's current image out (C++ `image_of`). -/
private def imageOf (guard : PageGuard) : IO PageImage :=
  guard.bytes

-- ------------------------------------------------------------------
-- One round's mutable state
-- ------------------------------------------------------------------

/-- One round's mutable state: the quantum budget and the
tallies the result reports. The budget is spent in PAGES —
one per leaf rewrite, one per unlink, and one per chain page
marked Free (05 section 5.3 as amended: chain marking is part
of the round's work, not a free tail) — and bounded in TIME
by the configured millisecond quantum; the scheduler's stop
flag ends the round between steps. The C++ `Round` struct,
held in a reference cell because every phase and helper of
the round reads and spends from it. -/
private structure RoundState where
  /-- The horizon, read once at round start. -/
  horizon : UInt64
  /-- The deadline, in monotonic milliseconds
  (`IO.monoMsNow`, the port's steady clock). -/
  deadlineMs : Nat
  /-- Pages of quantum left. -/
  pagesLeft : UInt64
  /-- The tallies the result reports. -/
  result : VacuumRoundResult := {}
  /-- Set the moment any collection phase ends early — the
  page quantum spent, the deadline reached, or the stop flag
  seen. The round's outcome drop reads it: only a round that
  was NOT cut short ran the complete pass the aborted arm of
  the drop requires (see `VacuumDb.dropStatusOutcomesBelow`). -/
  cutShort : Bool := false
  /-- Set when the batch analysis finds a round-start aborted
  transaction still named by a batch that stays linked (05
  section 4.1's whole-batch rule forbids collecting part of
  it, so the trace survives the pass): the drop reads it
  alongside `cutShort` — the pass was complete, but it did
  not retire that outcome's every trace. Batches RELEASED by
  the round are the mirror case and do not set this flag:
  their aborted traces are deferred to the batches' release
  points instead (the analysis collects them into the plans'
  released_aborted_ids and collect_leaf registers them with
  the DbInner), and the drop re-checks that deferral on
  every round. -/
  batchAbortedLeftovers : Bool := false
  /-- The round-start eligibility set for the outcome drop
  (snapshotted in `runVacuumRound` before any phase runs). -/
  abortedAtStart : Array TxId := #[]
  deriving Inhabited

/-- C++ `Round::budget_left`: quantum, deadline and stop
flag. -/
private def budgetLeft (db : VacuumDb) (round : IO.Ref RoundState) :
    IO Bool := do
  let st ← round.get
  if st.pagesLeft == 0 then return false
  if (← IO.monoMsNow) >= st.deadlineMs then return false
  return !(← db.scheduler.stopRequested)

/-- The deadline / stop-flag half of the budget, without the
page quantum: the evaluation pass (phase 0) is bounded by
time and the stop flag only, never by the quantum. -/
private def timeLeft (db : VacuumDb) (round : IO.Ref RoundState) :
    IO Bool := do
  let st ← round.get
  if (← IO.monoMsNow) >= st.deadlineMs then return false
  return !(← db.scheduler.stopRequested)

/-- Spends one page of the quantum; false when the round must
stop before doing the work the page represents. C++
`Round::spend_page`. -/
private def spendPage (db : VacuumDb) (round : IO.Ref RoundState) :
    IO Bool := do
  if !(← budgetLeft db round) then return false
  round.modify (fun st => { st with pagesLeft := st.pagesLeft - 1 })
  return true

-- ------------------------------------------------------------------
-- The vacuum sink (vacuum.cpp's VacuumSink)
-- ------------------------------------------------------------------

/-- The sink vacuum's structural operations report through:
the tx-0 system context of 03 section 2.6, in the exact form
the recovery undo sink uses — an FPI PageImage first when the
page's stamp predates the last completed checkpoint (03
section 3.1), then a tx-0 Update carrying the byte diff, the
page stamped with the Update's LSN, and the FSM entry
recomputed from the published image. Vacuum creates no
pages; page_created is implemented anyway (a tx-0 PageImage
publish) so the sink is complete for any structural caller.
C++ `VacuumSink`. -/
private def mkVacuumSink (db : VacuumDb) : PageChangeSink :=
  let publishChanged : PageGuard → PageImage → IO (Result Unit) :=
    fun guard before => do
      let pool := db.pool
      if TreePage.pageLsnOf before < (← db.lastCheckpointEndLsn) then
        let image : LogRecord :=
          { type := .pageImage, pageId := guard.pageId,
            pageImage := before }
        match ← db.appendLogRecord image with
        | .error e => return .error e
        | .ok published =>
          pool.notePageRecord guard.pageId published
          -- The epoch FPI memory (Stage 8), as in the
          -- transaction sink.
          pool.noteEpochFpi guard.pageId published
      let after ← imageOf guard
      let record : LogRecord :=
        { type := .update, pageId := guard.pageId,
          spans := diffPageSpans before after }
      if !record.spans.isEmpty then
        match ← db.appendLogRecord record with
        | .error e => return .error e
        | .ok published =>
          guard.setBytes (TreePage.setPageLsn after published)
          pool.notePageRecord guard.pageId published
      guard.markDirty
      -- The pages this sink serves are tree pages (the
      -- unlink's parent and predecessor); the overflow guard
      -- is the recovery sink's defensive form, kept so the
      -- sink stays correct for any structural caller.
      let after ← imageOf guard
      if !OverflowPage.isOverflowImage after then
        db.noteTreePage guard.pageId after
      return .ok ()
  { dataPageChanged := publishChanged
    structuralPageChanged := publishChanged
    pageCreated := fun guard => do
      let image ← imageOf guard
      let record : LogRecord :=
        { type := .pageImage, pageId := guard.pageId,
          pageImage := image }
      match ← db.appendLogRecord record with
      | .error e => return .error e
      | .ok published =>
        db.pool.notePageRecord guard.pageId published
        -- A first-publication image is the page's epoch FPI
        -- (Stage 8), as in the transaction sink.
        db.pool.noteEpochFpi guard.pageId published
        guard.markDirty
        -- FSM registration, as in the recovery sink: a tree
        -- page's entry is recomputed from the published
        -- image; an overflow page registers kind/state only.
        if !image.isEmpty &&
            (image[0]! == PageType.leaf.toByte ||
             image[0]! == PageType.internal.toByte) then
          db.noteTreePage guard.pageId image
        else
          db.treeDb.chainDb.notePageKind guard.pageId .overflow .inUse
        return .ok () }

-- ------------------------------------------------------------------
-- Chain enumeration and freeing (vacuum.cpp)
-- ------------------------------------------------------------------

/-- Enumerates one overflow chain's pages, head first,
WITHOUT marking anything: the walk of
OverflowChains::free_chain (bounded by the head's declared
total length — or, for a streamed chain whose head declares
only its cumulative length, by the file's page count;
stopping at the first non-overflow page), split from the
marking so the round can spend quantum page by page as it
marks. The enumeration reads the pages, so it must complete
before any page is freed — a freed page could be reused and
rewritten under the walk (06 section 5.3). C++
`enumerate_chain`. -/
private def enumerateChain (db : VacuumDb) (head : PageId) :
    IO (Result (Array PageId)) := do
  let mut pages : Array PageId := #[]
  let mut current := head
  let mut bound : UInt64 := 0  -- page-count bound from the head page
  while current != kNoPage do
    match ← db.pool.fetch current .read with
    | .error e => return .error e
    | .ok guard =>
      let image ← imageOf guard
      guard.release
      if !OverflowPage.isOverflowImage image then
        break  -- the unpublished tail of a partial chain
      if pages.isEmpty then
        -- The head-derived bound of 06 section 5.3, as in
        -- free_chain: a streamed chain's head (flags bit 1)
        -- declares only its own cumulative length, so the
        -- bound is the file's page count for it.
        bound := ← if OverflowPage.streamed image then
            db.pageCount
          else
            pure ((OverflowPage.totalLength image +
              kOverflowPayloadSize.toUInt64 - 1) /
              kOverflowPayloadSize.toUInt64)
        if bound == 0 then break
      if pages.size.toUInt64 >= bound then break
      pages := pages.push current
      current := OverflowPage.nextPage image
  return .ok pages

/-- Frees one chain whose referencing cell is already gone
(the logged rewrite or unlink that dropped the head is
durable in the WAL — 06 section 5.4's order), marking its
pages Free directly through the FSM: chain freeing is never
logged. Each marked page spends quantum; when the budget
runs out the rest of the chain is simply left allocated — a
leak the open-time FSM rebuild recovers, never a corruption.
C++ `free_chain_pages`. -/
private def freeChainPages (db : VacuumDb) (round : IO.Ref RoundState)
    (head : PageId) : IO (Result Unit) := do
  if head == kNoPage then return .ok ()
  match ← enumerateChain db head with
  | .error e => return .error e
  | .ok pages =>
    -- The overflow refresh of 05 section 3, applied to a
    -- chain on its way out: the chain is collectable, so
    -- every page carries the full-page garbage figure from
    -- this moment — a page the marking below does not reach
    -- (the quantum can stop the free mid-chain, 05 section
    -- 5.3) already reads as the garbage it is in the totals
    -- the trigger and the ranking consume. A page that IS
    -- marked goes Free with zeroed figures (mark_free), so
    -- no page is ever counted both as garbage and as free.
    for id in pages do
      db.fsm.setGarbageBytes id kPageSize.toUInt16
    for id in pages do
      if !(← spendPage db round) then return .ok ()
      db.treeDb.chainDb.markPageFree id
      round.modify (fun st =>
        { st with result :=
          { st.result with
            chainPagesFreed := st.result.chainPagesFreed + 1 } })
    return .ok ()

-- ------------------------------------------------------------------
-- Version evaluation and collection in one leaf (05 section 4)
-- ------------------------------------------------------------------

/-- The successor state a group's judgement carries from one
version to the next older one (and, at the segment boundary,
from the in-leaf segment into the spill batches behind it —
the collectable set of a logical chain is judged on the chain
as a whole, 05 section 4): whether a surviving-or-judged
successor exists yet, and the commit sequence it contributes
(unbounded while its creator is still active). C++
`SuccessorState`. -/
private structure SuccessorState where
  «have» : Bool := false
  csn : UInt64 := 0
  deriving DecidableEq, Repr, Inhabited

/-- Judges one version (05 section 4's rules 1–3, transcribed
from the in-leaf walk): returns whether the version survives,
together with the successor state advanced exactly as the
walk's per-cell code does — an aborted creator is collected
and is not a successor; an active creator survives and
shields everything older behind an unbounded successor; a
committed (or unknown) creator is judged by the tombstone
test when it is the newest judged so far and by its
successor's sequence otherwise, and becomes the successor
either way. Shared by the in-leaf walk and the batch analysis
so a version's fate never depends on which side of the spill
boundary it sits. C++ `judge_version`. -/
private def judgeVersion (db : VacuumDb) (creator deleter : TxId)
    (successor : SuccessorState) (horizon : UInt64) :
    IO (Bool × SuccessorState) := do
  let kUnbounded : UInt64 := ~~~0
  let creatorRes ← resolveStatus db creator
  if creatorRes.outcome == .aborted then
    return (false, successor)  -- rule 3; not a successor either
  if creatorRes.outcome == .active then
    return (true, { «have» := true, csn := kUnbounded })
  let csn := resolutionCsn creatorRes
  let mut keep := true
  if !successor.«have» then
    let mut tombstone := false
    if deleter != 0 then
      let deleterRes ← resolveStatus db deleter
      if resolutionCommitted deleterRes &&
          resolutionCsn deleterRes <= horizon then
        tombstone := true
    keep := !tombstone
  else
    keep := successor.csn > horizon
  return (keep, { «have» := true, csn })

/-- One version group of the walked leaf: everything the
batch analysis (05 section 4, class 5) needs to continue the
group's judgement into its spill batches and to act on the
result — the group's survivor range in `LeafWalk.survivors`,
its key descriptor (for building a promotion cell), its
batch link, and the successor state the in-leaf judgement
ended with. C++ `GroupWalk`. -/
private structure GroupWalk where
  survivorBegin : Nat := 0
  survivorEnd : Nat := 0
  inLeafSurvivor : Bool := false
  /-- The group's stored key bytes (the first cell's). -/
  keyStored : ByteArray := ByteArray.empty
  keyLength : UInt64 := 0
  keyChainHead : PageId := 0
  /-- The group's spill-batch link (01 section 3.4), read from
  its oldest in-leaf cell; 0 when the group never spilled. -/
  versionChainHead : PageId := 0
  endSuccessor : SuccessorState := {}
  deriving Inhabited

/-- The outcome of walking one leaf's version groups against
a horizon: the survivors (write-form cells whose bytes are
the walked image's), the chain heads of the collected
versions (and of fully collected groups), the chain heads
the walk retained, the collected count, and the leaf's
in-leaf garbage figure of 05 section 2 — holes plus the byte
cost of every collected cell, the figure
compute_tree_page_entry reports for the same image and
horizon, by construction: this walk and that computation are
one transcription of the rules, kept in step deliberately.
C++ `LeafWalk`. -/
private structure LeafWalk where
  survivors : Array TreePage.LeafCellData := #[]
  /-- Collected versions' value chains. -/
  valueChains : Array PageId := #[]
  /-- Fully collected groups' key chains. -/
  keyChains : Array PageId := #[]
  /-- Kept versions' value chains + surviving groups' key
  chains. -/
  retainedChains : Array PageId := #[]
  collected : UInt64 := 0
  /-- Survivor cells whose deleter mark the walk cleared
  because the deleter resolved aborted: the delete never
  happened, so the mark is void for every snapshot, and the
  rewrite drops it. A leaf whose only garbage is such marks
  still needs its rewrite — this count is what makes
  collect_leaf decide that (and, with the collected versions,
  it is how a complete pass physically retires every trace
  of an aborted transaction; see the round's outcome drop). -/
  marksCleared : UInt64 := 0
  garbageBytes : UInt64 := 0
  /-- The leaf's groups, in slot order (see `GroupWalk`): the
  batch analysis and the collection act on them. -/
  groups : Array GroupWalk := #[]
  deriving Inhabited

/-- The per-version decisions of 05 section 4, transcribed
once for both of vacuum's consumers — `collectLeaf` (which
acts on them) and the round's evaluation pass (which
refreshes chain figures and ranks candidates by them), so
the two can never disagree about a version:

  - a version whose creator aborted is collected (rule 3);
  - a version whose creator is still active is kept, and
    shields every older version of its key behind an
    unbounded successor sequence (the group is untouchable
    until the creator resolves);
  - the newest surviving version is collected only as a
    tombstone: its deleter resolved committed at or below
    the horizon (rule 2 — the delete is visible to every
    live snapshot, so the key is gone for everyone);
  - any older version is collected exactly when its newest
    surviving successor committed at or below the horizon
    (rule 1 — every live snapshot resolves the key to that
    successor or newer);
  - a surviving version whose deleter resolved aborted
    keeps its cell but loses the mark: the delete never
    happened, so the mark is void for every snapshot, and
    clearing it is what lets a complete pass retire the
    last physical trace of an aborted transaction (the
    outcome drop at round end relies on it).

A group collected in full takes its key chain with it: all
of a key's cells share one key descriptor (06 section 3.1),
so the chain is referenced by the group's cells alone and
is freed with the last of them. C++ `walk_leaf`. -/
private def walkLeaf (db : VacuumDb) (image : PageImage)
    (horizon : UInt64) : IO LeafWalk := do
  let mut walk : LeafWalk := {}
  let contentSpan := kPageSize - TreePage.contentStart image
  walk := { walk with
    garbageBytes := (contentSpan - TreePage.liveContentBytes image).toUInt64 }
  let cells := TreePage.cellCount image
  let mut slot := 0
  while slot < cells do
    let first := TreePage.leafCell image slot
    let mut groupEnd := slot + 1
    while groupEnd < cells &&
        sameKey (TreePage.leafCell image groupEnd) first do
      groupEnd := groupEnd + 1
    let mut successor : SuccessorState := {}
    let mut groupAnySurvivor := false
    let groupKeyChain := first.keyChainHead
    let mut group : GroupWalk :=
      { survivorBegin := walk.survivors.size
        keyStored := first.key
        keyLength := first.keyLength
        keyChainHead := groupKeyChain
        versionChainHead :=
          (TreePage.leafCell image (groupEnd - 1)).versionChainHead }
    for i in [slot:groupEnd] do
      let cell := TreePage.leafCell image i
      let (keep, succ') ← judgeVersion db cell.creator cell.deleter
        successor horizon
      successor := succ'
      if keep then
        let mut data : TreePage.LeafCellData :=
          { key := cell.key, value := cell.value,
            keyLength := cell.keyLength, valueLength := cell.valueLength,
            keyChainHead := cell.keyChainHead,
            valueChainHead := cell.valueChainHead,
            creator := cell.creator, deleter := cell.deleter,
            versionChainHead := cell.versionChainHead }
        if data.deleter != 0 &&
            (← resolveStatus db data.deleter).outcome == .aborted then
          -- The deleter aborted: its delete never happened,
          -- so the mark is void for every snapshot (the
          -- visibility walk reads an aborted deleter exactly
          -- as no mark). The rewrite drops it — a complete
          -- pass thereby retires an aborted transaction's
          -- marks along with its versions, which is the
          -- precondition for dropping its status outcome at
          -- round end.
          data := { data with deleter := 0 }
          walk := { walk with marksCleared := walk.marksCleared + 1 }
        walk := { walk with survivors := walk.survivors.push data }
        groupAnySurvivor := true
        if cell.valueChainHead != kNoPage then
          walk := { walk with
            retainedChains := walk.retainedChains.push cell.valueChainHead }
      else
        walk := { walk with
          collected := walk.collected + 1
          garbageBytes := walk.garbageBytes +
            ((TreePage.cellContent image i).size + kSlotSize).toUInt64 }
        if cell.valueChainHead != kNoPage then
          walk := { walk with
            valueChains := walk.valueChains.push cell.valueChainHead }
    group := { group with
      survivorEnd := walk.survivors.size
      inLeafSurvivor := groupAnySurvivor
      endSuccessor := successor }
    walk := { walk with groups := walk.groups.push group }
    if group.versionChainHead == 0 then
      -- No spill tail: the group's fate is decided by its
      -- in-leaf cells alone, here. A group WITH a tail
      -- defers its key chain's disposition to the batch
      -- analysis, which knows whether the logical chain
      -- survives anywhere.
      if !groupAnySurvivor && groupKeyChain != kNoPage then
        walk := { walk with keyChains := walk.keyChains.push groupKeyChain }
      if groupAnySurvivor && groupKeyChain != kNoPage then
        walk := { walk with
          retainedChains := walk.retainedChains.push groupKeyChain }
    slot := groupEnd
  return walk

-- ------------------------------------------------------------------
-- Spill batch analysis (05 section 4, class 5)
-- ------------------------------------------------------------------

/-- One spill batch of a group, as the analysis read it, with
the per-record judgement the shared rules produced. C++
`BatchInfo`. -/
private structure BatchInfo where
  head : PageId := 0
  previousBatchHead : PageId := 0
  pages : Array PageId := #[]
  records : Array VersionRecord := #[]
  /-- Parallel to `records`. -/
  recordKept : Array Bool := #[]
  /-- Every record collectable. -/
  fullyCollectable : Bool := false
  /-- Some record survives. -/
  hasSurvivor : Bool := false
  deriving Inhabited

/-- What the analysis decides for one group with a spill
tail: the figures the evaluation pass publishes, and the
collection plan collect_leaf executes — whole batches
released from the old end, the severing target, and, when
the group's in-leaf segment collected in full while a batch
record survives, the promotion that keeps the chain's head
in the leaf (01 section 3.1). C++ `BatchPlan`. -/
private structure BatchPlan where
  hasBatches : Bool := false
  /-- Newest first. -/
  batches : Array BatchInfo := #[]
  /-- The logical chain has a surviving version somewhere
  (drives the group's key chain disposition). -/
  anySurvivor : Bool := false
  /-- Pages of the released batches, in enumeration order
  (read while the batches were still linked, 05 section
  5.3), marked Quarantined after the severing. -/
  releasePages : Array PageId := #[]
  /-- The value chains of the records the released batches
  held, freed after the leaf rewrite. -/
  releaseValueChains : Array PageId := #[]
  /-- The count of records the release removes. -/
  recordsRemoved : UInt64 := 0
  /-- Round-start aborted transactions named by the records
  the release removes — as a removed record's creator, or
  as a deleter mark on one. Their outcomes must not drop at
  round end even though the pass retired every LINKED
  trace: a reader that copied a released batch's head before
  the severing may still be streaming it under its
  operation ticket, resolving these IDs with no latch held.
  collect_leaf registers them with the DbInner's
  defer_aborted_outcome_drop at the batch's release point,
  and the drop re-checks the epoch on later rounds. -/
  releasedAbortedIds : Array TxId := #[]
  /-- The oldest retained batch whose previous-batch field
  the severing PageRewrite zeroes (0 = no severing). -/
  severTarget : PageId := 0
  /-- Promotion (see above): the record that becomes the
  group's in-leaf cell, and the copy of its source batch —
  the records strictly older than it, written as a fresh
  batch with previous-batch link `copyPrev` — when any such
  records exist. -/
  promote : Bool := false
  promoted : VersionRecord := ⟨0, 0, ⟨ByteArray.empty, 0, 0⟩⟩
  copyNeeded : Bool := false
  copyRecords : Array VersionRecord := #[]
  copyPrev : PageId := 0
  /-- The batch link the group's leaf tail must carry after
  the round. When `copyNeeded` is set the caller replaces
  this with the written copy's head. -/
  finalTailLink : PageId := 0
  /-- Pages in fully collectable batches (the FSM figure and
  ranking input of 05 sections 2 and 6). -/
  fullyCollectablePages : UInt64 := 0
  /-- Any release, severing, or promotion. -/
  hasWork : Bool := false
  deriving Inhabited

/-- Analyses one group's spill batches: reads them newest
first, continues the group's judgement from the in-leaf
walk's end successor state with the identical rules, sets
the batches' FSM garbage figures (05 section 3's refresh row
for a group with spill batches), decides the group's key
chain disposition into the walk, and returns the collection
plan together with the updated walk and the aborted-leftover
flag. Collectable versions always form a suffix of the
logical chain, so the release set is a run of whole batches
from the old end (05 section 4.1's hard rule: never a proper
part of a batch — a batch containing any surviving record is
retained entire, its collectable records deferred garbage
bounded by one batch per key).

`abortedAtStart` is the round's outcome-drop eligibility
set, or `none` on the evaluation pass. When a batch that
stays linked after the plan still names one of those
transactions — as a record's creator, or as a deleter mark
vacuum cannot clear without a copy — the returned leftover
flag is set: the round's pass has not physically retired
that outcome's every trace, so the outcome must not be
dropped at round end (see `runVacuumRound`). The mirror case
— an aborted transaction named by records of a batch the
plan RELEASES — is collected into the plan's
released_aborted_ids (by status resolution, so it also
catches transactions that aborted after the round began):
the batch leaves the chain, but its outcome's drop is
deferred to the batch's release point, not cleared. C++
`analyse_group_batches`. -/
private def analyseGroupBatches (db : VacuumDb) (walk : LeafWalk)
    (group : GroupWalk) (horizon : UInt64)
    (abortedAtStart : Option (Array TxId)) :
    IO (Result (LeafWalk × BatchPlan × Bool)) := do
  let mut walk := walk
  let mut plan : BatchPlan :=
    { hasBatches := true, anySurvivor := group.inLeafSurvivor }
  let chains := db.chains
  -- Read the batches, newest first, following the
  -- previous-batch links — the enumeration of 05 section
  -- 5.3, done while everything is still linked.
  let mut batches : Array BatchInfo := #[]
  let mut head := group.versionChainHead
  while head != 0 do
    match ← chains.readBatch head with
    | .error e => return .error e
    | .ok batch =>
      batches := batches.push
        { head := head, previousBatchHead := batch.previousBatchHead,
          pages := batch.pages, records := batch.records }
      head := batch.previousBatchHead
  -- Judge the records, continuing the in-leaf walk's
  -- successor state across the boundary.
  let mut successor := group.endSuccessor
  for bi in [0:batches.size] do
    let batch := batches[bi]!
    let mut info : BatchInfo :=
      { batch with recordKept := #[], fullyCollectable := true }
    for record in batch.records do
      let (keep, succ') ← judgeVersion db record.creator record.deleter
        successor horizon
      successor := succ'
      info := { info with recordKept := info.recordKept.push keep }
      if keep then
        info := { info with hasSurvivor := true, fullyCollectable := false }
        plan := { plan with anySurvivor := true }
    if info.fullyCollectable then
      plan := { plan with
        fullyCollectablePages :=
          plan.fullyCollectablePages + batch.pages.size.toUInt64 }
    -- The batch garbage figure (05 section 2): the full page
    -- size per page once every record in the batch is
    -- collectable, else 0. The retained direction takes the
    -- same head-check shortcut as refresh_chain_garbage
    -- (collectability is monotone).
    let garbage : UInt16 :=
      if info.fullyCollectable then kPageSize.toUInt16 else 0
    let mut skip := false
    if !info.fullyCollectable then
      match ← db.fsm.entry batch.head with
      | some entry => if entry.garbageBytes == 0 then skip := true
      | none => pure ()
    if !skip then
      for id in batch.pages do
        db.fsm.setGarbageBytes id garbage
    batches := batches.set! bi info
  -- The key chain's disposition, deferred by walk_leaf for
  -- groups with a tail: freed only when the logical chain
  -- survives nowhere.
  if group.keyChainHead != kNoPage then
    if plan.anySurvivor then
      walk := { walk with
        retainedChains := walk.retainedChains.push group.keyChainHead }
    else
      walk := { walk with
        keyChains := walk.keyChains.push group.keyChainHead }
  -- The release run: whole batches from the old end,
  -- stopping at the first (from that end) batch containing
  -- a surviving record — the boundary batch, retained
  -- entire. Batches newer than the boundary that are fully
  -- collectable are retained this round (their garbage is
  -- deferred, not lost: the boundary moves as snapshots age,
  -- and a later round releases them).
  let count := batches.size
  let mut boundary := count  -- index of the boundary batch
  let mut released : Array Bool := Array.replicate count false
  for i in [0:count] do
    let idx := count - 1 - i
    if !batches[idx]!.fullyCollectable then
      boundary := idx
      break
    released := released.set! idx true
  let runReleased := boundary + 1 < count || boundary == count
  -- Promotion: the in-leaf segment collected in full but a
  -- batch record survives. The newest surviving record — the
  -- first kept record scanning newest first — becomes the
  -- group's in-leaf cell; its source batch is replaced by a
  -- copy holding the records strictly older than it (records
  -- newer than it in that batch are all collectable and are
  -- collected by the same act), and every batch newer than
  -- the source leaves the chain with it (the relink bypasses
  -- them, and they are wholly collectable by construction).
  let mut source := count  -- index of the promotion source
  if !group.inLeafSurvivor && plan.anySurvivor then
    for i in [0:count] do
      if source != count then break
      let srcBatch := batches[i]!
      for j in [0:srcBatch.records.size] do
        if srcBatch.recordKept[j]! then
          source := i
          let mut promoted := srcBatch.records[j]!
          -- The promoted record's own mark, when its deleter
          -- aborted, is void — cleared here as walk_leaf
          -- clears survivors' marks.
          if promoted.deleter != 0 &&
              (← resolveStatus db promoted.deleter).outcome == .aborted then
            promoted := { promoted with deleter := 0 }
          let mut copyRecords : Array VersionRecord := #[]
          for k in [j + 1:srcBatch.records.size] do
            let mut kept := srcBatch.records[k]!
            if kept.deleter != 0 &&
                (← resolveStatus db kept.deleter).outcome == .aborted then
              kept := { kept with deleter := 0 }  -- void mark, as above
            copyRecords := copyRecords.push kept
          plan := { plan with
            promote := true, promoted,
            copyRecords,
            copyNeeded := !copyRecords.isEmpty,
            -- The copy links where the source batch linked —
            -- unless the source IS the boundary batch, whose
            -- older neighbours are all in the release run:
            -- then the copy is the oldest batch and links
            -- to 0.
            copyPrev := if boundary == i then 0 else srcBatch.previousBatchHead }
          plan := { plan with finalTailLink := plan.copyPrev }
          break
  if plan.promote then
    -- Release: the run, the source batch, and every batch
    -- newer than the source. Severing still applies to the
    -- boundary batch when it is not the source.
    for i in [0:source + 1] do
      released := released.set! i true
    if runReleased && boundary != count && boundary != source then
      plan := { plan with severTarget := batches[boundary]!.head }
  else
    plan := { plan with
      finalTailLink := if boundary == count then 0
        else group.versionChainHead }
    if runReleased && boundary != count then
      plan := { plan with severTarget := batches[boundary]!.head }
  -- The release bookkeeping: pages to quarantine, value
  -- chains to free, records removed. For the promotion
  -- source only the records newer than the promoted one —
  -- the records before the first kept one — are removed:
  -- the promoted record moves to the leaf and the copy's
  -- records stay in the chain.
  for i in [0:count] do
    if !released[i]! then continue
    let batch := batches[i]!
    plan := { plan with
      releasePages := plan.releasePages ++ batch.pages }
    let mut removed := batch.records.size
    if plan.promote && i == source then
      removed := 0
      while removed < batch.records.size && !batch.recordKept[removed]! do
        removed := removed + 1
    plan := { plan with
      recordsRemoved := plan.recordsRemoved + removed.toUInt64 }
    for j in [0:removed] do
      let record := batch.records[j]!
      if record.value.chainHead != kNoPage then
        plan := { plan with
          releaseValueChains :=
            plan.releaseValueChains.push record.value.chainHead }
      -- Aborted traces among the removed records: a creator
      -- (or deleter) that resolves aborted is, in a batch,
      -- necessarily a trace of the one abort path that
      -- publishes without undo (07 section 7.3) — an ordinary
      -- abort's undo removes its records before its outcome
      -- is published, so no batch can name it. The batch is
      -- about to be unlinked, but a streaming reader may
      -- still resolve the ID against the outcome, so the
      -- outcome's drop is deferred to the batch's release
      -- point (collect_leaf registers these).
      if (← resolveStatus db record.creator).outcome == .aborted then
        plan := { plan with
          releasedAbortedIds :=
            plan.releasedAbortedIds.push record.creator }
      if record.deleter != 0 &&
          (← resolveStatus db record.deleter).outcome == .aborted then
        plan := { plan with
          releasedAbortedIds :=
            plan.releasedAbortedIds.push record.deleter }
  plan := { plan with
    batches,
    hasWork := plan.promote || plan.severTarget != 0 ||
      !plan.releasePages.isEmpty }
  -- Aborted leftovers in batches that stay linked: a record
  -- naming a round-start aborted transaction (as creator, or
  -- as a deleter mark this round does not clear) means the
  -- pass has not retired that outcome's every trace.
  -- (Batches the plan releases are the mirror case, handled
  -- in the release bookkeeping above: their aborted traces
  -- go to released_aborted_ids and defer the drop to the
  -- batch's release point instead of blocking it outright.)
  let mut abortedLeftover := false
  if let some atStart := abortedAtStart then
    for i in [0:count] do
      if released[i]! then continue
      for record in batches[i]!.records do
        if atStart.contains record.creator ||
            (record.deleter != 0 && atStart.contains record.deleter) then
          abortedLeftover := true
    if plan.promote then
      -- The copy stays linked: a copied record whose creator
      -- is a round-start aborted transaction (possible —
      -- records older than the promoted one are copied
      -- verbatim, collectable or not) is a surviving trace
      -- too.
      for record in plan.copyRecords do
        if atStart.contains record.creator then
          abortedLeftover := true
  return .ok (walk, plan, abortedLeftover)

-- ------------------------------------------------------------------
-- Evaluation and collection (vacuum.cpp)
-- ------------------------------------------------------------------

/-- Refreshes one overflow chain's FSM garbage figures from
its owner's collectability (05 section 3's overflow row):
every page of the chain gets garbageBytes = the full page
size when the chain is collectable, 0 while it is retained.
Returns the number of pages enumerated. The enumeration is
the bounded walk free_chain_pages uses (the head's declared
total length, stopping at the first non-overflow page).

The retained direction is almost always a no-op, by
monotonicity: a version's collectability — creator aborted
(a permanent outcome), successor or deleter committed at or
below the horizon — can only ever turn true, because the
horizon (the oldest live snapshot, or the current commit
sequence) never moves backwards and finished outcomes never
change. So a chain whose owner is retained now was retained
at every earlier evaluation too, and its figure is already
0; the head check below just avoids re-walking retained
chains on every round, and repairs the figure in the one
case the invariant could be broken from outside this code —
a snapshot loaded at open whose figures predate it. C++
`refresh_chain_garbage`. -/
private def refreshChainGarbage (db : VacuumDb) (head : PageId)
    (collectable : Bool) : IO (Result Nat) := do
  if head == kNoPage then return .ok 0
  if !collectable then
    match ← db.fsm.entry head with
    | some entry => if entry.garbageBytes == 0 then return .ok 0
    | none => pure ()
  match ← enumerateChain db head with
  | .error e => return .error e
  | .ok pages =>
    let garbage : UInt16 := if collectable then kPageSize.toUInt16 else 0
    for id in pages do
      db.fsm.setGarbageBytes id garbage
    return .ok pages.size

/-- Evaluates one leaf without collecting anything: walks
its version groups against the round's horizon, refreshes
the chain figures of every version the walk decided about
(05 section 3 — vacuum evaluating a version is the refresh's
only trigger), and returns the leaf's AGGREGATE garbage for
candidate ranking (05 section 6): the in-leaf figure plus,
for each collectable chain, its aggregate — chain length ×
4096, which is exactly the sum of its pages' refreshed
figures. A leaf the walk finds is not a leaf (its FSM entry
went stale under the round) evaluates to 0. C++
`evaluate_leaf`. -/
private def evaluateLeaf (db : VacuumDb) (leafId : PageId)
    (horizon : UInt64) : IO (Result UInt64) := do
  match ← db.pool.fetch leafId .read with
  | .error e => return .error e
  | .ok guard =>
    let image ← imageOf guard
    guard.release
    if TreePage.type image != .leaf then return .ok 0
    let mut walk ← walkLeaf db image horizon
    let mut aggregate := walk.garbageBytes
    -- Spill batches (05 section 4, class 5): the analysis
    -- refreshes each batch's page figures (4096 per page
    -- once every record in the batch is collectable, else
    -- 0), disposes of the group's key chain, and contributes
    -- the fully collectable batches' pages to the aggregate
    -- — a batch is a candidate through its referencing
    -- leaf, ranked by batch length × 4096 (05 section 6).
    for group in walk.groups do
      if group.versionChainHead == 0 then continue
      match ← analyseGroupBatches db walk group horizon none with
      | .error e => return .error e
      | .ok (walk', plan, _) =>
        walk := walk'
        aggregate := aggregate +
          plan.fullyCollectablePages * kPageSize.toUInt64
    for head in walk.valueChains do
      match ← refreshChainGarbage db head true with
      | .error e => return .error e
      | .ok n => aggregate := aggregate + n.toUInt64 * kPageSize.toUInt64
    for head in walk.keyChains do
      match ← refreshChainGarbage db head true with
      | .error e => return .error e
      | .ok n => aggregate := aggregate + n.toUInt64 * kPageSize.toUInt64
    for head in walk.retainedChains do
      match ← refreshChainGarbage db head false with
      | .error e => return .error e
      | .ok _ => pure ()
    return .ok aggregate

/-- Collects the garbage versions of one leaf and rewrites
the page in place with the survivors compacted, logged as a
PageRewrite (03 section 2.6). Returns true when a rewrite
happened. The rewrite spends one page of the round's quantum
at the moment it is decided (a leaf with nothing collectable
costs no quantum, only the evaluation); chain pages freed
afterwards spend their own. The decisions are walk_leaf's,
shared with the round's evaluation pass. C++
`collect_leaf`. -/
private def collectLeaf (db : VacuumDb) (round : IO.Ref RoundState)
    (leafId : PageId) : IO (Result Bool) := do
  let horizon := (← round.get).horizon
  match ← db.pool.fetch leafId .write with
  | .error e => return .error e
  | .ok guard =>
    let before ← imageOf guard
    if TreePage.type before != .leaf || TreePage.cellCount before == 0 then
      guard.release
      return .ok false
    -- Survivor cells are kept as write-form data over the
    -- walked image (which outlives the rebuild below);
    -- collected versions contribute their value chain heads,
    -- and a fully collected group its key chain head, to the
    -- post-rewrite freeing lists. A leaf whose only garbage
    -- is aborted deleter marks still rewrites: clearing the
    -- marks is physical work the pass owes the outcome drop.
    let mut walk ← walkLeaf db before horizon
    -- The batch analysis for every group with a spill tail
    -- (05 section 4, class 5): it refreshes the batch
    -- figures, disposes of the groups' key chains, flags any
    -- aborted traces the round cannot retire (the outcome
    -- drop reads the flag at round end), and plans the batch
    -- work — whole-batch releases, severing, promotion.
    let mut plans : Array BatchPlan := #[]
    let mut batchWork := false
    for group in walk.groups do
      if group.versionChainHead == 0 then
        plans := plans.push {}
        continue
      match ← analyseGroupBatches db walk group horizon
          (some (← round.get).abortedAtStart) with
      | .error e =>
        guard.release
        return .error e
      | .ok (walk', plan, leftover) =>
        walk := walk'
        if leftover then
          round.modify (fun st => { st with batchAbortedLeftovers := true })
        batchWork := batchWork || plan.hasWork
        plans := plans.push plan
    if walk.collected == 0 && walk.marksCleared == 0 && !batchWork then
      guard.release
      return .ok false
    -- The rewrite is the round's unit of work: it spends one
    -- page of quantum here, at the decision point, so
    -- callers that merely evaluate leaves (the discovery
    -- sweep) never pay for pages they do not touch. A
    -- spent-out budget discards the evaluation — the next
    -- round re-derives it — and marks the round cut short:
    -- this leaf's garbage was found but not collected, so
    -- the pass is not complete even if this leaf happens to
    -- be the last one the caller's loop visits.
    if !(← spendPage db round) then
      round.modify (fun st => { st with cutShort := true })
      guard.release
      return .ok false
    -- Promotion copies first (05 section 4.2's order begins
    -- with the leaf rewrite, but a copy the leaf is about to
    -- name must be published before the rewrite names it —
    -- the chain-staging rule): each plan whose promotion
    -- leaves older records behind writes its copy batch now,
    -- through the round's sink (tx-0 PageImages), and learns
    -- the head the leaf's tail will carry.
    let sink := mkVacuumSink db
    let chains := db.chains
    for gi in [0:plans.size] do
      let plan := plans[gi]!
      if !plan.copyNeeded then continue
      let written ← chains.writeBatch sink.pageCreated plan.copyRecords
        plan.copyPrev
      match written.result with
      | .error e =>
        if let some copyHead := written.headOut then
          let _ ← chains.freeChain copyHead
        guard.release
        return .error e
      | .ok copyHead =>
        plans := plans.set! gi { plan with finalTailLink := copyHead }
    -- Does the leaf itself change? In-leaf collection or
    -- mark clearing, a promotion (a new cell arrives), or a
    -- tail link that moves (every batch released: the link
    -- zeroes; a promotion: the link names the copy). A round
    -- whose only batch work is severing leaves the leaf
    -- untouched.
    let mut leafChanges := walk.collected > 0 || walk.marksCleared > 0
    for gi in [0:walk.groups.size] do
      if plans[gi]!.promote ||
          plans[gi]!.finalTailLink != walk.groups[gi]!.versionChainHead then
        leafChanges := true
    -- The survivor image: same header facts (high key — whose
    -- chain the page keeps referencing — and right link), the
    -- surviving cells compacted in slot order. A subset of a
    -- page that fit always fits. Each group's batch link is
    -- written onto its LAST surviving cell (the group's
    -- oldest cell carries it, 01 section 3.4 — collection
    -- may have removed the cell that carried it in), and a
    -- promotion group's promoted cell takes the group's
    -- place.
    let mut fresh : PageImage := zeroPage
    if leafChanges then
      fresh := TreePage.init .leaf 0 (TreePage.highKeyDescriptor before)
      fresh := TreePage.setRightLink fresh (TreePage.rightLink before)
      for gi in [0:walk.groups.size] do
        let group := walk.groups[gi]!
        let plan := plans[gi]!
        for i in [group.survivorBegin:group.survivorEnd] do
          let mut data := walk.survivors[i]!
          data := { data with
            versionChainHead :=
              if i + 1 == group.survivorEnd then plan.finalTailLink
              else 0 }
          match TreePage.insertLeafCell fresh
              (TreePage.cellCount fresh) data with
          | some img => fresh := img
          | none =>
            guard.release
            return .error { error := .corrupt }
        if plan.promote then
          let data : TreePage.LeafCellData :=
            { key := group.keyStored, value := plan.promoted.value.stored,
              keyLength := group.keyLength,
              valueLength := plan.promoted.value.totalLength,
              keyChainHead := group.keyChainHead,
              valueChainHead := plan.promoted.value.chainHead,
              creator := plan.promoted.creator,
              deleter := plan.promoted.deleter,
              versionChainHead := plan.finalTailLink }
          match TreePage.insertLeafCell fresh
              (TreePage.cellCount fresh) data with
          | some img => fresh := img
          | none =>
            guard.release
            return .error { error := .corrupt }
    if leafChanges then
      -- Log, then install (03 section 2.6): an FPI of the
      -- before-image first when the page's stamp predates the
      -- last completed checkpoint (03 section 3.1 — a rewrite
      -- is a whole-page change, so the FPI is what lets
      -- recovery place the page before applying the
      -- post-image), then the PageRewrite itself, a tx-0
      -- record carrying the complete post-image. The rewrite
      -- is atomic per page: recovery either replays it whole
      -- or not at all.
      if TreePage.pageLsnOf before < (← db.lastCheckpointEndLsn) then
        let image : LogRecord :=
          { type := .pageImage, pageId := leafId, pageImage := before }
        match ← db.appendLogRecord image with
        | .error e =>
          guard.release
          return .error e
        | .ok published =>
          db.pool.notePageRecord leafId published
          -- The epoch FPI memory (Stage 8), as in the
          -- transaction sink.
          db.pool.noteEpochFpi leafId published
      let rewrite : LogRecord :=
        { type := .pageRewrite, pageId := leafId, pageImage := fresh }
      match ← db.appendLogRecord rewrite with
      | .error e =>
        guard.release
        return .error e
      | .ok appended =>
        guard.setBytes fresh
        guard.setBytes (TreePage.setPageLsn fresh appended)
        guard.markDirty
        db.pool.notePageRecord leafId appended
        -- Publish the recomputed FSM entry for the rewritten
        -- page (05 section 3's recompute rule, via
        -- note_tree_page).
        db.noteTreePage leafId (← imageOf guard)
        round.modify (fun st =>
          { st with result :=
            { st.result with pagesTouched := st.result.pagesTouched + 1 } })
    let mut batchRecordsRemoved : UInt64 := 0
    for plan in plans do
      batchRecordsRemoved := batchRecordsRemoved + plan.recordsRemoved
    round.modify (fun st =>
      { st with result :=
        { st.result with
          versionsReclaimed :=
            st.result.versionsReclaimed + walk.collected +
              batchRecordsRemoved } })
    -- The leaf's references are settled; the guard is
    -- released before the batch work below walks other pages
    -- through the pool, as with the chain freeing at this
    -- function's end (holding the leaf's write latch across
    -- it would only widen the latch footprint).
    guard.release
    -- Severing (05 section 4.2): exactly one logged act after
    -- the leaf rewrite per group that released batches below
    -- a retained one — a tx-0 PageRewrite of the oldest
    -- retained batch's first page, identical to its current
    -- image except the previous-batch field, now 0. No FPI
    -- precedes it (06 section 5.1: a PageRewrite is a
    -- post-image) and no FSM action follows it (05 section
    -- 3): the retained batch's entry does not change.
    for plan in plans do
      if plan.severTarget == 0 then continue
      match ← db.pool.fetch plan.severTarget .write with
      | .error e => return .error e
      | .ok severGuard =>
        let severImage ← imageOf severGuard
        let severImage := OverflowPage.setPreviousBatchHead severImage 0
        severGuard.setBytes severImage
        let sever : LogRecord :=
          { type := .pageRewrite, pageId := plan.severTarget,
            pageImage := severImage }
        match ← db.appendLogRecord sever with
        | .error e =>
          severGuard.release
          return .error e
        | .ok appended =>
          severGuard.setBytes
            (OverflowPage.setPageLsn severImage appended)
          severGuard.markDirty
          db.pool.notePageRecord plan.severTarget appended
          severGuard.release
    -- Only now — the rewrites that dropped the references
    -- are logged — are the chains freed (06 section 5.4):
    -- the collected versions' value chains, the fully
    -- collected groups' key chains, and the value chains of
    -- the records the released batches held.
    for head in walk.valueChains do
      match ← freeChainPages db round head with
      | .error e => return .error e
      | .ok () => pure ()
    for head in walk.keyChains do
      match ← freeChainPages db round head with
      | .error e => return .error e
      | .ok () => pure ()
    for plan in plans do
      for head in plan.releaseValueChains do
        match ← freeChainPages db round head with
        | .error e => return .error e
        | .ok () => pure ()
    -- Last, the released batch pages are marked Quarantined
    -- (05 sections 4.2 and 5.3) — never Free: a reader may be
    -- streaming a batch at this moment, holding only an
    -- operation ticket, so the pages pass through the
    -- operation-epoch quarantine with the ticket count at
    -- severing as their release point. Marking spends quantum
    -- page by page and may stop between pages; an unmarked
    -- page is a leak the open-time rebuild recovers, never a
    -- corruption.
    let releaseAfter ← db.treeDb.opTicketsIssued
    -- The outcome-drop deferrals for the batches released
    -- above, registered BEFORE the marking loop and
    -- unconditionally: the severing is already logged, so
    -- the batches are unlinked whether or not the quantum
    -- funds every page's marking, and a reader streaming one
    -- under its ticket is owed the outcome's survival until
    -- the epoch passes this same release point.
    for plan in plans do
      for id in plan.releasedAbortedIds do
        db.deferAbortedOutcomeDrop id releaseAfter
    let mut marking := true
    for plan in plans do
      if !marking then break
      for id in plan.releasePages do
        if !(← spendPage db round) then
          marking := false
          break
        db.treeDb.notePageQuarantined id releaseAfter
    return .ok true

/-- True when the leaf is physically empty (no cells at all)
under a fresh read latch — the unlink precondition of 05
section 5.4, checked after the collection pass has had its
chance to make an Empty-state leaf physically empty. C++
`leaf_is_empty`. -/
private def leafIsEmpty (db : VacuumDb) (leafId : PageId) :
    IO (Result Bool) := do
  match ← db.pool.fetch leafId .read with
  | .error e => return .error e
  | .ok guard =>
    let image ← imageOf guard
    guard.release
    return .ok (TreePage.type image == .leaf &&
      TreePage.cellCount image == 0)

-- ------------------------------------------------------------------
-- One bounded round (05 section 5.3)
-- ------------------------------------------------------------------

/-- One bounded vacuum round (C++ `run_vacuum_round`):
release passed quarantines, evaluate every leaf (refreshing
its versions' overflow-chain garbage figures per 05 section
3 and ranking leaves by their aggregate garbage — in-leaf
plus collectable chains), collect Empty-state leaves
(rewrite, then unlink), then rewrite the garbage-heaviest
leaves whose garbage share crosses the configured threshold,
until the work quantum (config vacuum.max_pages pages and
vacuum.max_ms milliseconds) or the scheduler's stop flag
ends it. The horizon is read once, at round start, so every
decision in the round is made against the same
oldest-live-snapshot. An error aborts the round; work
already logged stays logged (each page's rewrite is atomic
via its PageRewrite record), so a failed round is safe to
retry. `trigger` names what summoned the round (interval,
garbage-share, delete-count, manual) for the start line of
00 section 5.3; direct callers (tests, maintenance entry
points) pass "manual". -/
def runVacuumRound (db : VacuumDb) (trigger : String := "manual") :
    IO (Result VacuumRoundResult) := do
  let cfg := db.config
  let started ← IO.monoMsNow
  -- The start line of 00 section 5.3, symmetric with the
  -- checkpoint task's: every round names its trigger
  -- (interval, garbage-share, delete-count, or manual),
  -- whether or not it finds work; the summary line below
  -- still only follows a round that did work.
  db.textLog.info "vacuum" ("start (trigger=" ++ trigger ++ ")")
  -- The aborted-outcome eligibility set for the round-end
  -- drop, snapshotted before any phase runs: only outcomes
  -- already published NOW can be retired by this round's
  -- pass, because the pass is guaranteed to walk every leaf
  -- after this point — an outcome published mid-pass may
  -- name versions on leaves the pass already walked.
  let abortedAtStart ← db.abortedTxIds
  let horizon ← db.oldestActiveSnapshot
  let round ← IO.mkRef
    { horizon := horizon
      deadlineMs := started + cfg.vacuum_max_ms.toNat
      pagesLeft := cfg.vacuum_max_pages
      abortedAtStart := abortedAtStart : RoundState }
  -- Quarantine release first: pages unlinked by earlier
  -- rounds whose epoch has passed rejoin the free set before
  -- any candidate is judged (their entries carry no garbage,
  -- so this is bookkeeping, charged to no quantum).
  let released ← db.releaseQuarantinedPages
  round.modify (fun st =>
    { st with result := { st.result with quarantinedReleased := released } })
  -- The deferred chain frees of 06 section 5.3 are pumped
  -- at the same point (their pages likewise carry no
  -- garbage once freed; the count is not tallied — the
  -- chains were never this round's work).
  let _ ← db.releaseDeferredChainFrees
  -- Phase 0 — evaluation and the overflow refresh (05
  -- section 3). An overflow page's garbage figure is not
  -- image-derived: it follows its referencing version's
  -- collectability, and vacuum evaluating the version is the
  -- refresh's only trigger. So before any candidate is
  -- chosen, the round evaluates every in-tree leaf against
  -- its horizon — refreshing the chain figures of the
  -- versions it finds collectable (the full page size per
  -- chain page) and of the ones it retains (zero) — and
  -- records each leaf's aggregate garbage for the ranking
  -- below. Evaluation is bookkeeping, not collection work:
  -- it is bounded by the round's time budget and the stop
  -- flag, never by the page quantum, so a round whose
  -- quantum is already spoken for still leaves exact figures
  -- behind — the totals the garbage-ratio trigger reads (05
  -- section 6) and the next round's candidates both depend
  -- on them. A leaf the pass does not reach (the deadline
  -- intervened) simply keeps its stale figures, the delay 05
  -- section 3 explicitly accepts.
  let mut aggregateGarbage : Array (PageId × UInt64) := #[]
  let pre ← db.fsm.entries
  for idx in [0:pre.size] do
    if !(← timeLeft db round) then break
    let entry := pre[idx]!
    if entry.kind != .treeLeaf then continue
    if entry.state != .inTree && entry.state != .empty then continue
    match ← evaluateLeaf db idx.toUInt64 horizon with
    | .error e => return .error e
    | .ok aggregate =>
      if aggregate > 0 then
        aggregateGarbage := aggregateGarbage.push (idx.toUInt64, aggregate)
  -- The candidate set is a snapshot of the FSM: Empty-state
  -- leaves first (05 section 5.3 — an unlinked leaf stops
  -- costing descent and scan work at all), then garbage
  -- leaves by aggregate garbage, heaviest first — the leaf's
  -- own garbage plus its collectable chains' (05 section 6:
  -- a chain is a candidate through its referencing leaf,
  -- ranked by its aggregate). Entries can go stale under the
  -- round (a foreground split rewrites the figures; a page
  -- can even change role), so every step re-derives its
  -- decisions from the latched page image and the round's
  -- horizon — the snapshot only chooses WHERE to look, never
  -- WHAT is collectable.
  let mut emptyCandidates : Array PageId := #[]
  let mut garbageCandidates : Array (PageId × UInt64) := #[]
  let snapshot ← db.fsm.entries
  let entriesSize := snapshot.size
  let pageBytes : UInt64 := kPageSize.toUInt64
  for idx in [0:entriesSize] do
    let entry := snapshot[idx]!
    if entry.kind != .treeLeaf then continue
    if entry.state == .empty then
      emptyCandidates := emptyCandidates.push idx.toUInt64
    else if entry.state == .inTree &&
        cfg.vacuum_dead_percent_threshold > 0 then
        -- The per-page candidacy rule: the page's garbage
        -- share of its used bytes (page size minus free
        -- bytes) crosses the configured percent — with the
        -- garbage taken as the leaf's aggregate, so a leaf
        -- whose garbage is mostly overflow chain is a
        -- candidate on the chain's footprint, not just its
        -- in-leaf bytes. A leaf phase 0 did not reach falls
        -- back to its FSM entry's figure, the pre-refresh
        -- behaviour.
        let aggregate :=
          match aggregateGarbage.find? (fun p => p.1 == idx.toUInt64) with
          | some p => p.2
          | none => entry.garbageBytes.toUInt64
        if aggregate == 0 then continue
        let used : UInt64 :=
          if pageBytes > entry.freeBytes.toUInt64 then
            pageBytes - entry.freeBytes.toUInt64
          else 1
        if aggregate * 100 >= used * cfg.vacuum_dead_percent_threshold then
          garbageCandidates :=
            garbageCandidates.push (idx.toUInt64, aggregate)
  let sortedCandidates := garbageCandidates.qsort
    (fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1))
  let sink := mkVacuumSink db
  let tree := db.tree
  -- Leaves already handled this round (a leaf is evaluated
  -- at most once per round, whichever phase reaches it
  -- first).
  let mut processed : Array Bool := Array.replicate entriesSize false
  -- The unlink step, shared by every phase: the leaf must be
  -- physically empty under a fresh latch; the splice itself
  -- spends one page of quantum. On success the nested top
  -- action is closed with the dummy CLR of 03 section 2.6 —
  -- exactly as the abort and recovery paths close theirs —
  -- the leaf's page is quarantined with the operation epoch
  -- at the splice as its release point, and the chains the
  -- erased separator and the leaf's high key referenced are
  -- freed (reference removal first, 06 section 5.4). C++
  -- `try_unlink`.
  let tryUnlink : PageId → IO (Result Unit) := fun id => do
    match ← leafIsEmpty db id with
    | .error e => return .error e
    | .ok false => return .ok ()  -- refilled, or never emptied
    | .ok true =>
      if !(← spendPage db round) then return .ok ()
      match ← tree.unlinkEmptyLeaf id sink with
      | .error e => return .error e
      | .ok unlinked =>
        if !unlinked.unlinked then return .ok ()
        round.modify (fun st =>
          { st with result :=
            { st.result with pagesTouched := st.result.pagesTouched + 1 } })
        let dummy : LogRecord := { type := .clr, pageId := 0 }
        match ← db.appendLogRecord dummy with
        | .error e => return .error e
        | .ok _ =>
          db.treeDb.notePageQuarantined id (← db.treeDb.opTicketsIssued)
          match ← freeChainPages db round unlinked.separatorChainHead with
          | .error e => return .error e
          | .ok () =>
            freeChainPages db round unlinked.highKeyChainHead
  -- Phase 1 — Empty-state leaves first (05 section 6): an
  -- Empty leaf can still physically hold its collectable
  -- tombstone, so collection runs before the unlink check.
  for id in emptyCandidates do
    if !(← budgetLeft db round) then
      round.modify (fun st => { st with cutShort := true })
      break
    processed := processed.set! id.toNat true
    match ← collectLeaf db round id with
    | .error e => return .error e
    | .ok _ => pure ()
    if !(← budgetLeft db round) then
      round.modify (fun st => { st with cutShort := true })
      break
    match ← tryUnlink id with
    | .error e => return .error e
    | .ok () => pure ()
  -- Phase 2 — garbage leaves, heaviest first (05 section 6).
  -- A rewrite that leaves the leaf physically empty unlinks
  -- it in the same round (05 section 5.2: a leaf whose last
  -- live entry vacuum collected proceeds to stage 2).
  for candidate in sortedCandidates do
    if !(← budgetLeft db round) then
      round.modify (fun st => { st with cutShort := true })
      break
    if processed[candidate.1.toNat]! then continue
    processed := processed.set! candidate.1.toNat true
    match ← collectLeaf db round candidate.1 with
    | .error e => return .error e
    | .ok false => pure ()
    | .ok true =>
      if !(← budgetLeft db round) then
        round.modify (fun st => { st with cutShort := true })
        break
      match ← tryUnlink candidate.1 with
      | .error e => return .error e
      | .ok () => pure ()
  -- Phase 3 — the discovery sweep. An FSM entry is
  -- recomputed only when its page is dirtied (05 section 3),
  -- so a version that became collectable when its successor's
  -- transaction COMMITTED — after the leaf was last dirtied —
  -- is invisible in the figures: the entry still shows the
  -- successor as active and the garbage as zero. The design
  -- anticipates exactly this lag (05 section 3: a stale
  -- figure "can delay a chain's collection to the round that
  -- examines its leaf"), so a round with quantum left
  -- examines the remaining in-tree leaves in PageID order and
  -- lets collect_leaf re-derive every decision from the
  -- latched image and the CURRENT status table. The sweep is
  -- what collects committed tombstones in-session (the
  -- delete-pressure trigger of 05 section 6 exists to summon
  -- rounds for them), and it costs no quantum for leaves with
  -- nothing to collect.
  for idx in [0:entriesSize] do
    if !(← budgetLeft db round) then
      round.modify (fun st => { st with cutShort := true })
      break
    if processed[idx]! then continue
    let entry := snapshot[idx]!
    if entry.kind != .treeLeaf || entry.state != .inTree then continue
    processed := processed.set! idx true
    match ← collectLeaf db round idx.toUInt64 with
    | .error e => return .error e
    | .ok false => pure ()
    | .ok true =>
      if !(← budgetLeft db round) then
        round.modify (fun st => { st with cutShort := true })
        break
      match ← tryUnlink idx.toUInt64 with
      | .error e => return .error e
      | .ok () => pure ()
  -- The round ends: the delete-count trigger's baseline
  -- moves to the current counter (05 section 6 — the arm
  -- measures deletes since vacuum last ran), and the status
  -- table drops the finished outcomes at or below the round's
  -- horizon (01 section 4.3, rule 3), which is what bounds
  -- the table's growth over a long-lived database. The
  -- aborted arm of the drop is gated on this round having
  -- run a COMPLETE pass — no phase cut short, and no aborted
  -- trace left behind in a retained spill batch (05 section
  -- 4.1's whole-batch rule can defer one past the pass) —
  -- and on the eligibility set snapshotted at round start:
  -- the pass is what physically retired those outcomes'
  -- versions and deleter marks. Outcomes named by batches
  -- this round (or an earlier one) RELEASED are gated inside
  -- the drop itself, on the release points the severing
  -- registered: they drop on the first later round whose
  -- epoch has passed them (see
  -- DbInner::drop_status_outcomes_below).
  db.setVacuumDeleteBaseline (← db.committedDeleteCount)
  let final ← round.get
  db.dropStatusOutcomesBelow horizon abortedAtStart
    (!final.cutShort && !final.batchAbortedLeftovers)
  if final.result.didWork then
    let durationMs := (← IO.monoMsNow) - started
    db.textLog.info "vacuum"
      (s!"done versions_reclaimed={final.result.versionsReclaimed} " ++
       s!"pages_touched={final.result.pagesTouched} " ++
       s!"duration_ms={durationMs}")
  return .ok final.result

-- ------------------------------------------------------------------
-- Scheduler registration (05 section 6, 00 section 6.1)
-- ------------------------------------------------------------------

/-- Replaces the scheduler's placeholder "vacuum"
registration with the real task (05 section 6): same name,
interval from config.vacuum_interval_seconds, priority 0,
WAL-dependent, the garbage-share / delete-count workload
predicate, and a body that runs one bounded round. Called by
DbInner's open paths right after start_scheduler(). C++
`register_vacuum_task`. -/
def registerVacuumTask (db : VacuumDb) : IO Unit := do
  let cfg := db.config
  let deadPercent := cfg.vacuum_dead_percent_threshold
  let deleteThreshold := cfg.vacuum_delete_threshold
  -- The workload trigger of 05 section 6, evaluated by the
  -- scheduler on every wakeup: either arm suffices. The
  -- garbage arm compares the FSM's total garbage against the
  -- database's page bytes at the configured percent; the
  -- delete arm compares committed deletes against the
  -- baseline the last round left. A threshold of 0 disables
  -- its arm. The predicate only reads atomics and the FSM's
  -- own locked total, so it is cheap and safe under the
  -- scheduler's evaluation lock.
  let workloadDue : IO Bool := do
    if deadPercent > 0 then
      let totalBytes := (← db.pageCount) * kPageSize.toUInt64
      if totalBytes > 0 &&
          (← db.fsm.totalGarbageBytes) * 100 >=
            totalBytes * deadPercent then
        return true
    if deleteThreshold > 0 &&
        (← db.committedDeleteCount) - (← db.vacuumDeleteBaseline) >=
          deleteThreshold then
      return true
    return false
  let spec : TaskSpec :=
    { name := "vacuum"
      intervalMs := (cfg.vacuum_interval_seconds * 1000).toNat
      priority := 0  -- before checkpoint (00 section 6.1)
      walDependent := true
      -- The workload arm is registered only when at least
      -- one of its thresholds is enabled — the checkpoint
      -- task's rule in start_scheduler — so a configuration
      -- that disables every trigger leaves the task unable
      -- to fire and the scheduler threadless.
      workloadDue :=
        if deadPercent == 0 && deleteThreshold == 0 then none
        else some workloadDue
      run := fun trigger => do
        -- The trigger name the round's start line carries
        -- (00 section 5.3): the scheduler's TaskTrigger
        -- distinguishes interval / workload / requested; for
        -- a workload run the specific arm is re-evaluated
        -- here — the predicate's own terms, garbage share
        -- first — so the line names the arm that actually
        -- fired (a tie or a just-cleared predicate degrades
        -- to the other arm, never to a wrong claim of manual
        -- or interval).
        let mut triggerName := "manual"
        match trigger with
        | .interval => triggerName := "interval"
        | .requested => pure ()
        | .workload =>
          let totalBytes := (← db.pageCount) * kPageSize.toUInt64
          let garbageDue :=
            deadPercent > 0 && totalBytes > 0 &&
              (← db.fsm.totalGarbageBytes) * 100 >=
                totalBytes * deadPercent
          let deletesDue :=
            deleteThreshold > 0 &&
              (← db.committedDeleteCount) -
                  (← db.vacuumDeleteBaseline) >= deleteThreshold
          triggerName :=
            if garbageDue then "garbage-share"
            else if deletesDue then "delete-count"
            else "garbage-share"
        match ← runVacuumRound db triggerName with
        | .error e => return .error e
        | .ok result =>
          return .ok (if result.didWork then .didWork else .idle) }
  db.scheduler.registerTask spec

end JomoDB
