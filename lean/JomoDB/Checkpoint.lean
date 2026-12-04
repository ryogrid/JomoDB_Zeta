-- The checkpoint writer (design-mvcc/03 section 4, component
-- map in 00-overview.md section 2): runs the checkpoint
-- protocol — Begin record, ATT/DPT snapshot, snapshot-page
-- flush, End record, meta publish, log truncation — in its two
-- forms:
--
--   kFuzzy — the runtime checkpoint: transactions keep running
--     throughout; the snapshots describe the state at the Begin
--     record and recovery re-examines everything after it
--     against them (04 section 4.1), so nothing needs to stop.
--   kSharp — the degenerate case for quiesced call sites
--     (creation, recovery end, shutdown): flush everything
--     first, so the snapshots the protocol then takes are empty
--     and the redo point is the EndCheckpoint's own LSN.
--
-- Step 4 carries the free space map (05-vacuum-and-fsm.md
-- section 7): before the End record, the writer appends the
-- FSM's entry array as chunked FsmSnapshot records (03 section
-- 2.6) and the meta page publish names the chunk set's first
-- LSN, so an open can reload the map instead of rebuilding it
-- from scratch — the reachability correction runs either way
-- and bounds the damage a stale or torn snapshot can do to a
-- wasted walk.
--
-- The caller serialises checkpoints of one instance against
-- each other (DbInner's checkpoint mutex): the protocol's steps
-- assume one run at a time.
--
-- This file is a step-for-step port of src/wal/checkpoint.cpp;
-- the steps in `runSteps` are numbered as the design numbers
-- them. The C++ runs over `DbInner&`; here it runs over a
-- `CheckpointDb`, the DbInner slice the protocol touches, in
-- the injected-interface style of `ChainDb` / `TreeDb`: the
-- subsystems the port has already landed (buffer pool, disk
-- manager, log manager, FSM, text log) are carried as values,
-- and the operations that are DbInner's own — the appends that
-- maintain the ATT under the append mutex, the ATT snapshot,
-- the root / page-count reads, the scheduler stop flag, the
-- FPI note and the meta publish — are injected as functions,
-- to be supplied by the Phase 9 DbInner assembly.

import JomoDB.Api
import JomoDB.Page
import JomoDB.DiskManager
import JomoDB.BufferPool
import JomoDB.MetaPage
import JomoDB.FreeSpaceMap
import JomoDB.TextLog
import JomoDB.LogRecord
import JomoDB.LogManager

namespace JomoDB

/-- The two forms of the checkpoint protocol (C++
`CheckpointMode`). -/
inductive CheckpointMode where
  /-- The runtime checkpoint: transactions keep running
  throughout. -/
  | fuzzy
  /-- The degenerate case for quiesced call sites (creation,
  recovery end, shutdown): flush everything first, so the
  snapshots are empty. -/
  | sharp
deriving DecidableEq, Repr, Inhabited

/-- What one checkpoint run established — returned for the
text log line and for tests that pin the truncation behaviour
(C++ `CheckpointOutcome`). -/
structure CheckpointOutcome where
  /-- The BeginCheckpoint record. -/
  beginLsn : Lsn := 0
  /-- The EndCheckpoint record. -/
  endLsn : Lsn := 0
  /-- The redo point it certifies. -/
  redoStartLsn : Lsn := 0
  /-- The log start after truncation. -/
  logStartLsn : Lsn := 0
  /-- First FsmSnapshot chunk (0: none). -/
  fsmSnapshotLsn : Lsn := 0
  /-- Transactions in the snapshot. -/
  attEntries : Nat := 0
  /-- Dirty pages in the snapshot. -/
  dptPages : Nat := 0
  /-- A fuzzy run abandoned under 00 section 6.4: the
  scheduler's stop flag was seen before the End record was
  appended, so the run stopped cleanly — no End record, no
  meta publish, no truncation; the durable Begin stands alone,
  which analysis already tolerates. Only `beginLsn` is
  meaningful in an abandoned outcome. Sharp runs never abandon
  (creation / recovery end / shutdown must complete). -/
  abandoned : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- The DbInner slice the checkpoint protocol runs over (the
C++ `DbInner&` parameter of `run_checkpoint`), in the
injected-interface style of `ChainDb` / `TreeDb`. The ATT the
EndCheckpoint carries is `DbInner::att_snapshot`'s: one
`AttEntry` per transaction that has appended at least one
record and not yet its End record, sorted by transaction ID —
the entry type is the log codec's (`JomoDB/LogRecord.lean`),
exactly as in the C++, where `att_snapshot` returns the
codec's `AttEntry`. DbInner itself lands in Phase 9 and will
supply these fields from its own state. -/
structure CheckpointDb where
  /-- The buffer pool (the C++ `DbInner::pool` member). -/
  pool : BufferPool
  /-- The disk manager (the C++ `DbInner::disk` member). -/
  disk : DiskManager
  /-- The log manager (the C++ `DbInner::log` member). -/
  log : LogManager
  /-- The free space map (the C++ `DbInner::fsm()`). -/
  fsm : FreeSpaceMap
  /-- The text logger (the C++ `DbInner::text_log()`). -/
  textLog : TextLog
  /-- `DbInner::append_log_record`: encodes the record and
  appends it to the log, maintaining the in-memory ATT under
  the same mutex, so the table is always consistent with the
  log prefix; returns the record's LSN. -/
  appendLogRecord : LogRecord → IO (Result Lsn)
  /-- `DbInner::append_end_checkpoint`: like
  `appendLogRecord`, but when the record's DPT snapshot is
  empty its `redoStartLsn` is first set to the LSN the record
  itself lands at (03 section 4.2), inside the append's
  critical section so the value is exact. -/
  appendEndCheckpoint : LogRecord → IO (Result Lsn)
  /-- `DbInner::att_snapshot`: a snapshot of the in-memory
  active transaction table, sorted by transaction ID. -/
  attSnapshot : IO (Array AttEntry)
  /-- `DbInner::root_page_id`: the in-memory root PageID. -/
  rootPageId : IO PageId
  /-- `DbInner::page_count`: the meta page's page count. -/
  pageCount : IO UInt64
  /-- `DbInner::scheduler().stop_requested()`: the background
  scheduler's stop flag, polled between steps by fuzzy runs
  only (00 section 6.4). -/
  stopRequested : IO Bool
  /-- `DbInner::note_checkpoint_end`: advances the FPI
  reference point (03 section 3.1) to a completed checkpoint's
  End LSN. -/
  noteCheckpointEnd : Lsn → IO Unit
  /-- `DbInner::publish_checkpoint_meta`: publishes the meta
  page for a completed checkpoint — last completed checkpoint
  (`endLsn`), redo start, the log start the truncation step
  is about to produce, and the `fsmSnapshotLsn` naming the
  FsmSnapshot chunk set this checkpoint emitted just before
  its EndCheckpoint (0 when it emitted none) — in one
  generation, fsynced before returning; the fsync is what
  licenses the unlinks that follow it (03 sections 4.1 step 5
  and 6.3). -/
  publishCheckpointMeta : Lsn → Lsn → Lsn → Lsn → IO (Result Unit)

-- ------------------------------------------------------------------
-- The protocol (checkpoint.cpp)
-- ------------------------------------------------------------------

/-- The step sequence runs in `ExceptT ErrorState IO`: the
C++ threads one `fail` lambda through every step — log the
error once at ERROR and return it — and `runCheckpoint`
below is that lambda's home. No step catches an error, so
the first failure aborts the run at the failing step, as in
the C++. -/
private abbrev Step (α : Type) := ExceptT ErrorState IO α

/-- Lifts a port-layer operation (an `IO (Result α)`, the
`std::expected` of the port) into the step sequence. -/
private def liftRes (a : IO (Result α)) : Step α :=
  ExceptT.mk a

/-- Lifts a plain IO action into the step sequence. -/
private def liftIO (a : IO α) : Step α :=
  ExceptT.mk (a.map Except.ok)

/-- The protocol's steps, numbered as 03 section 4.1 numbers
them. Returns the run's outcome; throws the failing step's
error. -/
private def runSteps (db : CheckpointDb) (mode : CheckpointMode)
    (trigger : String) : Step CheckpointOutcome := do
  if mode == .sharp then
    -- The degenerate case: with no transaction active and no
    -- appends in flight (the callers' precondition), flushing
    -- everything first makes the snapshots taken below
    -- truthfully empty. The protocol then runs unchanged —
    -- if the precondition were ever violated, the snapshots
    -- would simply describe reality and the checkpoint would
    -- still be a correct fuzzy one.
    liftRes db.pool.flushAll
    liftRes db.disk.syncDb
  -- Step 1 — Begin. Append the BeginCheckpoint record and
  -- flush the WAL through it; its LSN B is the point the
  -- snapshot describes and the point analysis will restart
  -- from.
  let begin : LogRecord := { type := .beginCheckpoint }
  let beginSize := (encodeLogRecord begin).size
  let B ← liftRes (db.appendLogRecord begin)
  liftRes (db.log.flushUpTo (B + beginSize.toUInt64))
  -- The abandonment rule of 00 section 6.4, for the FUZZY
  -- form only: between steps, a set scheduler stop flag ends
  -- the run cleanly — the FPI and page writes already done
  -- are ordinary WAL-protected writes, and a Begin with no
  -- End is a shape analysis already tolerates (a crash
  -- between the two records leaves exactly that). Once the
  -- End record is appended the run no longer polls: meta
  -- publish and truncation follow, short and bounded, as
  -- section 6.4 prescribes. Sharp runs (creation, recovery
  -- end, shutdown) never poll — shutdown's own checkpoint
  -- runs AFTER the stop flag is set and must complete.
  let mayAbandon := mode == .fuzzy
  let stopPoll : Step Bool :=
    if mayAbandon then liftIO db.stopRequested else return false
  let abandon : Step CheckpointOutcome := do
    liftIO (db.textLog.info "checkpoint"
      s!"abandoned (scheduler stop requested before the End \
        record; trigger={trigger})")
    return { beginLsn := B, abandoned := true }
  if ← stopPoll then return ← abandon
  -- Step 2 — Snapshot the ATT and the DPT, just after the
  -- Begin record. The ATT copy is taken under the append
  -- mutex DbInner maintains it with, so it is consistent with
  -- the log prefix at B (see `CheckpointDb.appendLogRecord`);
  -- the DPT copy under the buffer pool's mutex. Transactions
  -- and dirty pages that arrive after this moment are not in
  -- the snapshot and do not need to be: analysis re-examines
  -- every record from B forward against it.
  let att ← liftIO db.attSnapshot
  let dptPairs ← liftIO db.pool.snapshotDirtyPages
  let rootAtSnapshot ← liftIO db.rootPageId
  let pageCountAtSnapshot ← liftIO db.pageCount
  if ← stopPoll then return ← abandon
  -- Step 3 — Flush exactly the snapshot's dirty pages, then
  -- fsync the DB file. A page first dirtied after the
  -- snapshot is neither flushed here nor in the snapshot; its
  -- first record sits above B, so analysis accounts for it
  -- from the scan. A snapshot page whose write-back races
  -- this flush (an eviction in flight) keeps its snapshot
  -- recLSN in the EndCheckpoint, so redo replays its records
  -- from there regardless — the truncation bound computed
  -- below is what keeps that safe. Commits are not blocked by
  -- any of this: page write-back honours the WAL rule per
  -- page, as always, and the only WAL flush the protocol
  -- waits on is step 4's.
  liftRes (db.pool.flushPages (dptPairs.map Prod.fst))
  liftRes db.disk.syncDb
  if ← stopPoll then return ← abandon
  -- Step 4, first half — the FsmSnapshot chunks (03 section
  -- 2.6, 05 section 7): the FSM's entry array, split into
  -- chunks over contiguous PageID ranges from the first tree
  -- page, each appended as its own record immediately before
  -- the End record it belongs to. The first chunk's LSN
  -- names the set; step 5 publishes it in the meta page. The
  -- array is read now, at emission time: under a fuzzy
  -- checkpoint the FSM moves like the ATT does, and the
  -- open-time correction makes any staleness harmless — the
  -- snapshot is an optimisation, never a correctness input.
  -- Truncation accounting: the chunks are appended after
  -- this checkpoint's Begin record B, and the bound computed
  -- below never exceeds B, so the set always survives its
  -- own checkpoint's truncation. A later checkpoint
  -- truncates past the set only after its own meta publish —
  -- fsynced before any unlink — has named a newer snapshot;
  -- and even a stale name degrades to the rebuild, never to
  -- wrong data.
  --
  -- Skew note: the entry array is read HERE, at step 4,
  -- while the End record below carries step 2's root and
  -- page count. A page allocated between the two steps can
  -- therefore appear in the snapshot beyond the End record's
  -- page count (and a page freed in between can be missing).
  -- This is benign by construction: the meta publish names
  -- the chunk set beside the End record's own facts, the
  -- loader accepts a set covering at most the meta page's
  -- page count (03 section 2.6), and the open-time rebuild
  -- re-derives every entry from the reachable pages either
  -- way — the snapshot only ever saves the rebuild work, it
  -- never overrides it.
  let fsmEntries ← liftIO db.fsm.entries
  let fsmChunks := splitFsmSnapshot fsmEntries kFirstTreePageId
    (fsmSnapshotEntriesPerChunk db.log.segmentSize)
  let mut fsmSnapshotLsn : Lsn := 0
  for i in [0:fsmChunks.size] do
    if ← stopPoll then return ← abandon
    let chunkData := fsmChunks[i]!
    let chunk : LogRecord :=
      { type := .fsmSnapshot
        chunkIndex := i.toUInt32
        chunkCount := fsmChunks.size.toUInt32
        finalChunk := i + 1 == fsmChunks.size
        fsmFirstPageId := chunkData.firstPageId
        fsmEntries := chunkData.entries.map fun e =>
          { freeBytes := e.freeBytes
            garbageBytes := e.garbageBytes
            kind := e.kind.toByte
            state := e.state.toByte } }
    let chunkLsn ← liftRes (db.appendLogRecord chunk)
    if i == 0 then fsmSnapshotLsn := chunkLsn
  -- Step 4, second half — End. The EndCheckpoint carries the
  -- snapshot and the redo point — the minimum recLSN over
  -- the DPT, or, for an empty DPT, the EndCheckpoint's own
  -- LSN, which `appendEndCheckpoint` fills in atomically with
  -- the append. The WAL flush through the End record is the
  -- one point where the checkpoint waits on the log: the
  -- checkpoint is not complete until the certificate is
  -- durable — and that same flush is what makes the
  -- FsmSnapshot chunks above durable with it.
  let mut redoStart : Lsn := 0
  let mut dpt : Array DptEntry := #[]
  for (pageId, recLsn) in dptPairs do
    dpt := dpt.push { pageId := pageId, recLsn := recLsn }
    redoStart :=
      if redoStart == 0 then recLsn else min redoStart recLsn
  let «end» : LogRecord :=
    { type := .endCheckpoint
      beginCheckpointLsn := B
      redoStartLsn := redoStart  -- 0 when the DPT is empty
      rootPageId := rootAtSnapshot
      pageCount := pageCountAtSnapshot
      att := att
      dpt := dpt }
  let endSize := (encodeLogRecord «end»).size
  -- The last abandonment point (00 section 6.4): once the End
  -- record is appended, the run completes — meta publish and
  -- truncation are short and bounded — so nothing below this
  -- line polls the stop flag.
  if ← stopPoll then return ← abandon
  let E ← liftRes (db.appendEndCheckpoint «end»)
  if dpt.isEmpty then redoStart := E
  liftRes (db.log.flushUpTo (E + endSize.toUInt64))
  -- The checkpoint is complete: E is a durable certificate.
  -- Advance the FPI reference point (03 section 3.1) before
  -- publishing, exactly as the previous sharp implementation
  -- did.
  liftIO (db.noteCheckpointEnd E)
  -- The truncation bound of 03 section 5.1, from THIS
  -- checkpoint's snapshot: redo needs nothing below the redo
  -- point, undo of a snapshot transaction walks back to its
  -- first record, and analysis restarts at B itself.
  let mut bound := min redoStart B
  for entry in att do
    bound := min bound entry.firstLsn
  -- Step 5 — Publish the meta page with the new log start
  -- the truncation is about to produce (computed, not
  -- guessed: `LogManager.logStartForBound`). The publish's
  -- fsync is what licenses step 6's unlinks. A failure here
  -- aborts the checkpoint before any truncation; the
  -- EndCheckpoint above still stands for recovery (03
  -- section 4.1).
  let logStartCandidate ← liftIO (db.log.logStartForBound bound)
  liftRes (db.publishCheckpointMeta E redoStart logStartCandidate
    fsmSnapshotLsn)
  -- Step 6 — Truncate below the bound, and sync the
  -- directory (inside `truncateBelow`) so the unlinks
  -- themselves are durable. A crash mid-step is one of the
  -- cases 03 section 5.3 enumerates: the durable meta page
  -- already names the new log start, and segments below it
  -- that survive are simply never read.
  let newLogStart ← liftRes (db.log.truncateBelow bound)
  return { beginLsn := B
           endLsn := E
           redoStartLsn := redoStart
           logStartLsn := newLogStart
           fsmSnapshotLsn := fsmSnapshotLsn
           attEntries := att.size
           dptPages := dptPairs.size }

/-- Runs one checkpoint of `mode` over `db`, following 03
section 4.1 step by step (C++ `run_checkpoint`). `trigger`
names why it ran ("manual", "interval", "wal_threshold",
"sharp") and is only used for the text log's start line. On
an I/O error the checkpoint aborts at the failing step: the
sticky-error policy applies to WAL failures as everywhere, a
DB-file failure leaves the previous meta page and the
untruncated log in place, and no partial work endangers
recovery — at worst the next checkpoint retries from step 1.
Every failure exit reports to the text log once, at ERROR,
and returns the error. -/
def runCheckpoint (db : CheckpointDb) (mode : CheckpointMode)
    (trigger : String) : IO (Result CheckpointOutcome) := do
  let started ← IO.monoMsNow
  db.textLog.info "checkpoint" s!"start (trigger={trigger})"
  match ← (runSteps db mode trigger).run with
  | .error e =>
    -- The C++ `fail` lambda, at the one boundary every
    -- failure exit passes through.
    db.textLog.error "checkpoint"
      s!"failed (trigger={trigger}) error={errorName e.error}"
    return .error e
  | .ok outcome =>
    if !outcome.abandoned then
      let durationMs := (← IO.monoMsNow) - started
      db.textLog.info "checkpoint"
        s!"done att_entries={outcome.attEntries} \
          dpt_pages={outcome.dptPages} \
          fsm_snapshot_lsn={outcome.fsmSnapshotLsn} \
          redo_start_lsn={outcome.redoStartLsn} \
          wal_truncated_to={outcome.logStartLsn} \
          duration_ms={durationMs}"
    return .ok outcome

end JomoDB
