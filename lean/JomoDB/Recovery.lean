-- ARIES recovery (design-mvcc/04-aries-recovery.md), run inside
-- Db::open before the Db is returned. This file is a port of
-- src/recovery/recovery.cpp (the phase overview is recovery.hpp's,
-- summarised here):
--
--   analysis — one forward scan of the retained log, starting
--     from the newest usable EndCheckpoint (the one the meta page
--     names, or the newest the scan finds), building the active
--     transaction table (ATT) and the dirty page table (DPT) and
--     finding the end of the valid prefix (the torn tail after it
--     is ignored; new appends resume there). Pure: it reads
--     through a LogReader and changes nothing.
--   redo — repeats history from the DPT's minimum recLSN,
--     applying every Update/CLR/PageImage the pageLSN test
--     admits, repairing torn pages from PageImages (03 section
--     3.2). A torn page with no usable PageImage is
--     Error::Corrupt.
--   undo — reconstructs each loser record's key-level effect
--     by replaying its page's records (built over an undo-aware
--     range reaching back to the losers' first records, below
--     redo's start) from the oldest anchor — the pre-redo disk
--     image or a PageImage — then walks the losers' record
--     chains in globally descending undoNextLSN order, applying
--     the reconstructed before-images through the tree and
--     appending the CLRs those tree operations produce, then
--     Abort (when the transaction has none) and End for each
--     loser, and the missing End for each transaction that was
--     Committing.
--   finally a recovery-end checkpoint (DbInner::take_checkpoint)
--     makes the recovered state the new restart point.
--
-- A crash during recovery is harmless: undo's CLRs make every
-- partial undo resumable by the next open's identical pass
-- (04 section 7).
--
-- Two interpretation notes, where the design leaves the concrete
-- mechanism to the implementation (both from recovery.cpp):
--
--   * Undo is LOGICAL (key-level), not record inversion, and is
--     expressed in creator/deleter terms (design-mvcc/01
--     sections 5.3 and 8): a loser's cell-level effect is "it
--     created this version", "it marked this version deleted",
--     or "it overwrote its own version's value", and undo
--     applies the matching inverse through the tree. Instead of
--     inverting records in place, recovery first RECONSTRUCTS
--     each loser record's key-level effect from anchors (the
--     pre-redo disk image and every PageImage are true
--     historical states of their page), then applies those
--     inverses through the tree; the CLRs it appends are the
--     real diffs of those tree operations — the same form the
--     runtime rollback writes — so redo and any later undo treat
--     them uniformly. Structural records (splits, separators)
--     are never logically undone: they are nested top actions
--     (03 section 2.6) and stay. A backstop sweep after the
--     chain walk retires what the per-record reconstruction
--     cannot see (a version born directly into a split sibling
--     page, an effect baked into the earliest surviving anchor):
--     it walks every chain in the tree and removes any surviving
--     cell that names a loser as creator or deleter.
--
--   * Span application is a splice (`spliceSpans` in
--     JomoDB/PageDiff.lean, recovery.cpp's file-local
--     `splice_spans`): a record's spans replace, in ascending
--     offset order, each span's before-range in the page image
--     with its after-range.
--
-- The reconstruction's grouping rule (the 2026-12-04 fuzz fix
-- in recovery.cpp): the version groups of a historical leaf
-- image are matched between the before/after images of one
-- record by DESCRIPTOR IDENTITY — the triple (total length,
-- chain head, stored bytes) — and the full key is materialised
-- only for a group the loser record under reconstruction
-- actually changed. A group in a historical image can name a
-- chain whose pages have since been freed and republished with
-- unrelated content; reading such a chain would fail on the
-- kind check or, worse, silently yield another key's bytes.
-- Grouping and matching need only the descriptor identity, and
-- a changed group's chain is necessarily still live in the
-- post-redo tree (the loser's version sits in the group under
-- the loser's write lock), so that one read is sound. The
-- ordering is likewise load-bearing: reconstruction (undo part
-- 1) runs to completion before any undo (undo part 2) begins,
-- so no loser's undo can free a chain that another loser's
-- materialisation still needs. See `leafChainsOf` below.

import JomoDB.Api
import JomoDB.Page
import JomoDB.BufferPool
import JomoDB.MetaPage
import JomoDB.OverflowChain
import JomoDB.PageDiff
import JomoDB.Tree
import JomoDB.LogRecord
import JomoDB.LogManager

import Std.Data.TreeMap
import Std.Data.TreeSet

namespace JomoDB

-- ------------------------------------------------------------------
-- Analysis result types (recovery.hpp)
-- ------------------------------------------------------------------

/-- One ATT entry as analysis leaves it (04 section 3). -/
structure TxAttState where
  status : AttStatus := .running
  /-- First record of the transaction. -/
  firstLsn : Lsn := 0
  /-- Most recent record of the transaction. -/
  lastLsn : Lsn := 0
  /-- The next record undo must process: for a Running
  transaction its last record; for an Aborting one, the
  undoNextLSN the last CLR (or the Abort record's prevLSN)
  dictates. -/
  undoNextLsn : Lsn := 0
deriving DecidableEq, Repr, Inhabited

/-- The result of the analysis pass. -/
structure LogAnalysis where
  /-- Offset just past the last valid record of the scanned
  range; new appends resume here, overwriting the torn tail. -/
  validLogEnd : Lsn := 0
  /-- Where the analysis scan (last) began: the
  beginCheckpointLSN of the EndCheckpoint the pass started
  from — or of the newer one it restarted from, per the
  restart rule of 04 section 4.2 — or the retained log's first
  LSN when there was none (04 section 2). The restart tests
  observe this to pin the fast-restart property: with a
  checkpoint present it is never the log start of a long log. -/
  scanStartLsn : Lsn := 0
  /-- Redo's starting LSN: the minimum recLSN over the DPT, or
  the newest EndCheckpoint's own LSN when the DPT is empty. -/
  redoStartLsn : Lsn := 0
  /-- The newest EndCheckpoint adopted during the pass (its own
  LSN), or 0 when the retained log holds none. -/
  lastCheckpointEndLsn : Lsn := 0
  maxTxId : TxId := 0
  /-- The clean-shutdown fast path (03 section 6.3, 04 section
  8): the meta page's flag was set, the log stream still ends
  exactly where shutdown left it, and the EndCheckpoint it
  names has empty ATT and DPT snapshots — recovery is skipped
  entirely and only the seeding facts are reported. -/
  fastPath : Bool := false
  att : Std.TreeMap TxId TxAttState := ∅
  /-- Page -> recLSN. -/
  dpt : Std.TreeMap PageId Lsn := ∅
deriving Inhabited

/-- What one `runRecovery` pass did, reported to the caller
for the text-log recovery summary of 00 section 5.3. -/
structure RecoveryResult where
  /-- Records redo actually applied: a record counts when the
  pageLSN test admitted it and its image/spans were installed
  (records the test skipped — already reflected in the page —
  do not count). -/
  redoCount : UInt64 := 0
  /-- Loser transactions whose undo the pass completed (the
  ATT entries analysis left in Running or Aborting). -/
  undoCount : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

-- ------------------------------------------------------------------
-- The DbInner slice recovery consumes
-- ------------------------------------------------------------------

/-- The DbInner services recovery runs over, in the
injected-interface style of `ChainDb` / `TreeDb` /
`CheckpointDb`: the tree layer's slice (through which the
buffer pool and the chain layer are also reached, as the C++
reaches `inner.pool` and constructs `Tree(inner)` /
`OverflowChains(inner)`) is carried as a value, and the
operations that are DbInner's own — the log append, the FPI
reference point, the tree-page FSM registration and the
recovery-end checkpoint — are injected as functions, to be
supplied by the Phase 9 DbInner assembly. -/
structure RecoveryDb where
  /-- The tree layer's DbInner slice; the pool is
  `treeDb.chainDb.pool` (the C++ `DbInner::pool` member), and
  the `Tree` / `OverflowChains` recovery drives are built over
  it. -/
  treeDb : TreeDb
  /-- `DbInner::append_log_record`: encodes the record and
  appends it to the log, maintaining the in-memory ATT under
  the same mutex; returns the record's LSN. The record goes
  as constructed — chaining (tx_id / prev_lsn) is the
  caller's, via `appendUndoRecord` below. -/
  appendLogRecord : LogRecord → IO (Result Lsn)
  /-- `DbInner::last_checkpoint_end_lsn`: the FPI reference
  point (03 section 3.1) — the End LSN of the last completed
  checkpoint. -/
  lastCheckpointEndLsn : IO Lsn
  /-- `DbInner::note_tree_page`: registers a tree page's FSM
  entry, recomputed from the published image. -/
  noteTreePage : PageId → PageImage → IO Unit
  /-- `DbInner::take_checkpoint`: the checkpoint protocol; the
  recovery-end call passes `clean_shutdown = false`. -/
  takeCheckpoint : Bool → IO (Result Unit)

namespace RecoveryDb

/-- The buffer pool (the C++ `DbInner::pool` member). -/
def pool (db : RecoveryDb) : BufferPool := db.treeDb.chainDb.pool

/-- The chain operations over the same slice (the C++
`OverflowChains(inner)`). -/
def chains (db : RecoveryDb) : OverflowChains := ⟨db.treeDb.chainDb⟩

/-- The tree over the same slice (the C++ `Tree(inner)`). -/
def tree (db : RecoveryDb) : Tree := Tree.new db.treeDb

end RecoveryDb

-- ------------------------------------------------------------------
-- Record classification (recovery.cpp)
-- ------------------------------------------------------------------

private def isPageBearing (type : LogRecordType) : Bool :=
  type == .update || type == .clr || type == .pageImage ||
    type == .pageRewrite

/-- Whether a page-bearing record actually changes page bytes
for DPT purposes: a CLR with no spans (the dummy and fallback
CLRs, page_id 0) touches no page; every other page-bearing
record does. -/
private def touchesPage (record : LogRecord) : Bool :=
  if record.type == .clr && record.spans.isEmpty then false
  else isPageBearing record.type

-- ------------------------------------------------------------------
-- Analysis helpers
-- ------------------------------------------------------------------

/-- Resets the ATT/DPT of `analysis` to an EndCheckpoint's
snapshots (04 section 2, step 2). The snapshot's ATT entries
carry no undoNextLSN (the codec has no field for it), so an
Aborting entry's is resolved from the record at its last LSN:
a CLR dictates its own undoNextLSN, an Abort record the record
before it, anything else the record itself. -/
private def adoptSnapshot (reader : LogReader) (ckpt : LogRecord)
    (analysis : LogAnalysis) : IO (Result LogAnalysis) := do
  let mut att : Std.TreeMap TxId TxAttState := ∅
  let mut maxTxId := analysis.maxTxId
  for entry in ckpt.att do
    let mut state : TxAttState :=
      { status := entry.status, firstLsn := entry.firstLsn,
        lastLsn := entry.lastLsn }
    match entry.status with
    | .running =>
      state := { state with undoNextLsn := entry.lastLsn }
    | .committing =>
      state := { state with undoNextLsn := 0 }
    | .aborting =>
      match ← readRecordAt reader entry.lastLsn with
      | .error e => return .error e
      | .ok last =>
        if last.type == .clr then
          state := { state with undoNextLsn := last.undoNextLsn }
        else if last.type == .abort then
          state := { state with undoNextLsn := last.prevLsn }
        else
          state := { state with undoNextLsn := entry.lastLsn }
    att := att.insert entry.txId state
    maxTxId := max maxTxId entry.txId
  let mut dpt : Std.TreeMap PageId Lsn := ∅
  for entry in ckpt.dpt do
    dpt := dpt.insert entry.pageId entry.recLsn
  return .ok { analysis with att, dpt, maxTxId }

/-- Applies one scanned record to the ATT/DPT under
construction (04 section 3's per-type rules). EndCheckpoint
records are the caller's business (adoption resets the tables)
and never reach this function. -/
private def applyAnalysisRecord (analysis : LogAnalysis) (lsn : Lsn)
    (record : LogRecord) : LogAnalysis := Id.run do
  let mut analysis := analysis
  if record.txId != 0 then
    analysis := { analysis with
                  maxTxId := max analysis.maxTxId record.txId }
  if touchesPage record then
    -- DPT: the first record for a page since the scan's
    -- starting checkpoint sets its recLSN; later ones leave
    -- it alone.
    if !analysis.dpt.contains record.pageId then
      analysis := { analysis with
                    dpt := analysis.dpt.insert record.pageId lsn }
  if record.txId == 0 then return analysis  -- system record
  let entry : TxAttState := analysis.att.get? record.txId |>.getD {}
  match record.type with
  | .update | .pageImage | .pageRewrite =>
    let mut entry := entry
    if entry.firstLsn == 0 then entry := { entry with firstLsn := lsn }
    entry := { entry with lastLsn := lsn }
    if entry.status == .running then
      entry := { entry with undoNextLsn := lsn }
    analysis := { analysis with att := analysis.att.insert record.txId entry }
  | .clr =>
    let mut entry := entry
    if entry.firstLsn == 0 then entry := { entry with firstLsn := lsn }
    entry := { entry with
               lastLsn := lsn, status := .aborting,
               undoNextLsn := record.undoNextLsn }
    analysis := { analysis with att := analysis.att.insert record.txId entry }
  | .commit =>
    let mut entry := entry
    if entry.firstLsn == 0 then entry := { entry with firstLsn := lsn }
    entry := { entry with lastLsn := lsn, status := .committing }
    analysis := { analysis with att := analysis.att.insert record.txId entry }
  | .abort =>
    let mut entry := entry
    if entry.firstLsn == 0 then entry := { entry with firstLsn := lsn }
    entry := { entry with
               lastLsn := lsn, status := .aborting,
               undoNextLsn := record.prevLsn }
    analysis := { analysis with att := analysis.att.insert record.txId entry }
  | .«end» =>
    analysis := { analysis with att := analysis.att.erase record.txId }
  | .beginCheckpoint | .endCheckpoint | .fsmSnapshot =>
    pure ()
  return analysis

-- ------------------------------------------------------------------
-- Analysis (04 sections 2–3, 8)
-- ------------------------------------------------------------------

/-- Collects every item a scanner yields, in order. The redo
pass and the undo range scans consume whole ranges this way;
analysis, whose restart rule interleaves with the iteration,
drives its scanner directly. -/
private partial def collectItems (scanner : LogReader.Scanner)
    (acc : Array LogReader.Scanner.Item) :
    IO (Result (Array LogReader.Scanner.Item)) := do
  match ← scanner.next with
  | .error e => return .error e
  | .ok none => return .ok acc
  | .ok (some item) => collectItems scanner (acc.push item)

/-- The bounded substantiation walk of the general path: steps
record to record from `prefixStart` only until it has stepped
over the EndCheckpoint the meta page names. `none` when the
valid prefix ends (or steps past the named LSN) without
reaching it. -/
private partial def walkToNamed (scanner : LogReader.Scanner)
    (target : Lsn) : IO (Result (Option (Lsn × LogRecord))) := do
  match ← scanner.next with
  | .error e => return .error e
  | .ok none => return .ok none
  | .ok (some item) =>
    if item.lsn == target && item.decoded.record.type == .endCheckpoint then
      return .ok (some (target, item.decoded.record))
    if item.lsn > target then return .ok none
    walkToNamed scanner target

/-- Loop-carried state of the analysis scan: the tables under
construction plus the seeding bookkeeping of 04 section 4. -/
private structure AnalysisWork where
  base : LogAnalysis
  seededFromNamed : Bool := false
  reachedNamed : Bool := false
deriving Inhabited

/-- One pass of the forward scan, from the scanner's position
to the end of the valid prefix — or to the first EndCheckpoint
newer than the one the scan started from, whose begin LSN the
result's second component then carries (the restart rule of
04 section 4.2). -/
private partial def scanOnce (reader : LogReader) (metaPage : MetaPage)
    (scanner : LogReader.Scanner) (work : AnalysisWork) :
    IO (Result (AnalysisWork × Option Lsn)) := do
  match ← scanner.next with
  | .error e => return .error e
  | .ok none => return .ok (work, none)
  | .ok (some item) =>
    let lsn := item.lsn
    let record := item.decoded.record
    let work := { work with base := { work.base with
      validLogEnd := lsn + item.decoded.totalLength.toUInt64 } }
    if record.type == .endCheckpoint then
      let work := if work.seededFromNamed && lsn == metaPage.lastCheckpointLsn
        then { work with reachedNamed := true } else work
      if lsn > work.base.lastCheckpointEndLsn then
        match ← adoptSnapshot reader record work.base with
        | .error e => return .error e
        | .ok adopted =>
          let adopted := { adopted with
            lastCheckpointEndLsn := lsn,
            scanStartLsn := record.beginCheckpointLsn }
          return .ok ({ work with base := adopted },
                      some record.beginCheckpointLsn)
      scanOnce reader metaPage scanner work
    else
      scanOnce reader metaPage scanner
        { work with base := applyAnalysisRecord work.base lsn record }

/-- The forward scan with the restart rule of 04 section 4.2:
an EndCheckpoint NEWER than the one the scan started from (a
checkpoint that completed after the meta page was last
published — its End record is durable but the meta page does
not name it yet) restarts the scan from that checkpoint's
begin LSN with its snapshots as the initial tables. Replacing
the tables in place would rewind state: the snapshot describes
its begin, and the records between the begin and the End
record — written while the fuzzy checkpoint was in flight —
have already been applied on top of the older tables by this
scan, so only a rescan from the begin classifies them against
the snapshot that actually governs them. Restarts chain (each
adoption is a strictly newer checkpoint) and are bounded by
the number of EndCheckpoint records in the retained log. -/
private partial def scanWithRestarts (reader : LogReader)
    (metaPage : MetaPage) (scanFrom : Lsn) (work : AnalysisWork) :
    IO (Result AnalysisWork) := do
  let scanner ← reader.scannerFrom scanFrom
  match ← scanOnce reader metaPage scanner work with
  | .error e => return .error e
  | .ok (work, none) => return .ok work
  | .ok (work, some restartFrom) =>
    scanWithRestarts reader metaPage restartFrom work

/-- The analysis pass of 04 section 2–3. `meta` is the restart
state the open loaded (the selected meta copy, or the ladder's
reconstruction). Returns Error::Corrupt when the meta page and
the retained log contradict each other (the checkpoint the
meta page names has been truncated away, or the valid prefix
ends before reaching it). -/
def analyzeLog (reader : LogReader) (metaPage : MetaPage) :
    IO (Result LogAnalysis) := do
  -- The walk starts at the meta page's log start, not the
  -- reader's first LSN: segments below the log start that
  -- still exist are leftovers of a crashed truncation (03
  -- section 5.3) and are never read. The max() covers the
  -- opposite skew — a stale meta copy naming a log start
  -- whose segments a later checkpoint already unlinked; the
  -- reader's first LSN is then the only start the log
  -- actually offers.
  let prefixStart := max reader.firstLsn metaPage.logStartLsn
  let mut analysis : LogAnalysis :=
    { scanStartLsn := prefixStart, validLogEnd := prefixStart }
  if reader.streamSize == 0 then
    -- No segments at all. A cleanly shut-down database whose
    -- segments were removed externally still opens on the DB
    -- file alone when the meta page certifies the shutdown
    -- and the log it names started at 0 (nothing was ever
    -- truncated away). Any other claim the meta page makes
    -- about a log that is not there is a contradiction.
    if metaPage.cleanShutdown && metaPage.logStartLsn == 0 then
      return .ok { analysis with
        fastPath := true, validLogEnd := 0, scanStartLsn := 0,
        redoStartLsn := metaPage.redoStartLsn,
        lastCheckpointEndLsn := metaPage.lastCheckpointLsn }
    if metaPage.lastCheckpointLsn == 0 then
      return .ok analysis  -- an empty log and nothing claimed
    return .error { error := .corrupt }
  if metaPage.lastCheckpointLsn != 0 &&
      metaPage.lastCheckpointLsn < reader.firstLsn then
    -- The checkpoint the meta page names has been truncated
    -- away: meta and log contradict each other (04 section 2).
    return .error { error := .corrupt }
  if metaPage.logStartLsn > reader.streamSize then
    -- The meta page names a log start beyond the end of the
    -- retained stream: segments at or above the log start are
    -- missing, which 03 section 5.3 calls corruption (external
    -- deletion or filesystem damage), not a truncation
    -- leftover.
    return .error { error := .corrupt }
  -- The EndCheckpoint the meta page names. How it is
  -- substantiated depends on the path (04 sections 4.1 and 8):
  --
  --   * Clean-shutdown fast path (section 8): the record is
  --     verified by a DIRECT positioned read at its LSN —
  --     CRC-checked by the codec — together with the
  --     stream-size check, and nothing else is read: no other
  --     log record, no data page.
  --   * The general path: a bounded walk from the retained
  --     log's start steps record to record only until it has
  --     stepped over the named record (the walk stops there;
  --     the truncation bound keeps the named checkpoint
  --     within a segment or so of the log start). The walk does
  --     NOT find the valid log end — that is the seeded scan's
  --     job, below — it only establishes that the checkpoint
  --     lies inside the valid prefix: a checkpoint beyond a
  --     break (torn or damaged bytes before it) cannot be
  --     substantiated, and analysis then falls back to an
  --     unseeded scan of the valid prefix.
  let mut named : Option (Lsn × LogRecord) := none
  if metaPage.lastCheckpointLsn != 0 && metaPage.cleanShutdown then
    match ← readRecordAt reader metaPage.lastCheckpointLsn with
    | .ok record =>
      if record.type == .endCheckpoint then
        named := some (metaPage.lastCheckpointLsn, record)
    | .error _ => pure ()
  -- The clean-shutdown fast path (03 section 6.3, 04 section
  -- 8): the flag is set, the stream still ends exactly where
  -- shutdown left it, and the named checkpoint's snapshots are
  -- empty — no transaction was active and no page was dirty,
  -- so there is nothing to redo or undo. The checks are
  -- exactly section 8's three: the meta page (already
  -- validated by the caller), the stream-size equality, and
  -- the one directly read checkpoint record above.
  if let some (_, namedRecord) := named then
    if metaPage.cleanShutdown &&
        reader.streamSize == metaPage.logEndAtShutdown &&
        namedRecord.att.isEmpty && namedRecord.dpt.isEmpty then
      return .ok { analysis with
        fastPath := true,
        validLogEnd := reader.streamSize,
        scanStartLsn := namedRecord.beginCheckpointLsn,
        redoStartLsn := namedRecord.redoStartLsn,
        lastCheckpointEndLsn := metaPage.lastCheckpointLsn }
  if named.isNone && metaPage.lastCheckpointLsn != 0 &&
      metaPage.lastCheckpointLsn >= prefixStart then
    let scanner ← reader.scannerFrom prefixStart
    match ← walkToNamed scanner metaPage.lastCheckpointLsn with
    | .error e => return .error e
    | .ok found => named := found
  let mut seededFromNamed := false
  if let some (_, namedRecord) := named then
    match ← adoptSnapshot reader namedRecord analysis with
    | .error e => return .error e
    | .ok adopted =>
      analysis := { adopted with
        scanStartLsn := namedRecord.beginCheckpointLsn,
        lastCheckpointEndLsn := metaPage.lastCheckpointLsn }
      seededFromNamed := true
  -- The valid log end is whatever the forward scan below
  -- reaches: seeded, it scans from the checkpoint's begin LSN
  -- (04 section 4.1 step 4); unseeded (no checkpoint, or the
  -- named record unreadable), from the retained log's start.
  -- Either way the scan itself — stepping record to record and
  -- stopping at the first undecodable one, the torn tail —
  -- fixes validLogEnd; no other walk of the log happens.
  analysis := { analysis with validLogEnd := analysis.scanStartLsn }
  let work : AnalysisWork :=
    { base := analysis, seededFromNamed := seededFromNamed }
  match ← scanWithRestarts reader metaPage analysis.scanStartLsn work with
  | .error e => return .error e
  | .ok work =>
    analysis := work.base
    if seededFromNamed && !work.reachedNamed then
      -- The scan was seeded from the meta page's checkpoint
      -- but the valid prefix ends before that checkpoint: the
      -- log was damaged below what the meta page certifies.
      return .error { error := .corrupt }
    if analysis.dpt.isEmpty then
      analysis := { analysis with
                    redoStartLsn := analysis.lastCheckpointEndLsn }
    else
      let mut redoStart := analysis.lastCheckpointEndLsn
      let mut first := true
      for (_, recLsn) in analysis.dpt.toList do
        if first then
          redoStart := recLsn
          first := false
        else
          redoStart := min redoStart recLsn
      analysis := { analysis with redoStartLsn := redoStart }
    return .ok analysis

/-- The both-meta-copies-invalid ladder of 03 section 6.5:
scan the retained segments for the newest EndCheckpoint in the
valid prefix. On success returns its LSN and the decoded
record; the caller reconstructs the restart state from it.
`none` when the retained log holds no EndCheckpoint at all —
the ladder then has nothing to stand on and the open fails
with Error::Corrupt. -/
def findLastEndCheckpoint (reader : LogReader) :
    IO (Result (Option (Lsn × LogRecord))) := do
  let scanner ← reader.scannerFrom reader.firstLsn
  match ← collectItems scanner #[] with
  | .error e => return .error e
  | .ok items =>
    let mut last : Option (Lsn × LogRecord) := none
    for item in items do
      if item.decoded.record.type == .endCheckpoint then
        last := some (item.lsn, item.decoded.record)
    return .ok last

-- ------------------------------------------------------------------
-- Page application (redo, roll-forward)
-- ------------------------------------------------------------------

/-- Fetches a page for redo/undo work. A checksum failure means
the on-disk page is torn and no PageImage has repaired it — the
one unrecoverable page case of 03 section 3.2, reported as
Corrupt by the pool's fetch itself. (A PageImage installation
is the only path that bypasses the checksum, via
`BufferPool.loadImage`.) -/
private def fetchForRecovery (db : RecoveryDb) (pageId : PageId) :
    IO (Result PageGuard) :=
  db.pool.fetch pageId .write

/-- Installs a PageImage / PageRewrite record's image on its
page (03 section 3.2): if the page's current stamp is already
at or past the record, the disk image is at least as new and
nothing happens; a torn or missing page is filled from the
record via `loadImage`. The installed page is stamped with the
record's LSN. Returns true when the image was installed, false
when the pageLSN test skipped the record (the redo counter of
RecoveryResult counts only installations). -/
private def installPageImage (db : RecoveryDb) (lsn : Lsn)
    (record : LogRecord) : IO (Result Bool) := do
  let guard ← match ← db.pool.fetch record.pageId .write with
    | .ok guard => pure guard
    | .error _ =>
      match ← db.pool.loadImage record.pageId record.pageImage with
      | .error e => return .error e
      | .ok guard => pure guard
  if TreePage.pageLsnOf (← guard.bytes) >= lsn then
    guard.release
    return .ok false
  guard.setBytes (TreePage.setPageLsn record.pageImage lsn)
  guard.markDirty
  db.pool.notePageRecord record.pageId lsn
  guard.release
  return .ok true

/-- Applies one Update/CLR record to its page in the forward
direction, gated by the pageLSN test (04 section 5): a page
already stamped at or past the record needs nothing. Returns
true when the record was applied, false when the test skipped
it. -/
private def applyForward (db : RecoveryDb) (lsn : Lsn)
    (record : LogRecord) : IO (Result Bool) := do
  if record.type == .pageImage || record.type == .pageRewrite then
    return ← installPageImage db lsn record
  match ← fetchForRecovery db record.pageId with
  | .error e => return .error e
  | .ok guard =>
    let current ← guard.bytes
    if TreePage.pageLsn current >= lsn then
      guard.release
      return .ok false
    match spliceSpans current record.spans true with
    | .error e =>
      guard.release
      return .error e
    | .ok spliced =>
      guard.setBytes (TreePage.setPageLsn spliced lsn)
      guard.markDirty
      db.pool.notePageRecord record.pageId lsn
      guard.release
      return .ok true

/-- Appends one record for a transaction during recovery undo,
chaining prev_lsn through the caller's last-LSN reference (the
C++ `append_undo_record`'s in/out `last_lsn`): the record's
tx_id and prev_lsn are set from the chain, and on success the
reference advances to the appended LSN. -/
private def appendUndoRecord (db : RecoveryDb) (tx : TxId)
    (lastRef : IO.Ref Lsn) (record : LogRecord) :
    IO (Result Lsn) := do
  let last ← lastRef.get
  let record := { record with txId := tx, prevLsn := last }
  match ← db.appendLogRecord record with
  | .error e => return .error e
  | .ok lsn =>
    lastRef.set lsn
    return .ok lsn

-- ------------------------------------------------------------------
-- Undo machinery: reconstructed write sets
-- ------------------------------------------------------------------

/-- One version cell of a leaf image, as the reconstruction
sees it: the fields undo reasons about (design-mvcc/01
section 8). The value is the cell's REPRESENTATION
(design-mvcc/06 section 3.1: stored bytes plus chain head):
undo restores representations, and two representations of the
same bytes are different states (an in-place overwrite that
moved a value into or out of a chain must be undone as such). -/
private structure CellSnap where
  creator : TxId := 0
  deleter : TxId := 0
  value : ValueData
deriving DecidableEq, Inhabited

/-- The identity of one key's version group in a leaf image:
the descriptor triple (total length, chain head, stored
bytes). Within one leaf image the triple names exactly one
key — the stored bytes are the whole key when the chain head
is 0, and when it is not, the chain head is a page only that
key's chain occupies — so groups can be matched between the
before/after images of one record without reading any chain
page. -/
private structure GroupId where
  totalLength : UInt64 := 0
  chainHead : PageId := 0
  stored : ByteArray := ByteArray.empty
deriving DecidableEq, Inhabited

/-- One key-level change of one loser record, reconstructed by
the anchor replay, in creator/deleter terms: the version-level
inverse undo must apply for it (the same three forms the
runtime write set records, core/tx_state.hpp). -/
private inductive KeyChangeKind where
  | removeVersion
  | clearDeleter
  | restoreValue
deriving DecidableEq, Repr, Inhabited

/-- See `KeyChangeKind`. `value` is the representation to
restore for `restoreValue`. -/
private structure KeyChange where
  kind : KeyChangeKind
  key : ByteArray
  /-- The loser the cell names. -/
  tx : TxId := 0
  value : ValueData := ⟨ByteArray.empty, 0, 0⟩
deriving Inhabited

/-- The version groups of a leaf page image: descriptor
identity -> its cells in slot order (newest first,
design-mvcc/01 section 3.1), as (identity, cells) pairs in
order of first appearance. The full key is deliberately NOT
materialised here — see the file header's note on the
grouping rule: a group in a historical image can name a chain
whose pages have since been freed and republished with
unrelated content, and reading such a chain here would fail
on the kind check or, worse, silently yield another key's
bytes. Grouping and before/after matching need only the
descriptor identity; the caller materialises the full key
solely for a group the loser record under reconstruction
actually changed, and a changed group's chain is necessarily
still live in the post-redo tree — the loser's version sits
in the group under the loser's write lock, which no other
writer, vacuum round, or reclamation could have released
before the crash — so that one read is sound. Only called on
images the replay has established as leaves. -/
private def leafChainsOf (image : PageImage) :
    Array (GroupId × Array CellSnap) := Id.run do
  let mut groups : Array (GroupId × Array CellSnap) := #[]
  let count := TreePage.cellCount image
  let mut slot := 0
  while slot < count do
    let first := TreePage.leafCell image slot
    let group : GroupId :=
      { totalLength := first.keyLength,
        chainHead := first.keyChainHead, stored := first.key }
    let mut cells : Array CellSnap := #[]
    while slot < count do
      let cell := TreePage.leafCell image slot
      if cell.keyLength != group.totalLength ||
          cell.keyChainHead != group.chainHead ||
          cell.key != group.stored then
        break
      cells := cells.push
        { creator := cell.creator, deleter := cell.deleter,
          value := { stored := cell.value,
                     totalLength := cell.valueLength,
                     chainHead := cell.valueChainHead } }
      slot := slot + 1
    groups := groups.push (group, cells)
  return groups

/-- The changes one loser Update made to one key's chain, from
the chain before (A) and after (B) the record. A runtime
operation under the key lock performs exactly one of: insert a
new head version, overwrite its own head version's value in
place, or set the head's deleter — and the fast paths below
recognise those shapes. Cells that merely moved between pages
(a split in the same operation writes its own records) are not
changes: a key only in A moved out, a key only in B moved in.
Anything more exotic falls back to matching cells one-to-one
and attributing what is left. -/
private def diffChains (key : ByteArray) (loser : TxId)
    (a b : Array CellSnap) : Array KeyChange := Id.run do
  if a == b then return #[]
  -- Fast path 1: a new head version appeared (insert, or an
  -- update of another transaction's head). The tail is
  -- untouched and the new head names the loser.
  if b.size == a.size + 1 && b[0]!.creator == loser &&
      b.extract 1 b.size == a then
    return #[{ kind := .removeVersion, key, tx := loser }]
  -- Fast path 2: one cell changed in place — a deleter mark
  -- set by the loser, or the loser's own version's value
  -- overwritten by the loser.
  if a.size == b.size then
    let mut diffs := 0
    let mut atIdx := 0
    for i in [0:a.size] do
      if a[i]! != b[i]! then
        diffs := diffs + 1
        atIdx := i
    if diffs == 1 then
      let before := a[atIdx]!
      let after := b[atIdx]!
      if before.creator == after.creator &&
          before.value == after.value && before.deleter == 0 &&
          after.deleter == loser then
        return #[{ kind := .clearDeleter, key, tx := loser }]
      if before.creator == loser &&
          before.creator == after.creator &&
          before.deleter == after.deleter then
        return #[{ kind := .restoreValue, key, tx := loser,
                   value := before.value }]
  -- Fallback: match cells one-to-one by identity; attribute
  -- what the record left behind.
  let mut out : Array KeyChange := #[]
  let mut aUsed : Array Bool := Array.replicate a.size false
  let mut bUsed : Array Bool := Array.replicate b.size false
  for i in [0:b.size] do
    for j in [0:a.size] do
      if !aUsed[j]! && a[j]! == b[i]! then
        aUsed := aUsed.set! j true
        bUsed := bUsed.set! i true
        break
  for i in [0:b.size] do
    if bUsed[i]! then continue
    if b[i]!.creator == loser then
      -- A version the loser created — unless it is the loser's
      -- own earlier version with a new value (an in-place
      -- overwrite the pairing could not match because the value
      -- differs), which restores.
      let mut restored := false
      for j in [0:a.size] do
        if !aUsed[j]! && a[j]!.creator == b[i]!.creator &&
            a[j]!.deleter == b[i]!.deleter then
          out := out.push
            { kind := .restoreValue, key, tx := loser,
              value := a[j]!.value }
          aUsed := aUsed.set! j true
          restored := true
          break
      if !restored then
        out := out.push { kind := .removeVersion, key, tx := loser }
    else if b[i]!.deleter == loser then
      out := out.push { kind := .clearDeleter, key, tx := loser }
  return out

-- ------------------------------------------------------------------
-- The CLR sink (recovery.cpp's RecoveryUndoSink)
-- ------------------------------------------------------------------

/-- The sink's two out-flags (the C++ sink's public fields):
whether a data-page CLR was written, and whether a structural
change happened under it (a split, a batch-copy link switch)
that the caller must close with a dummy CLR. -/
private structure UndoSinkState where
  wroteClr : Bool := false
  splitHappened : Bool := false
deriving Inhabited

/-- The PageChangeSink recovery undo hands to the tree: the
CLR form of core/tx.cpp's CaptureSink, minus the write-set
bookkeeping (the chain walk drives it one record at a time).
The data page's modification becomes a CLR whose undoNextLSN
is the record being undone's prevLSN; structural changes the
undo itself triggers (a split, a merge-free shrink) are
transaction-0 records — redo-only system changes per 03
section 2.6 — and set `splitHappened`, for which the caller
appends the dummy CLR that closes the nested top action.

The C++ sink holds `last_lsn` by reference; here it is a
reference cell the caller creates per record from its chain
bookkeeping and reads back afterwards. The returned state
reference carries the two out-flags. -/
private def mkRecoveryUndoSink (db : RecoveryDb) (tx : TxId)
    (lastRef : IO.Ref Lsn) (undoTarget : Lsn) :
    IO (PageChangeSink × IO.Ref UndoSinkState) := do
  let pool := db.pool
  let st ← IO.mkRef ({} : UndoSinkState)
  let writeChange : PageGuard → PageImage → Bool →
      IO (Result Unit) := fun guard before isData => do
    let after ← guard.bytes
    -- FPI (03 section 3.1): same rule as the runtime path — a
    -- chained PageImage (pre-image) before the first change to
    -- a page older than the last checkpoint.
    if TreePage.pageLsnOf before < (← db.lastCheckpointEndLsn) then
      let image : LogRecord :=
        { type := .pageImage, pageId := guard.pageId,
          pageImage := before }
      match ← appendUndoRecord db tx lastRef image with
      | .error e => return .error e
      | .ok appended =>
        pool.notePageRecord guard.pageId appended
        -- The epoch FPI memory (Stage 8), as in the runtime
        -- sink. Entries recorded during recovery are pruned
        -- again by the recovery-end checkpoint (its sharp
        -- flush leaves every page clean at its completion),
        -- so the memory is empty when the database opens.
        pool.noteEpochFpi guard.pageId appended
    let spans := diffPageSpans before after
    if spans.isEmpty then return .ok ()
    let mut record : LogRecord :=
      { pageId := guard.pageId, spans := spans }
    let stamp ← if isData then
      record := { record with
                    type := .clr, undoNextLsn := undoTarget }
      match ← appendUndoRecord db tx lastRef record with
      | .error e => return .error e
      | .ok appended =>
        st.modify (fun s => { s with wroteClr := true })
        pure appended
    else
      record := { record with type := .update }  -- tx 0, unchained
      match ← db.appendLogRecord record with
      | .error e => return .error e
      | .ok appended => pure appended
    pool.notePageRecord guard.pageId stamp
    guard.setBytes (TreePage.setPageLsn after stamp)
    guard.markDirty
    -- FSM registration, as in page_created below: undo changes
    -- a tree page's content, so its entry is recomputed from
    -- the post-change image (`after` was copied before the
    -- stamp was written into the frame; the figures do not
    -- read the stamp field).
    if !OverflowPage.isOverflowImage after then
      db.noteTreePage guard.pageId after
    return .ok ()
  let sink : PageChangeSink :=
    { dataPageChanged := fun guard before =>
        writeChange guard before true
      structuralPageChanged := fun guard before => do
        st.modify (fun s => { s with splitHappened := true })
        writeChange guard before false
      pageCreated := fun guard => do
        let bytes ← guard.bytes
        let image : LogRecord :=
          { type := .pageImage, pageId := guard.pageId,
            pageImage := bytes }
        match ← db.appendLogRecord image with  -- tx 0
        | .error e => return .error e
        | .ok appended =>
          pool.notePageRecord guard.pageId appended
          -- A first-publication image is the page's epoch
          -- FPI (Stage 8), as in the runtime sink; the
          -- recovery-end checkpoint's pruning applies to it
          -- as to the FPI above.
          pool.noteEpochFpi guard.pageId appended
          guard.markDirty
          -- FSM registration, as in the runtime sink
          -- (design-mvcc/05 sections 2–3): a tree page's entry
          -- is recomputed from the published image; an overflow
          -- page registers kind/state only.
          if !bytes.isEmpty &&
              (bytes[0]! == PageType.leaf.toByte ||
               bytes[0]! == PageType.internal.toByte) then
            db.noteTreePage guard.pageId bytes
          else
            db.treeDb.chainDb.notePageKind guard.pageId .overflow .inUse
          return .ok ()
      pageRewrite := fun guard => do
        -- A batch copy's link switch (design-mvcc/01 section
        -- 3.4): a transaction-0 PageRewrite of the page that
        -- holds the link (03 section 2.6) — a post-image, so
        -- no FPI precedes it — and `splitHappened`, so the
        -- caller appends the dummy CLR that closes the nested
        -- top action, exactly as for a split the undo itself
        -- triggered.
        st.modify (fun s => { s with splitHappened := true })
        let bytes ← guard.bytes
        let record : LogRecord :=
          { type := .pageRewrite, pageId := guard.pageId,
            pageImage := bytes }
        match ← db.appendLogRecord record with  -- tx 0
        | .error e => return .error e
        | .ok appended =>
          pool.notePageRecord guard.pageId appended
          if OverflowPage.isOverflowImage bytes then
            guard.setBytes (OverflowPage.setPageLsn bytes appended)
          else
            guard.setBytes (TreePage.setPageLsn bytes appended)
          guard.markDirty
          if !OverflowPage.isOverflowImage bytes then
            db.noteTreePage guard.pageId bytes
          else
            db.treeDb.chainDb.notePageKind guard.pageId .overflow .inUse
          return .ok () }
  return (sink, st)

-- ------------------------------------------------------------------
-- Loser overflow-chain reclamation (design-mvcc/06 section 5.4,
-- design-mvcc/03 section 2.7)
-- ------------------------------------------------------------------

/-- Collects every chain head the recovered tree still
references, walking from the root over child pointers and
right links: leaf cells contribute their key, value and
version chain heads, internal cells their separator chain
heads, and every page its high-key chain head. `none` when any
page cannot be read — the caller then frees nothing (a leaked
chain is reclaimed by Phase 3's FSM rebuild; a wrongly freed
one would be corruption). -/
private def collectReferencedChainHeads (db : RecoveryDb) :
    IO (Option (Std.TreeSet PageId)) := do
  let pool := db.pool
  let mut heads : Std.TreeSet PageId := ∅
  let mut visited : Std.TreeSet PageId := ∅
  let mut pending : Array PageId := #[← db.treeDb.rootPageId]
  while !pending.isEmpty do
    let id := pending.back!
    pending := pending.pop
    if visited.contains id then continue
    visited := visited.insert id
    match ← pool.fetch id .read with
    | .error _ => return none
    | .ok guard =>
      let copy ← guard.bytes
      guard.release
      if OverflowPage.isOverflowImage copy then continue
      if TreePage.highKeyChainHead copy != 0 then
        heads := heads.insert (TreePage.highKeyChainHead copy)
      if TreePage.rightLink copy != kNoPage then
        pending := pending.push (TreePage.rightLink copy)
      if TreePage.type copy == .leaf then
        for slot in [0:TreePage.cellCount copy] do
          let cell := TreePage.leafCell copy slot
          if cell.keyChainHead != 0 then
            heads := heads.insert cell.keyChainHead
          if cell.valueChainHead != 0 then
            heads := heads.insert cell.valueChainHead
          if cell.versionChainHead != 0 then
            heads := heads.insert cell.versionChainHead
      else if TreePage.type copy == .internal then
        for slot in [0:TreePage.cellCount copy] do
          let cell := TreePage.internalCell copy slot
          if cell.keyChainHead != 0 then
            heads := heads.insert cell.keyChainHead
          if cell.child != 0 then
            pending := pending.push cell.child
  return some heads

/-- Frees the chains the losers published (their PageImage
records are the candidate set) that the post-undo tree no
longer references. The rule is deliberately reference-based,
not record-based: a chain a loser created can survive its undo
legitimately — a conversion chain whose converted cell belongs
to a winner, a separator chain a split posted, the
before-representation chain an undo restored — and each of
those is exactly a chain some surviving cell or header still
names. Everything else a loser published (its removed
versions' value chains, its dead keys' key chains, chains it
wrote but never installed because the crash interrupted the
operation) is unreferenced once undo completes and is freed
here, per loser, grouped into chains by the next pointers in
the published images. Best-effort: any failure leaves the
chains marked in use (a leak), never frees a referenced one. -/
private def freeUnreferencedLoserChains (db : RecoveryDb)
    (publishedChainPages : Std.TreeMap PageId PageImage) :
    IO Unit := do
  if publishedChainPages.isEmpty then return
  match ← collectReferencedChainHeads db with
  | none => return
  | some referenced =>
    -- Group the published pages into chains: a chain's head is
    -- a published page no other published page points at.
    let mut hasPredecessor : Std.TreeSet PageId := ∅
    for (_, image) in publishedChainPages.toList do
      if OverflowPage.nextPage image != kNoPage then
        hasPredecessor := hasPredecessor.insert
          (OverflowPage.nextPage image)
    let chains := db.chains
    for (id, _) in publishedChainPages.toList do
      if hasPredecessor.contains id then continue  -- not a head
      if referenced.contains id then continue       -- still in use
      let _ ← chains.freeChain id
      pure ()

-- ------------------------------------------------------------------
-- Redo + undo (04 sections 5–6)
-- ------------------------------------------------------------------

/-- One loser page's pre-redo disk anchor: the image the disk
held before redo modified anything, and its stamp. A page
whose fetch fails has no disk anchor — it is torn or missing —
and the rebuild must start from a PageImage (or fail). -/
private structure Anchor where
  present : Bool := false
  image : PageImage := zeroPage
  stamp : Lsn := 0
deriving Inhabited

/-- Pops the largest (LSN, tx) pair — the chain walk's global
order is descending undoNextLSN, ties broken by the larger
transaction ID, as the C++ `std::priority_queue` of pairs
orders them. -/
private def popMaxEntry (heap : Array (Lsn × TxId)) :
    Option ((Lsn × TxId) × Array (Lsn × TxId)) := Id.run do
  if heap.isEmpty then return none
  let mut best := 0
  for i in [1:heap.size] do
    let (bl, bt) := heap[best]!
    let (l, t) := heap[i]!
    if l > bl || (l == bl && t > bt) then best := i
  let entry := heap[best]!
  let heap := heap.set! best heap[heap.size - 1]!
  return some (entry, heap.pop)

/-- Redo + undo + the recovery-end checkpoint, against a
constructed DbInner whose log manager starts at
analysis.validLogEnd. Not called on the fast path. -/
def runRecovery (db : RecoveryDb) (reader : LogReader)
    (analysis : LogAnalysis) : IO (Result RecoveryResult) := do
  let pool := db.pool
  let tree := db.tree
  let chains := db.chains
  let mut result : RecoveryResult := {}
  -- The losers: ATT entries still Running or Aborting. The
  -- Committing ones are winners whose End is merely missing.
  let mut losers : Std.TreeSet TxId := ∅
  for (tx, state) in analysis.att.toList do
    if state.status != .committing then
      losers := losers.insert tx
  -- Every loser in the set is undone to completion below (any
  -- failure returns an error instead), so the count is the set.
  result := { result with undoCount := losers.size.toUInt64 }
  -- The undo-aware range: the reconstruction below needs every
  -- record undo can reach, and that reaches further back than
  -- redo in one direction and exactly as far as redo in the
  -- other. Redo starts at the DPT's minimum recLSN, but a
  -- recLSN names only a page's LATEST dirty epoch: a page
  -- flushed by a checkpoint and re-dirtied by the same
  -- still-open loser has its earlier records below redo_start,
  -- and reconstructing the later write's before-image without
  -- them restores the loser's own earlier value (an atomicity
  -- violation — the earlier write must be undone too, which
  -- the chain walk below does once its key effect is known).
  -- Undo's chains reach back to each loser's first record. The
  -- lists are therefore built over [undo_floor, valid_end) with
  -- undo_floor = min(redo_start, smallest first_lsn over the
  -- losers), bounded below by the retained log's start. The
  -- redo_start term is not redundant: a winner's records on a
  -- loser page can sit between the page's recLSN and the
  -- loser's first record (the winner wrote the same key first,
  -- in the same epoch), and the replay must pass through them
  -- to derive the loser's true before-image — the
  -- anchor-completeness argument is the same one redo uses (a
  -- record not reflected in an anchor is at or after its
  -- page's recLSN). The truncation bound's ATT term guarantees
  -- a loser's first record is never truncated away, so the
  -- floor is a record the log still holds. Redo's own range is
  -- unchanged. The lists hold every page a loser touched (all
  -- transactions' records for those pages — the reconstruction
  -- replays the winners' records too), plus the set of losers
  -- that already have an Abort record in the range.
  let mut pageRecords :
      Std.TreeMap PageId (Array (Lsn × LogRecord)) := ∅
  let mut hasAbort : Std.TreeSet TxId := ∅
  -- The overflow pages the losers published, by PageId: the
  -- candidate set for the post-undo chain reclamation (see
  -- freeUnreferencedLoserChains above). A loser's chain pages
  -- are loser pages (its own PageImage records touch them), so
  -- they arrive with the page_records build below.
  let mut loserChainPages : Std.TreeMap PageId PageImage := ∅
  if !losers.isEmpty then
    let mut undoFloor := analysis.redoStartLsn
    for tx in losers.toList do
      let state := (analysis.att.get? tx).get!
      let first := if state.firstLsn != 0 then state.firstLsn
                   else state.lastLsn
      if first != 0 then undoFloor := min undoFloor first
    undoFloor := max undoFloor reader.firstLsn
    let mut loserPages : Std.TreeSet PageId := ∅
    let scanner ← reader.scannerFrom undoFloor
    match ← collectItems scanner #[] with
    | .error e => return .error e
    | .ok items =>
      for item in items do
        let record := item.decoded.record
        if record.type == .abort && losers.contains record.txId then
          hasAbort := hasAbort.insert record.txId
        if touchesPage record && losers.contains record.txId then
          loserPages := loserPages.insert record.pageId
    let scanner2 ← reader.scannerFrom undoFloor
    match ← collectItems scanner2 #[] with
    | .error e => return .error e
    | .ok items =>
      for item in items do
        let record := item.decoded.record
        if touchesPage record && loserPages.contains record.pageId then
          let list := (pageRecords.get? record.pageId).getD #[]
          pageRecords := pageRecords.insert record.pageId
            (list.push (item.lsn, record))
          if record.type == .pageImage && losers.contains record.txId &&
              OverflowPage.isOverflowImage record.pageImage &&
              OverflowPage.kind record.pageImage != kChainKindVersion then
            -- Version batch pages are EXCLUDED from the
            -- candidate set (06 section 5.3, case 1): a loser's
            -- batch may hold committed versions, so its pages
            -- are never freed wholesale — the loser's own
            -- records inside are removed by the key-level undo
            -- (a batch copy), and a batch emptied that way is
            -- unlinked and quarantined by that same process.
            loserChainPages := loserChainPages.insert record.pageId
              record.pageImage
  -- Undo anchors: the pre-redo disk image of each loser page,
  -- captured BEFORE redo modifies anything. A page whose fetch
  -- fails here is torn or missing — it then has no disk anchor
  -- and the rebuild must start from a PageImage (or fail).
  let mut diskAnchor : Std.TreeMap PageId Anchor := ∅
  for (page, _) in pageRecords.toList do
    let mut anchor : Anchor := {}
    match ← pool.fetch page .read with
    | .error _ => pure ()
    | .ok guard =>
      let bytes ← guard.bytes
      guard.release
      anchor := { present := true, image := bytes,
                  stamp := TreePage.pageLsnOf bytes }
    diskAnchor := diskAnchor.insert page anchor
  -- ---- Redo: repeat history from the DPT's minimum recLSN.
  let redoScanner ← reader.scannerFrom analysis.redoStartLsn
  match ← collectItems redoScanner #[] with
  | .error e => return .error e
  | .ok items =>
    for item in items do
      let record := item.decoded.record
      if !touchesPage record then continue
      match analysis.dpt.get? record.pageId with
      | none => continue
      | some recLsn =>
        if item.lsn < recLsn then continue
        match ← applyForward db item.lsn record with
        | .error e => return .error e
        | .ok applied =>
          if applied then
            result := { result with redoCount := result.redoCount + 1 }
  -- ---- Undo, part 1: reconstruct each loser record's
  -- key-level effect. For every loser page, replay its record
  -- list from the OLDEST anchor — the earliest of the pre-redo
  -- disk image (at its stamp) and the list's PageImages (at
  -- their LSNs) — parsing the leaf cells before and after each
  -- loser Update. The oldest anchor matters: a page written
  -- back before the crash can already contain a loser's change
  -- (its record sits below the disk stamp), and only an anchor
  -- older than that record — in practice the FPI PageImage the
  -- change's epoch began with — lets the replay see the change
  -- happen. The list reaches back to the losers' first records
  -- (see undo_floor above), so a page re-dirtied across a
  -- checkpoint contributes every epoch's records and
  -- epoch-opening PageImages, not just the latest epoch's.
  -- Records at or below the anchor are already reflected in
  -- it; a loser Update on a page that is not a leaf at that
  -- point is structural and has no key effect.
  let mut keyChanges : Std.TreeMap Lsn (Array KeyChange) := ∅
  for (page, list) in pageRecords.toList do
    let mut state : PageImage := zeroPage
    let mut stateLsn : Lsn := 0
    let mut haveAnchor := false
    if let some anchor := diskAnchor.get? page then
      if anchor.present then
        state := anchor.image
        stateLsn := anchor.stamp
        haveAnchor := true
    for (lsn, record) in list do
      if record.type == .pageImage &&
          (!haveAnchor || lsn < stateLsn) then
        state := record.pageImage
        stateLsn := lsn
        haveAnchor := true
    if haveAnchor then
      for (lsn, record) in list do
        if lsn <= stateLsn then continue
        let reconstruct := record.type == .update &&
          record.txId != 0 && losers.contains record.txId &&
          TreePage.type state == .leaf
        let chainsBefore := if reconstruct then leafChainsOf state
                            else #[]
        if record.type == .pageImage ||
            record.type == .pageRewrite then
          state := record.pageImage
        else if record.type == .update || record.type == .clr then
          match spliceSpans state record.spans true with
          | .error e => return .error e
          | .ok spliced => state := spliced
        state := TreePage.setPageLsn state lsn
        if reconstruct then
          let chainsAfter := leafChainsOf state
          let mut changes : Array KeyChange := #[]
          for (group, chainAfter) in chainsAfter do
            let beforeEntry := chainsBefore.find?
              (fun (g, _) => g == group)
            if let some (_, chainBefore) := beforeEntry then
              if chainBefore == chainAfter then continue
            -- The record changed this group (or the group is
            -- new on this page): undo needs the full key. The
            -- group's chain is still live in the post-redo tree
            -- (leafChainsOf's note), so materialising it here
            -- is sound.
            let descriptor : KeyDescriptor :=
              { stored := group.stored,
                totalLength := group.totalLength,
                chainHead := group.chainHead }
            match ← chains.materialise descriptor with
            | .error e => return .error e
            | .ok key =>
              let chainBefore := (beforeEntry.map (·.2)).getD #[]
              changes := changes ++
                diffChains key record.txId chainBefore chainAfter
          -- Keys only in chainsBefore moved off this page in a
          -- split: no change (diffChains says the same, but
          -- there is no after-chain to diff against).
          if !changes.isEmpty then
            keyChanges := keyChanges.insert lsn changes
  -- ---- Undo, part 2: the chain walk (04 section 6.1's global
  -- order). Loser Updates with a reconstructed key effect are
  -- undone through the tree as the walk reaches them; the CLRs
  -- the sink appends carry the walk's progress (their
  -- undoNextLSN is the undone record's prevLSN), so a crash
  -- here resumes exactly where this walk stopped — the resumed
  -- walk re-derives the same key changes, finds the ones
  -- already undone to be no-ops, and continues.
  if !losers.isEmpty then
    let mut nextOf : Std.TreeMap TxId Lsn := ∅
    let mut lastOf : Std.TreeMap TxId Lsn := ∅
    let mut heap : Array (Lsn × TxId) := #[]
    for tx in losers.toList do
      let state := (analysis.att.get? tx).get!
      nextOf := nextOf.insert tx state.undoNextLsn
      lastOf := lastOf.insert tx state.lastLsn
      if state.undoNextLsn != 0 then
        heap := heap.push (state.undoNextLsn, tx)
    while !heap.isEmpty do
      let (entry, heapRest) := (popMaxEntry heap).get!
      heap := heapRest
      let (lsn, tx) := entry
      if (nextOf.get? tx).getD 0 != lsn then
        continue  -- stale heap entry
      let current ← match ← readRecordAt reader lsn with
        | .error e => return .error e
        | .ok record => pure record
      if current.txId != tx then
        return .error { error := .corrupt }
      let mut next : Lsn := 0
      match current.type with
      | .clr =>
        next := current.undoNextLsn
      | .pageImage | .pageRewrite =>
        next := current.prevLsn
      | .abort =>
        hasAbort := hasAbort.insert tx
        next := current.prevLsn
      | .update =>
        next := current.prevLsn
        if let some changes := keyChanges.get? lsn then
          -- Undo this record's key changes through the tree, in
          -- reverse order, each with a CLR sink chained to this
          -- record's prevLSN. A change whose effect is already
          -- absent (a previous recovery's undo, interrupted) is
          -- reported by the version primitives as "already in
          -- the end state" — completion, not failure — and the
          -- fallback CLR below still advances the chain.
          let lastRef ← IO.mkRef ((lastOf.get? tx).getD 0)
          for change in changes.reverse do
            let (sink, sinkState) ←
              mkRecoveryUndoSink db tx lastRef current.prevLsn
            match change.kind with
            | .removeVersion =>
              match ← tree.eraseVersion change.key change.tx sink with
              | .error e => return .error e
              | .ok _ => pure ()
            | .clearDeleter =>
              match ← tree.clearDeleter change.key change.tx sink with
              | .error e => return .error e
              | .ok _ => pure ()
            | .restoreValue =>
              match ← tree.rewriteVersionValue change.key change.tx
                  change.value sink with
              | .error e => return .error e
              | .ok () => pure ()
            let sinkFlags ← sinkState.get
            if !sinkFlags.wroteClr then
              let fallback : LogRecord :=
                { type := .clr, pageId := current.pageId,
                  undoNextLsn := current.prevLsn }
              match ← appendUndoRecord db tx lastRef fallback with
              | .error e => return .error e
              | .ok _ => pure ()
            if sinkFlags.splitHappened then
              -- Close the nested top action the undo's own split
              -- opened (03 section 2.6): a dummy CLR of
              -- transaction 0.
              let dummy : LogRecord :=
                { type := .clr, pageId := 0, undoNextLsn := 0 }
              match ← db.appendLogRecord dummy with
              | .error e => return .error e
              | .ok _ => pure ()
          lastOf := lastOf.insert tx (← lastRef.get)
      | _ =>
        -- A Commit/End/checkpoint record inside a loser's
        -- chain: the log contradicts itself.
        return .error { error := .corrupt }
      nextOf := nextOf.insert tx next
      if next != 0 then heap := heap.push (next, tx)
    -- Backstop sweep (design-mvcc/01 section 8): remove every
    -- surviving cell that names a loser, wherever it sits. The
    -- per-record reconstruction cannot see a version born
    -- directly into a split sibling page (its birth record is a
    -- PageImage, not a loser Update), nor an effect baked into
    -- the earliest surviving anchor of a torn page; the sweep
    -- catches both by construction. Removals run before clears,
    -- and a clear that finds its cell already removed reports
    -- the end state as success — the two passes cannot
    -- conflict. Erasure and clearing never split, so the sink's
    -- structural path stays unused here. The undo target is 0:
    -- these compensations belong to no single record's chain
    -- step, and the losers' End records below close their chains
    -- regardless.
    let removals ← IO.mkRef (#[] : Array (ByteArray × TxId))
    let clears ← IO.mkRef (#[] : Array (ByteArray × TxId))
    let batchError ← IO.mkRef (none : Option ErrorState)
    let visit : Tree.ScanChainsVisitor := fun key chain => do
      for cell in chain do
        if losers.contains cell.creator then
          removals.modify (·.push (key, cell.creator))
        else if cell.deleter != 0 && losers.contains cell.deleter then
          clears.modify (·.push (key, cell.deleter))
      -- The sweep searches the LOGICAL chain (04 section 6.3):
      -- a loser's version or mark can equally sit in a spill
      -- batch behind the segment — the batch copy in
      -- erase_version / clear_deleter below compensates it
      -- there.
      if !chain.isEmpty && chain.back!.versionChainHead != 0 then
        let mut head := chain.back!.versionChainHead
        while head != 0 do
          match ← chains.readBatch head with
          | .error e =>
            batchError.set (some e)
            return false
          | .ok batch =>
            for record in batch.records do
              if losers.contains record.creator then
                removals.modify (·.push (key, record.creator))
              else if record.deleter != 0 &&
                  losers.contains record.deleter then
                clears.modify (·.push (key, record.deleter))
            head := batch.previousBatchHead
      return true
    match ← tree.scanChains ByteArray.empty ByteArray.empty visit with
    | .error e => return .error e
    | .ok _ => pure ()
    if let some e := ← batchError.get then
      return .error e
    for (key, owner) in ← removals.get do
      let lastRef ← IO.mkRef ((lastOf.get? owner).getD 0)
      let (sink, _) ← mkRecoveryUndoSink db owner lastRef 0
      match ← tree.eraseVersion key owner sink with
      | .error e => return .error e
      | .ok _ => pure ()
      lastOf := lastOf.insert owner (← lastRef.get)
    for (key, owner) in ← clears.get do
      let lastRef ← IO.mkRef ((lastOf.get? owner).getD 0)
      let (sink, _) ← mkRecoveryUndoSink db owner lastRef 0
      match ← tree.clearDeleter key owner sink with
      | .error e => return .error e
      | .ok _ => pure ()
      lastOf := lastOf.insert owner (← lastRef.get)
    -- Reclaim the losers' unreferenced overflow chains now that
    -- undo is complete (design-mvcc/06 section 5.4): the
    -- reference scan inside reads the post-undo tree, so a
    -- chain any surviving cell still names is kept.
    freeUnreferencedLoserChains db loserChainPages
    -- Close the losers: Abort (when the chain holds none) and
    -- End for each, chained from their last walked record.
    for tx in losers.toList do
      let lastRef ← IO.mkRef ((lastOf.get? tx).getD 0)
      if !hasAbort.contains tx then
        match ← appendUndoRecord db tx lastRef { type := .abort } with
        | .error e => return .error e
        | .ok _ => pure ()
      match ← appendUndoRecord db tx lastRef { type := .«end» } with
      | .error e => return .error e
      | .ok _ => pure ()
  -- Winners that were Committing get their missing End.
  for (tx, state) in analysis.att.toList do
    if state.status != .committing then continue
    let lastRef ← IO.mkRef state.lastLsn
    match ← appendUndoRecord db tx lastRef { type := .«end» } with
    | .error e => return .error e
    | .ok _ => pure ()
  -- The recovery-end checkpoint (04 section 6.4): makes the
  -- recovered state the new restart point and sets the FPI
  -- reference point for the session that follows.
  match ← db.takeCheckpoint false with
  | .error e => return .error e
  | .ok () => return .ok result

end JomoDB
