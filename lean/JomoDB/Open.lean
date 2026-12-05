/-
Open — port of the open procedures of `src/core/db_inner.cpp`
(the statics `DbInner::create` / `DbInner::open_existing` with
their file-local helpers) and of the public entry path of
`src/core/jomodb.cpp` (`Db::open` / `Db::open_with_options`).

`DbInner.new` (in `JomoDB/Db.lean`) is the constructor-side
assembly; this module is everything around it: option checks
and configuration discovery, the fresh-file writer, meta-page
selection and the both-copies-invalid ladder of 03 section
6.5, analysis and recovery dispatch, FSM seeding, and the
scheduler start that ends every successful open.

The public `Db` handle of jomodb.cpp lands at the bottom of
this module, over `openDatabase`: it cannot live in
`JomoDB/Db.lean` (which this module imports), and this is
jomodb.cpp's own module in the mapping. See PORTING.md for
the representation notes.
-/
import JomoDB.Db

namespace JomoDB

-- ------------------------------------------------------------------
-- File-local helpers of db_inner.cpp
-- ------------------------------------------------------------------

/-- The created-with version recorded in a fresh (or
ladder-reconstructed) meta page: the library version encoded
as `(major << 32) | minor` in the meta page's 8-byte field
(db_inner.cpp's file-local `kCreatedWithVersion`). -/
private def kCreatedWithVersion : UInt64 :=
  (kVersionMajor.toNat.toUInt64 <<< 32) |||
    kVersionMinor.toNat.toUInt64

/-- The option sanity check of the two-argument open entry
points (db_inner.cpp's file-local `check_options`): a zero
frame count is the one invalid `Options`. -/
private def checkOptions (options : Options) : Result Unit :=
  if options.frame_count == 0 then
    .error { error := .invalidArgument }
  else
    .ok ()

/-- The `LoadedConfig` the two-argument open entry points run
with (db_inner.cpp's file-local `defaults_loaded`): the
compiled-in defaults, with the Options frame count stamped in
— the public path's precedence rule of 00 section 4.3,
applied uniformly so DbInner only ever reads the Config. -/
def defaultsLoaded (options : Options) : LoadedConfig :=
  { config := { Config.defaults with
                frame_count := options.frame_count },
    source := "" }

/-- The open-time spill cleanup of 07 section 8, run by both
open paths before anything else touches the database: every
leftover spill file of a previous crashed open at this path
is unlinked after its header check (a candidate failing the
check is left alone and noted). The C++ runs it over a
temporary text log built from the loaded configuration,
whose destructor closes it at scope end; here the temporary
log is opened, used, and closed explicitly. -/
private def cleanupSpillAtOpen (path : String)
    (loaded : LoadedConfig) : IO Unit := do
  let spillLog ←
    TextLog.open (TextLogSettings.fromConfig loaded.config)
  cleanupSpillFiles path (some spillLog)
  spillLog.close

/-- Initializes a fresh DB file (the create path): both meta
copies first — generation 0 in copy A, generation 1 in copy
B, so the file is born with the A/B protocol already in
force — then the empty root leaf at the first tree page.
Returns the meta state the caller opens with (generation 1,
held by copy B). The caller syncs; nothing here is durable
until it does. -/
private def writeFreshDatabase (dbFile : File)
    (nextTxId : UInt64) (segmentSize : UInt64) :
    IO (Result MetaPage) := do
  let base : MetaPage :=
    { rootPageId := kFirstTreePageId
      pageCount := kFirstTreePageId + 1  -- two meta copies + root
      nextTxId := nextTxId
      logSegmentSize := segmentSize
      createdWithVersion := kCreatedWithVersion }
  match ← dbFile.writeAt (kMetaCopyAPageId * kPageSize.toUInt64)
      (encodeMetaPage { base with generation := 0 }) with
  | .error e => return .error e
  | .ok () => pure ()
  match ← dbFile.writeAt (kMetaCopyBPageId * kPageSize.toUInt64)
      (encodeMetaPage { base with generation := 1 }) with
  | .error e => return .error e
  | .ok () => pure ()
  let rootImage := TreePage.sealChecksum
    (TreePage.init .leaf 0 (default : KeyDescriptor))
  match ← dbFile.writeAt (kFirstTreePageId * kPageSize.toUInt64)
      rootImage with
  | .error e => return .error e
  | .ok () => pure ()
  return .ok { base with generation := 1 }

namespace DbInner

-- ------------------------------------------------------------------
-- Create (db_inner.cpp's DbInner::create)
-- ------------------------------------------------------------------

/-- Creates a fresh database at `path` (the C++ three-argument
`create`; the C++'s `options` parameter is unused there — the
effective settings all live in `loaded`). The database is
born with a completed initial checkpoint as its restart
point. -/
def create (path : String) (loaded : LoadedConfig) :
    IO (Result DbInner) := do
  if loaded.config.frame_count == 0 then
    return .error { error := .invalidArgument }
  -- The segment size is creation-time configuration (00
  -- section 4.4): it is recorded in the meta page and
  -- verified at every later open. It must at least hold a
  -- whole-page-image record — the same floor open_existing
  -- applies to a meta page's recorded value.
  let segmentSize := loaded.config.wal_segment_size_bytes
  if segmentSize < 2 * kPageSize.toUInt64 then
    return .error { error := .invalidArgument }
  -- Spill leftovers of a previous, crashed open at this path
  -- are unlinked before anything is created (07 section 8):
  -- a fresh database starts its transaction IDs at 1, so a
  -- surviving spill file could otherwise collide with this
  -- open's first spilling transaction.
  cleanupSpillAtOpen path loaded
  let dbFile ← match ← File.open path (oRdWr + oCreat) with
    | .error e => return .error e
    | .ok f => pure f
  let metaPage ← match ← writeFreshDatabase dbFile 1 segmentSize with
    | .error e => return .error e
    | .ok m => pure m
  match ← dbFile.sync with
  | .error e => return .error e
  | .ok () => pure ()
  let inner ← DbInner.new (DiskManager.mk dbFile)
    loaded.config.frame_count.toNat metaPage .b path
    metaPage.logSegmentSize 0 1 loaded
  match ← inner.log.stickyError with
  | some e => return .error e
  | none => pure ()
  -- The root's FSM entry is registered BEFORE the initial
  -- checkpoint, so the checkpoint's FsmSnapshot already
  -- carries it (design-mvcc/05 section 7): a created
  -- database's root is its only page, an empty leaf, and the
  -- entry is computed from its image like any other.
  let rootId ← inner.rootPageId
  match ← inner.pool.fetch rootId .read with
  | .error e => return .error e
  | .ok guard =>
    let image ← guard.bytes
    inner.noteTreePage rootId image
    guard.release
  -- The initial checkpoint: a created database is born with a
  -- completed checkpoint as its restart point (Begin/End
  -- records at the head of the log, meta page published with
  -- their LSN), which is also what makes the FPI trigger fire
  -- for the first modification of every page (03 section 3.1:
  -- each page's stamp, 0, is older than the checkpoint end).
  match ← inner.takeCheckpoint false with
  | .error e => return .error e
  | .ok () => pure ()
  inner.logOpenLine
  -- The scheduler starts last (00 section 6.1): its tasks
  -- assume a fully open database.
  inner.startScheduler
  -- The real vacuum task replaces the placeholder
  -- registration startScheduler installed (05 section 6).
  registerVacuumTask inner.vacuumDb
  return .ok inner

/-- The two-argument `create` (C++ `DbInner::create(path,
options)`): the option check, then creation over the
compiled-in defaults with the Options frame count stamped
in. -/
def createWithOptions (path : String) (options : Options) :
    IO (Result DbInner) := do
  match checkOptions options with
  | .error e => return .error e
  | .ok () => create path (defaultsLoaded options)


-- ------------------------------------------------------------------
-- Open existing (db_inner.cpp's DbInner::open_existing)
-- ------------------------------------------------------------------

/-- Opens the existing database at `path` (the C++
three-argument `open_existing`; its `options` parameter is
unused there — the effective settings all live in `loaded`).
Runs analysis and, unless the clean-shutdown fast path
applies, recovery, then the open-time FSM correction. -/
def openExisting (path : String) (loaded : LoadedConfig) :
    IO (Result DbInner) := do
  if loaded.config.frame_count == 0 then
    return .error { error := .invalidArgument }
  -- Open-time spill cleanup (07 section 8): before recovery
  -- runs — recovery never reads spill files — every leftover
  -- spill file of a previous crashed open is unlinked, after
  -- its header check; a candidate that fails the check is
  -- left alone and noted in the text log.
  cleanupSpillAtOpen path loaded
  let dbFile ← match ← File.open path oRdWr with
    | .error e => return .error e
    | .ok f => pure f
  let dbSize ← match ← dbFile.size with
    | .error e => return .error e
    | .ok s => pure s
  if dbSize < kPageSize.toUInt64 ||
      dbSize % kPageSize.toUInt64 != 0 then
    -- File geometry: a page-multiple size is a precondition
    -- of the page layer itself, not something recovery
    -- adjudicates.
    return .error { error := .corrupt }
  let filePages := dbSize / kPageSize.toUInt64
  -- Load the meta page: read both copies and select the
  -- valid one with the higher generation (03 section 6.5,
  -- rung 1). One torn copy is an expected, costless case —
  -- the other copy serves. A file too small to hold copy B
  -- (a version-1 file's second page is its root leaf, not a
  -- meta copy) simply leaves copy B's image zeroed, which
  -- never validates.
  let copyA ← match ← dbFile.readAt
      (kMetaCopyAPageId * kPageSize.toUInt64) kPageSize with
    | .error e => return .error e
    | .ok img => pure img
  let mut copyB : PageImage := zeroPage
  if filePages >= 2 then
    match ← dbFile.readAt
        (kMetaCopyBPageId * kPageSize.toUInt64) kPageSize with
    | .error e => return .error e
    | .ok img => copyB := img
  let selection := selectMetaPage copyA copyB
  -- The segment geometry comes from the meta page (03
  -- section 6.2: it is creation-time-only, recorded there
  -- precisely so an open does not have to trust
  -- configuration). With no valid meta copy the ladder below
  -- has to guess the geometry to read the segment files
  -- with: when a config file was actually supplied or
  -- discovered for this open, its wal.segment_size_bytes is
  -- the operator's statement of how the database was created
  -- and is tried first; only with no file read does the
  -- ladder fall back to the compiled-in creation default.
  -- (With a valid meta copy the file's value is instead
  -- CHECKED against the recorded one, just below.)
  let segmentSize : UInt64 :=
    if selection.anyValid then
      selection.metaPage.logSegmentSize
    else if !loaded.source.isEmpty then
      loaded.config.wal_segment_size_bytes
    else
      kLogSegmentSize
  if selection.anyValid && !loaded.source.isEmpty &&
      loaded.config.wal_segment_size_bytes !=
        selection.metaPage.logSegmentSize then
    -- A configuration file was read for this open and it
    -- names a different segment geometry than the database
    -- was created with. Honouring it would renumber every
    -- LSN (03 section 6.2), and silently ignoring a file the
    -- operator supplied would break the config strictness
    -- principle (00 section 4.1) — so the open fails. With
    -- no file read (the compiled-in defaults), the meta
    -- page's recorded value simply wins, as 00 section 4.4
    -- prescribes for existing databases.
    return .error { error := .corrupt }
  if segmentSize < 2 * kPageSize.toUInt64 then
    -- A segment must hold at least one whole-page-image
    -- record (03 section 5.2); anything smaller cannot be a
    -- geometry this library wrote.
    return .error { error := .corrupt }
  let reader ← match ← LogReader.open path segmentSize with
    | .error e => return .error e
    | .ok r => pure r
  let mut metaPage : MetaPage := selection.metaPage
  let mut metaCopy : MetaCopy := .b
  let mut ladder := false
  if selection.anyValid then
    metaPage := selection.metaPage
    metaCopy := selection.newestCopy
  else
    -- Both copies invalid — also how a version-1 file
    -- presents (03 section 6.1: rejected, not migrated). The
    -- ladder of 03 section 6.5: reconstruct the restart
    -- state from the last EndCheckpoint in the retained
    -- segments; if the log holds none, there is nothing to
    -- stand on.
    let found ← match ← findLastEndCheckpoint reader with
      | .error e => reader.close; return .error e
      | .ok f => pure f
    let (ckptLsn, ckpt) ← match found with
      | none => reader.close; return .error { error := .corrupt }
      | some pair => pure pair
    -- (nextTxId starts at 1 here; the seed below raises it
    -- past the largest ID the analysis saw.)
    metaPage :=
      { rootPageId := ckpt.rootPageId
        pageCount := ckpt.pageCount
        nextTxId := 1
        lastCheckpointLsn := ckptLsn
        redoStartLsn := ckpt.redoStartLsn
        logStartLsn := reader.firstLsn
        logSegmentSize := segmentSize
        fsmSnapshotLsn := 0
        createdWithVersion := kCreatedWithVersion
        cleanShutdown := false
        logEndAtShutdown := 0
        generation := 0 }
    ladder := true
  -- A crash may have lost the last meta publish: the
  -- effective page count is the larger of the meta's and the
  -- file's (03 section 6.2 — the fields are conservative in
  -- this sense even when the winning copy is one publish
  -- stale).
  if filePages > metaPage.pageCount then
    metaPage := { metaPage with pageCount := filePages }
  if metaPage.rootPageId < kFirstTreePageId ||
      metaPage.rootPageId >= metaPage.pageCount then
    -- Structural inconsistency in a checksum-valid restart
    -- state: corruption, not a torn page.
    reader.close
    return .error { error := .corrupt }
  -- The FSM snapshot the meta page names (05 section 7),
  -- read now, while the reader is at hand: the chunk set at
  -- meta.fsm_snapshot_lsn, validated against the completeness
  -- rule of 03 section 2.6 by the loader. Any shortfall
  -- leaves `fsmSnapshot` empty — the open-time correction
  -- below then runs as the pure rebuild, and no harm is done
  -- beyond the walk's cost. (The ladder path zeroed the field
  -- above, so a reconstructed meta page never names a
  -- snapshot.)
  let mut fsmSnapshot : Option (Array FsmEntry) := none
  if metaPage.fsmSnapshotLsn != 0 then
    fsmSnapshot ← loadFsmSnapshot reader metaPage.fsmSnapshotLsn
      metaPage.pageCount
  -- Analysis (04 sections 4.1 and 8): the EndCheckpoint the
  -- meta page names is verified by a direct positioned read
  -- at its LSN; on the clean-shutdown fast path that record
  -- and the stream size are all that is read, and otherwise
  -- the seeded scan runs from that checkpoint's begin LSN to
  -- the torn tail, which is also where the valid log end
  -- comes from — the retained log before the begin LSN is
  -- never walked. Only a database with no usable checkpoint
  -- is scanned from the retained log's start. Analysis also
  -- finds the valid prefix end the log manager resumes
  -- appending at.
  let analysis ← match ← analyzeLog reader metaPage with
    | .error e => return .error e
    | .ok a => pure a
  -- Transaction IDs must never repeat while their records are
  -- retained: seed past both the meta counter and the largest
  -- ID the analysis saw (04 section 3).
  let txIdSeed := max metaPage.nextTxId (analysis.maxTxId + 1)
  let inner ← DbInner.new (DiskManager.mk dbFile)
    loaded.config.frame_count.toNat metaPage metaCopy path
    segmentSize analysis.validLogEnd txIdSeed loaded
  match ← inner.log.stickyError with
  | some e => reader.close; return .error e
  | none => pure ()
  -- Recovery's undo writes FPIs against the PREVIOUS
  -- checkpoint's end until the recovery-end checkpoint
  -- replaces it (03 section 3.1).
  inner.noteCheckpointEnd metaPage.lastCheckpointLsn
  -- The loaded FSM snapshot goes in BEFORE recovery runs, so
  -- recovery's own registrations (its sink's page
  -- publications, its loser-chain frees) land in the map the
  -- correction pass below then rebuilds over.
  if let some entries := fsmSnapshot then
    inner.fsm.install entries
  let mut recoveryCounts : RecoveryResult := {}
  if !analysis.fastPath then
    match ← runRecovery inner.recoveryDb reader analysis with
    | .error e => reader.close; return .error e
    | .ok counts => recoveryCounts := counts
    if ladder then
      -- The ladder promises both meta copies rewritten (03
      -- section 6.5): the recovery-end checkpoint's publish
      -- wrote one; this writes the other with the same
      -- content.
      match ← inner.republishMeta with
      | .error e => return .error e
      | .ok () => pure ()
  -- The reader's work is done (analysis and recovery are
  -- its only consumers in the open): close its cached
  -- segment files rather than leaking their descriptors
  -- for the life of the process — one per segment read,
  -- per open.
  reader.close
  -- The recovery summary of 00 section 5.3: one line per
  -- open, on the fast path too (its counts are zero and
  -- analysis covered no log bytes — the directly read
  -- checkpoint record of 04 section 8 is the whole of its
  -- work).
  let analysisBytes : UInt64 :=
    if analysis.fastPath then 0
    else analysis.validLogEnd - analysis.scanStartLsn
  inner.textLog.info "recovery"
    ("recovered restart_lsn=" ++ toString analysis.redoStartLsn ++
      " analysis_bytes=" ++ toString analysisBytes ++
      " redo_count=" ++ toString recoveryCounts.redoCount ++
      " undo_count=" ++ toString recoveryCounts.undoCount)
  -- The open-time FSM correction (05 section 7): rebuild the
  -- entry array by reachability from the root, over whatever
  -- the snapshot load installed. It runs on the fast path too
  -- — there it is the only validation the map gets before
  -- allocation starts trusting its Free entries.
  match ← inner.rebuildFsm fsmSnapshot.isSome with
  | .error e => return .error e
  | .ok () => pure ()
  -- Quarantined pages the loaded state carried over the
  -- restart rejoin the epoch machinery with release point 0
  -- (see seedQuarantineFromFsm in Db.lean).
  inner.seedQuarantineFromFsm
  -- The root page is the one page every session needs:
  -- verify it survived (or was repaired by redo) before
  -- handing the database out. A checksum failure here is a
  -- torn page no PageImage covers — Error::Corrupt (03
  -- section 3.2). The guard is held to the end, as the
  -- C++'s RAII guard is.
  match ← inner.pool.fetch metaPage.rootPageId .read with
  | .error e => return .error e
  | .ok rootGuard =>
    inner.logOpenLine
    -- The scheduler starts last (00 section 6.1): its tasks
    -- assume a fully open, recovered database.
    inner.startScheduler
    -- The real vacuum task replaces the placeholder
    -- registration startScheduler installed (05 section 6).
    registerVacuumTask inner.vacuumDb
    rootGuard.release
    return .ok inner

/-- The two-argument `open_existing` (C++ `DbInner::
open_existing(path, options)`): the option check, then the
open over the compiled-in defaults with the Options frame
count stamped in. -/
def openExistingWithOptions (path : String) (options : Options) :
    IO (Result DbInner) := do
  match checkOptions options with
  | .error e => return .error e
  | .ok () => openExisting path (defaultsLoaded options)

end DbInner

-- ------------------------------------------------------------------
-- The public entry path (src/core/jomodb.cpp)
-- ------------------------------------------------------------------

/-- Whether any WAL segment file for `path` is present in its
directory: a name of exactly the database's file name plus
`.wal.` plus ten digits (jomodb.cpp's scan; the legacy lone
`<path>.wal` file is checked by the caller). A directory that
cannot be listed yields no entries, as the C++'s error-code
iterator does. -/
private def walSegmentPresent (path : String) : IO Bool := do
  let dbPath := System.FilePath.mk path
  let dir := match dbPath.parent with
    | some p => if p.toString.isEmpty then "." else p.toString
    | none => "."
  let namePrefix := dbPath.fileName.getD "" ++ ".wal."
  let prefixBytes := namePrefix.toByteArray.size
  let entries ← try
      System.FilePath.readDir dir
    catch _ => pure #[]
  for entry in entries do
    let name := entry.fileName
    let nameBytes := name.toByteArray
    if nameBytes.size == prefixBytes + 10 &&
        name.startsWith namePrefix then
      let digits := nameBytes.extract prefixBytes nameBytes.size
      let mut allDigits := true
      for i in [0:digits.size] do
        let b := digits[i]!
        if b < 48 || 57 < b then allDigits := false
      if allDigits then return true
  return false

/-- `Db::open_with_options` of jomodb.cpp, minus the `Db`
handle wrap (the handle is at the bottom of this module):
existence
adjudication, configuration discovery, the frame-count
stamp, and dispatch to `DbInner.create` / `DbInner.
openExisting`. `Db::open(path)` is this with the default
`Options`. -/
def openDatabase (path : String) (options : Options) :
    IO (Result DbInner) := do
  let dbExists ← System.FilePath.pathExists ⟨path⟩
  -- The WAL is a set of segment files `<path>.wal.NNNNNNNNNN`
  -- (design-mvcc/03 section 5); the pair exists when the DB
  -- file and at least one segment do — or neither does (a
  -- fresh database). A lone legacy `<path>.wal` file also
  -- counts as "WAL exists": a version-1 pair then reaches the
  -- meta-page checks in openExisting and is rejected there
  -- (03 section 6.1) instead of being mistaken for a fresh
  -- database and overwritten.
  let mut walExists ←
    System.FilePath.pathExists ⟨path ++ ".wal"⟩
  if !walExists then
    walExists ← walSegmentPresent path
  -- Exactly one of the two exists: an inconsistent state
  -- (02 section 1).
  if dbExists != walExists then
    return .error { error := .corrupt }
  -- Configuration discovery (00 section 4.2): the explicit
  -- path from Options when one was given, else the `<db file
  -- path>.conf` sibling when it exists, else the compiled-in
  -- defaults. A file that is read but does not parse fails
  -- the open (00 section 4.1) — before any file is created,
  -- so a mistyped configuration never leaves a half-made
  -- database. (The loader's file:line message cannot cross
  -- this API — ErrorState carries no text — so only its code
  -- is reported.)
  let loaded ← match ← Config.loadForDatabase path
      (if options.config_path.isEmpty then none
       else some options.config_path) with
    | .error e =>
      return .error
        { error := match e.code with
            | .invalidArgument => .invalidArgument
            | .io => .io }
    | .ok l => pure l
  -- On the public path Options::frame_count takes precedence
  -- over the file's frame_count key (00 section 4.3): stamp
  -- it into the loaded configuration, which is the only thing
  -- DbInner reads.
  let loaded := { loaded with
    config := { loaded.config with
                frame_count := options.frame_count } }
  -- NOTE: when neither file exists this call creates the
  -- database. Two processes racing to create the same
  -- database are outside the design's scope — JomoDB is a
  -- single-process embedded library — so no cross-process
  -- creation lock is taken here.
  if dbExists then
    DbInner.openExisting path loaded
  else
    DbInner.create path loaded

-- ------------------------------------------------------------------
-- The public Db handle (jomodb.hpp, jomodb.cpp)
-- ------------------------------------------------------------------

/-- The database handle (C++ `Db`): a small copyable handle
over the shared internal state (decision D12) — here the
`DbInner` value itself, which is a structure of IO handles
and references, so copying the handle shares the instance
exactly as copying the C++ handle shares its `DbInner`
through the `shared_ptr`. Every operation is safe to call
from multiple threads, as in the C++ (07 section 4): the
components they reach are the synchronised ones of OD-I1. -/
structure Db where
  /-- The shared internal state (C++ `inner_`). -/
  inner : DbInner

namespace Db

/-- The transaction slice this handle's transactions run
over (DbInner's `txDb` builder): the assembly argument of
`Tx.ofParts` for the parts `begin` returns. -/
def txDb (db : Db) : TxDb := db.inner.txDb

/-- `Db::open_with_options`: existence adjudication,
configuration discovery, the frame-count stamp, and
dispatch to create / open-existing — `openDatabase` above,
wrapped in the handle. -/
def openWithOptions (path : String) (options : Options) :
    IO (Result Db) := do
  match ← openDatabase path options with
  | .error e => return .error e
  | .ok inner => return .ok { inner := inner }

/-- `Db::open`: `open_with_options` with the default
`Options` (jomodb.cpp). -/
def «open» (path : String) : IO (Result Db) :=
  openWithOptions path Options.defaults

/-- `Db::begin`: starts a transaction on this database.
Always succeeds on an open, healthy Db; `DbClosed` on a
closed (or closing) one, and the log manager's sticky error
once a WAL failure has poisoned the Db — `Tx.begin` over
the handle's slice, which is the C++ body step for step.

The C++ returns the `Tx` directly; the port's handle lives
in `Type 1`, so the IO phase returns its `Type` parts and
the caller assembles the handle purely, as with the
stream openers:

    match ← db.begin with
    | .ok parts => let tx := Tx.ofParts db.txDb parts
    | .error e => ...
-/
def begin (db : Db) : IO (Result Tx.BeginParts) :=
  Tx.begin db.inner.txDb

/-- `Db::shutdown`: the graceful shutdown protocol of 07
section 1 — the only public termination operation
(decision D17): stop the scheduler, enter the closing
state, abort every active transaction, verify none
remains, run the final checkpoint and publish the
clean-shutdown certificate, then close the files
(`DbInner.shutdown`). A successful shutdown is
idempotent; a failed one reports the first error
encountered, leaves the files open, and may be retried.
After shutdown, `begin` and every Tx operation return
`DbClosed`. There is no public close: the internal close
protocol is `DbInner.close`, reached through `destroy`. -/
def shutdown (db : Db) : IO (Result Unit) :=
  db.inner.shutdown

/-- The destructor's counterpart (~Db): when the last
handle is destroyed without a successful shutdown, the
internal close protocol runs best-effort instead
(force-roll-back, flush, file release; its errors are
discarded, as a destructor cannot report them). The port
tracks no last-handle refcount, so the fallback is
explicit: a caller that did not shut down calls `destroy`
where the C++ handle would go out of scope. After a
successful `shutdown` this is a no-op — shutdown marks
the close attempted, and the close protocol is idempotent
besides. -/
def destroy (db : Db) : IO Unit := do
  let _ ← db.inner.close

end Db

end JomoDB
