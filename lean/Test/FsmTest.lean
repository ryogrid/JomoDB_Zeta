/-
Port of `tests/fsm_test.cpp`: free space map tests
(design-mvcc/05, snapshot format in 03 section 2.6) —
allocation reusing freed pages before extending the file, the
FSM surviving a restart through the checkpoint's FsmSnapshot
records (a fixed point across two consecutive opens), the
open-time rebuild recovering leaked chain pages, the snapshot
chunk emitter/loader at its boundaries (every completeness-rule
violation of 03 section 2.6 rejected, and the loader over a
real log), and a torn snapshot set falling back to the rebuild.
Check-for-check correspondence with the C++ file.

Adaptations:
- The C++ fixture reaches `DbInner` through
  `DbInner::create` / `DbInner::open_existing` with `Options`;
  the port's equivalents are `DbInner.createWithOptions` /
  `DbInner.openExistingWithOptions`.
- The C++ crash in the leaked-chain scenario is the handle
  destructor's internal close; the port calls `DbInner.close`
  explicitly at the same point.
- `read_current_meta` reads the two meta copies through
  `JomoDB.File` positioned reads instead of `FILE*`/`fread`.
- The torn-snapshot corruption flips one byte through a
  positioned write (the C++ uses `fseek`/`fgetc`/`fputc`).
-/
import JomoDB.Api
import JomoDB.Config
import JomoDB.Page
import JomoDB.MetaPage
import JomoDB.File
import JomoDB.FreeSpaceMap
import JomoDB.OverflowChain
import JomoDB.LogManager
import JomoDB.LogRecord
import JomoDB.Db
import JomoDB.Open
import JomoDB.Tree
import Test.Harness

namespace Test.FsmTest

open JomoDB

private def scratchPath (name : String) : IO String :=
  Test.scratchPath "fsm" name

private def cleanup (base : String) : IO Unit := do
  removeDbFiles base
  removeQuiet (base ++ ".conf")
  removeQuiet (base ++ ".log")

/-- The C++ suite's `pattern`: byte i is (i * 31 + seed) & 0xFF. -/
private def pattern (n seed : Nat) : ByteArray :=
  ⟨(Array.range n).map fun i => ((i * 31 + seed) &&& 0xFF).toUInt8⟩

private def commitPut (h : Harness) (db : Db) (key : ByteArray)
    (val : ByteArray) : IO Unit := do
  match ← db.begin with
  | .error _ => check h false "fsm: begin for put"
  | .ok parts =>
    let tx := Tx.ofParts db.txDb parts
    match ← tx.put key val with
    | .ok () => check h true "fsm: put"
    | .error _ => check h false "fsm: put"
    match ← tx.commit with
    | .ok () => check h true "fsm: commit put"
    | .error _ => check h false "fsm: commit put"

private def committedGet (h : Harness) (db : Db) (key : ByteArray) :
    IO (Option ByteArray) := do
  match ← db.begin with
  | .error _ => check h false "fsm: begin for get"; return none
  | .ok parts =>
    let tx := Tx.ofParts db.txDb parts
    let value ← tx.get key
    match ← tx.commit with
    | .ok () => check h true "fsm: commit get"
    | .error _ => check h false "fsm: commit get"
    match value with
    | .ok v => return some v
    | .error _ => return none

/-- A PageChangeSink that publishes chain pages the way the
transaction layer's sink does (a tx-0 PageImage record, the
dirty-page-table note, the FSM registration), minus the
transaction bookkeeping this suite does not exercise. The tree
callbacks are not used by chain writing. (The C++
`PublishSink`.) -/
private def publishSink (inner : DbInner) : PageChangeSink where
  dataPageChanged := fun _ _ => return .ok ()
  structuralPageChanged := fun _ _ => return .ok ()
  pageCreated := fun guard => do
    let bytes ← guard.bytes
    let record : LogRecord :=
      { type := .pageImage, pageId := guard.pageId, pageImage := bytes }
    match ← inner.appendLogRecord record with
    | .error e => return .error e
    | .ok lsn =>
      inner.pool.notePageRecord guard.pageId lsn
      guard.markDirty
      inner.notePageKind guard.pageId .overflow .inUse
      return .ok ()

/-- The current meta page, read straight off the DB file (both
copies, the selection rule of 03 section 6.5). -/
private def readCurrentMeta (h : Harness) (base : String) :
    IO MetaPage := do
  match ← File.open base oRdOnly with
  | .error _ =>
    check h false "fsm: meta file opens"
    return {}
  | .ok f =>
    check h true "fsm: meta file opens"
    let ra ← f.readAt 0 kPageSize
    let rb ← f.readAt kPageSize.toUInt64 kPageSize
    f.close
    match ra, rb with
    | .ok a, .ok b =>
      check h true "fsm: meta copies read"
      let selection := selectMetaPage a b
      check h selection.anyValid "fsm: meta selection valid"
      return selection.metaPage
    | _, _ =>
      check h false "fsm: meta copies read"
      return {}

private def checkShutdown (h : Harness) (inner : DbInner)
    (msg : String) : IO Unit := do
  match ← inner.shutdown with
  | .ok () => check h true msg
  | .error _ => check h false msg

private def checkDbShutdown (h : Harness) (db : Db)
    (msg : String) : IO Unit := do
  match ← db.shutdown with
  | .ok () => check h true msg
  | .error _ => check h false msg

-- ------------------------------------------------------------------
-- Allocation reuses freed pages before extending the file.
-- ------------------------------------------------------------------
private def allocationReusesFreedPages (h : Harness) : IO Unit := do
  let base ← scratchPath "reuse"
  cleanup base
  match ← DbInner.createWithOptions base { frame_count := 64 } with
  | .error _ => check h false "fsm-reuse: create"
  | .ok inner =>
    check h true "fsm-reuse: create"
    let sink := publishSink inner
    let chains : OverflowChains := ⟨inner.chainDb⟩
    -- A 9,000-byte chain: three overflow pages (4,032 bytes of
    -- payload each). Fresh database, empty free set: the pages
    -- extend the file.
    let bytes := pattern 9000 7
    let written ← chains.writeChain sink.pageCreated kChainKindValue bytes
    check h written.result.isOk "fsm-reuse: chain written"
    match written.result with
    | .error _ => pure ()
    | .ok first =>
      let grown ← inner.pageCount
      checkEq h grown (first + 3) "fsm-reuse: file grew by the chain"
      for id in [first, first + 1, first + 2] do
        match ← inner.fsm.entry id with
        | some e =>
          check h (e.kind == .overflow && e.state == .inUse)
            s!"fsm-reuse: page {id} overflow in use"
        | none => check h false s!"fsm-reuse: page {id} has an entry"
      -- Free the chain: all three pages become Free, and the
      -- free set is exactly them.
      match ← chains.freeChain first with
      | .ok () => check h true "fsm-reuse: chain freed"
      | .error _ => check h false "fsm-reuse: chain freed"
      checkEq h (← inner.fsm.freePageCount) 3 "fsm-reuse: free count 3"
      for id in [first, first + 1, first + 2] do
        match ← inner.fsm.entry id with
        | some e =>
          check h (e.state == .free) s!"fsm-reuse: page {id} free"
        | none => check h false s!"fsm-reuse: page {id} still has an entry"
      -- The single allocator hands back the lowest freed page
      -- and the file does not grow.
      match ← inner.allocatePage with
      | .ok id => checkEq h id first "fsm-reuse: lowest page reused"
      | .error _ => check h false "fsm-reuse: allocate one"
      checkEq h (← inner.pageCount) grown "fsm-reuse: no growth (1)"
      -- The batch allocator takes the remaining two, lowest first.
      match ← inner.allocatePages 2 with
      | .ok ids =>
        check h (ids == #[first + 1, first + 2])
          "fsm-reuse: batch takes the remaining two"
      | .error _ => check h false "fsm-reuse: allocate batch"
      checkEq h (← inner.pageCount) grown "fsm-reuse: no growth (2)"
      checkEq h (← inner.fsm.freePageCount) 0 "fsm-reuse: free count 0"
      -- With the free set empty the allocator extends again.
      match ← inner.allocatePage with
      | .ok id => checkEq h id grown "fsm-reuse: extension resumes"
      | .error _ => check h false "fsm-reuse: allocate extension"
      checkEq h (← inner.pageCount) (grown + 1) "fsm-reuse: grew by one"
    checkShutdown h inner "fsm-reuse: shutdown"
  cleanup base

-- ------------------------------------------------------------------
-- The FSM survives restart via the checkpoint's snapshot.
-- ------------------------------------------------------------------
private def snapshotSurvivesRestart (h : Harness) : IO Unit := do
  let base ← scratchPath "restart"
  cleanup base
  let big := pattern 5000 21
  match ← Db.openWithOptions base Options.defaults with
  | .error _ => check h false "fsm-restart: open"
  | .ok db =>
    check h true "fsm-restart: open"
    commitPut h db (bytesOf "alpha") (bytesOf "one")
    commitPut h db (bytesOf "beta") big
    commitPut h db (bytesOf "alpha") (bytesOf "two")
    commitPut h db (bytesOf "gamma") (bytesOf "g")
    match ← db.begin with
    | .error _ => check h false "fsm-restart: begin delete"
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.delete_ (bytesOf "gamma") with
      | .ok () => check h true "fsm-restart: delete gamma"
      | .error _ => check h false "fsm-restart: delete gamma"
      match ← tx.commit with
      | .ok () => check h true "fsm-restart: commit delete"
      | .error _ => check h false "fsm-restart: commit delete"
    checkDbShutdown h db "fsm-restart: shutdown"
  let firstOpenRef ← IO.mkRef (#[] : Array FsmEntry)
  match ← DbInner.openExistingWithOptions base Options.defaults with
  | .error _ => check h false "fsm-restart: open_existing (1)"
  | .ok inner =>
    check h true "fsm-restart: open_existing (1)"
    -- The shutdown checkpoint named a snapshot.
    check h ((← inner.metaSnapshot).fsmSnapshotLsn != 0)
      "fsm-restart: snapshot named"
    let entries ← inner.fsm.entries
    firstOpenRef.set entries
    checkEq h entries.size (← inner.pageCount).toNat
      "fsm-restart: full coverage"
    -- The root's entry is a tree entry, in the tree.
    match ← inner.fsm.entry (← inner.rootPageId) with
    | some e =>
      check h ((e.kind == .treeLeaf || e.kind == .treeInternal) &&
               (e.state == .inTree || e.state == .empty))
        "fsm-restart: root entry"
    | none => check h false "fsm-restart: root entry"
    -- Beta's value chain is reached and InUse, both pages.
    let tree := Tree.new inner.treeDb
    let chainRef ← IO.mkRef (#[] : Array Tree.VersionInfo)
    match ← tree.visitChain (bytesOf "beta") (fun chain => chainRef.set chain) with
    | .ok () => check h true "fsm-restart: visit beta"
    | .error _ => check h false "fsm-restart: visit beta"
    let chain ← chainRef.get
    checkEq h chain.size 1 "fsm-restart: beta has one version"
    if chain.size == 1 then
      let chainHead := chain[0]!.valueChainHead
      check h (chainHead != kNoPage) "fsm-restart: beta value chained"
      match ← inner.fsm.entry chainHead with
      | some e =>
        check h (e.kind == .overflow && e.state == .inUse)
          "fsm-restart: chain head in use"
      | none => check h false "fsm-restart: chain head entry"
      match ← inner.pool.fetch chainHead .read with
      | .error _ => check h false "fsm-restart: fetch chain head"
      | .ok guard =>
        check h true "fsm-restart: fetch chain head"
        let img ← guard.bytes
        guard.release
        let next := OverflowPage.nextPage img
        check h (next != kNoPage) "fsm-restart: chain continues"
        match ← inner.fsm.entry next with
        | some e =>
          check h (e.kind == .overflow && e.state == .inUse)
            "fsm-restart: second chain page in use"
        | none => check h false "fsm-restart: second chain page entry"
    checkShutdown h inner "fsm-restart: shutdown (1)"
  match ← DbInner.openExistingWithOptions base Options.defaults with
  | .error _ => check h false "fsm-restart: open_existing (2)"
  | .ok inner =>
    check h true "fsm-restart: open_existing (2)"
    -- A second open lands on exactly the same entry array:
    -- snapshot load + reachability correction is a fixed point
    -- for an unchanged database.
    check h ((← inner.metaSnapshot).fsmSnapshotLsn != 0)
      "fsm-restart: snapshot named (2)"
    let entries ← inner.fsm.entries
    let firstOpen ← firstOpenRef.get
    check h (entries == firstOpen) "fsm-restart: fixed-point entries"
    checkShutdown h inner "fsm-restart: shutdown (2)"
  cleanup base

-- ------------------------------------------------------------------
-- The rebuild recovers leaked chain pages (06 section 5.3).
-- ------------------------------------------------------------------
private def rebuildRecoversLeakedChain (h : Harness) : IO Unit := do
  let base ← scratchPath "leaked"
  cleanup base
  let headRef ← IO.mkRef (kNoPage : PageId)
  let grownRef ← IO.mkRef (0 : UInt64)
  match ← DbInner.createWithOptions base { frame_count := 64 } with
  | .error _ => check h false "fsm-leaked: create"
  | .ok inner =>
    check h true "fsm-leaked: create"
    let sink := publishSink inner
    let chains : OverflowChains := ⟨inner.chainDb⟩
    -- A chain that is written and published but never
    -- referenced by any cell: the leak of 06 section 5.3.
    let written ← chains.writeChain sink.pageCreated kChainKindValue
      (pattern 9000 3)
    check h written.result.isOk "fsm-leaked: chain written"
    match written.result with
    | .ok head => headRef.set head
    | .error _ => pure ()
    grownRef.set (← inner.pageCount)
    -- No shutdown: the internal close is the crash (it takes
    -- no checkpoint).
    let _ ← inner.close
  let head ← headRef.get
  let grown ← grownRef.get
  match ← DbInner.openExistingWithOptions base Options.defaults with
  | .error _ => check h false "fsm-leaked: open_existing"
  | .ok inner =>
    check h true "fsm-leaked: open_existing"
    checkEq h (← inner.pageCount) grown "fsm-leaked: page count kept"
    -- The whole leaked chain is Free after the open's
    -- reachability rebuild — nothing references it.
    for id in [head, head + 1, head + 2] do
      match ← inner.fsm.entry id with
      | some e =>
        check h (e.state == .free) s!"fsm-leaked: page {id} free (fsm)"
      | none => check h false s!"fsm-leaked: page {id} fsm entry"
      match ← inner.pageKind id with
      | some e =>
        check h (e.state == .free) s!"fsm-leaked: page {id} free (kind)"
      | none => check h false s!"fsm-leaked: page {id} kind entry"
    -- And allocation reuses the lowest leaked page first.
    match ← inner.allocatePage with
    | .ok id => checkEq h id head "fsm-leaked: lowest leaked reused"
    | .error _ => check h false "fsm-leaked: allocate"
    checkEq h (← inner.pageCount) grown "fsm-leaked: no growth"
    checkShutdown h inner "fsm-leaked: shutdown"
  cleanup base

-- ------------------------------------------------------------------
-- Chunk emitter / loader boundaries (03 section 2.6).
-- ------------------------------------------------------------------

/-- The C++ suite's `view_of`: one chunk as the loader sees it. -/
private def viewOf (chunk : FsmChunkData) (index count : UInt32) :
    FsmChunkView :=
  { chunkIndex := index, chunkCount := count,
    finalChunk := index + 1 == count,
    firstPageId := chunk.firstPageId, entries := chunk.entries }

private def viewsOf (chunks : Array FsmChunkData) : Array FsmChunkView :=
  chunks.mapIdx fun i chunk =>
    viewOf chunk i.toUInt32 chunks.size.toUInt32

private def chunkBoundaries (h : Harness) : IO Unit := do
  -- The per-chunk budget: capped at 4,096 entries, and sized
  -- off half a segment below that.
  checkEq h (fsmSnapshotEntriesPerChunk (16 * 1024 * 1024)) 4096
    "fsm-chunks: per-chunk cap"
  checkEq h (fsmSnapshotEntriesPerChunk 8192) 672
    "fsm-chunks: per-chunk by size"
  -- Split/assemble round-trips over the boundary counts.
  for total in [0, 1, 2, 3, 5, 8] do
    let entries : Array FsmEntry := (Array.range total).map fun i =>
      { freeBytes := (100 + i).toUInt16, garbageBytes := i.toUInt16,
        kind := .overflow, state := .inUse }
    for per in [1, 2, 3] do
      let assembled := assembleFsmSnapshot
        (viewsOf (splitFsmSnapshot entries kFirstTreePageId per))
      check h assembled.isSome
        s!"fsm-chunks: round-trip assembles (total {total}, per {per})"
      match assembled with
      | none => pure ()
      | some arr =>
        if total ≤ kFirstTreePageId.toNat then
          -- The covered range is empty: the array is just the
          -- two meta slots.
          checkEq h arr.size kFirstTreePageId.toNat
            s!"fsm-chunks: meta slots only (total {total})"
        else
          checkEq h arr.size total
            s!"fsm-chunks: assembled size (total {total}, per {per})"
          for i in [kFirstTreePageId.toNat:total] do
            check h (arr[i]! == entries[i]!)
              s!"fsm-chunks: entry {i} (total {total}, per {per})"
        check h (arr[0]!.kind == .none)
          s!"fsm-chunks: slot 0 is none (total {total})"
  -- Every completeness-rule violation is rejected.
  let good := splitFsmSnapshot
    (Array.replicate 8
      { freeBytes := 1, garbageBytes := 2, kind := .treeLeaf,
        state := .inTree })
    kFirstTreePageId 2  -- 3 chunks over pages 2..7
  checkEq h good.size 3 "fsm-chunks: three chunks"
  let goodViews := viewsOf good
  -- a missing middle chunk
  let views1 := goodViews.extract 0 1 ++ goodViews.extract 2 goodViews.size
  check h (assembleFsmSnapshot views1).isNone
    "fsm-chunks: missing middle rejected"
  -- out-of-order indices
  let views2 := (goodViews.modify 0 fun v => { v with chunkIndex := 1 })
    |>.modify 1 fun v => { v with chunkIndex := 0 }
  check h (assembleFsmSnapshot views2).isNone
    "fsm-chunks: out-of-order rejected"
  -- inconsistent chunk counts
  let views3 := goodViews.modify 1 fun v => { v with chunkCount := 2 }
  check h (assembleFsmSnapshot views3).isNone
    "fsm-chunks: inconsistent counts rejected"
  -- the first chunk does not start at the first tree page
  let views4 := goodViews.modify 0 fun v => { v with firstPageId := 3 }
  check h (assembleFsmSnapshot views4).isNone
    "fsm-chunks: wrong start rejected"
  -- a gap between ranges
  let views5 := goodViews.modify 1 fun v =>
    { v with firstPageId := v.firstPageId + 1 }
  check h (assembleFsmSnapshot views5).isNone
    "fsm-chunks: gap rejected"
  -- the final marker on a non-final chunk
  let views6 := goodViews.modify 0 fun v => { v with finalChunk := true }
  check h (assembleFsmSnapshot views6).isNone
    "fsm-chunks: early final rejected"
  -- no final marker on the last chunk
  let views7 := goodViews.modify 2 fun v => { v with finalChunk := false }
  check h (assembleFsmSnapshot views7).isNone
    "fsm-chunks: missing final rejected"
  -- an empty non-sole chunk
  let views8 := (goodViews.modify 1 fun v => { v with entries := #[] })
    |>.modify 2 fun v =>
      { v with firstPageId := (goodViews[1]!).firstPageId }
  check h (assembleFsmSnapshot views8).isNone
    "fsm-chunks: empty non-sole rejected"
  check h (assembleFsmSnapshot #[]).isNone "fsm-chunks: empty set rejected"
  -- a sole empty chunk is well-formed (an empty range)
  let soleView : FsmChunkView :=
    { chunkIndex := 0, chunkCount := 1, finalChunk := true,
      firstPageId := kFirstTreePageId, entries := #[] }
  match assembleFsmSnapshot #[soleView] with
  | some arr =>
    checkEq h arr.size kFirstTreePageId.toNat
      "fsm-chunks: sole empty chunk assembles"
  | none => check h false "fsm-chunks: sole empty chunk assembles"
  -- The loader over a real log.
  let base ← scratchPath "chunks"
  cleanup base
  match ← DbInner.createWithOptions base { frame_count := 16 } with
  | .error _ => check h false "fsm-chunks: create"
  | .ok inner =>
    check h true "fsm-chunks: create"
    let mut array : Array FsmEntry := Array.replicate 10 {}
    for id in [kFirstTreePageId.toNat:10] do
      array := array.set! id
        { freeBytes := (100 + id).toUInt16, garbageBytes := id.toUInt16,
          kind := .overflow, state := .inUse }
    let chunks := splitFsmSnapshot array kFirstTreePageId 3
    checkEq h chunks.size 3 "fsm-chunks: loader chunks"
    let appendChunk (chunk : FsmChunkData) (index count : UInt32)
        (final : Bool) : IO (Result Lsn) := do
      let record : LogRecord :=
        { type := .fsmSnapshot, chunkIndex := index,
          chunkCount := count, finalChunk := final,
          fsmFirstPageId := chunk.firstPageId,
          fsmEntries := chunk.entries.map fun e =>
            { freeBytes := e.freeBytes, garbageBytes := e.garbageBytes,
              kind := e.kind.toByte, state := e.state.toByte } }
      inner.appendLogRecord record
    let firstLsnRef ← IO.mkRef (0 : Lsn)
    for i in [0:chunks.size] do
      match ← appendChunk chunks[i]! i.toUInt32 3 (i + 1 == chunks.size) with
      | .ok lsn =>
        check h true s!"fsm-chunks: chunk {i} appended"
        if i == 0 then firstLsnRef.set lsn
      | .error _ => check h false s!"fsm-chunks: chunk {i} appended"
    let firstLsn ← firstLsnRef.get
    match ← inner.log.flushUpTo (← inner.log.nextLsn) with
    | .ok () => check h true "fsm-chunks: log flushed"
    | .error _ => check h false "fsm-chunks: log flushed"
    match ← LogReader.open base inner.log.segmentSize with
    | .error _ => check h false "fsm-chunks: reader opens"
    | .ok reader =>
      check h true "fsm-chunks: reader opens"
      match ← loadFsmSnapshot reader firstLsn 10 with
      | none => check h false "fsm-chunks: snapshot loads"
      | some loaded =>
        check h true "fsm-chunks: snapshot loads"
        checkEq h loaded.size 10 "fsm-chunks: loaded size"
        for id in [kFirstTreePageId.toNat:10] do
          check h (loaded[id]! == array[id]!)
            s!"fsm-chunks: loaded entry {id}"
      -- Coverage beyond the meta page's page count: unusable.
      check h ((← loadFsmSnapshot reader firstLsn 9).isNone)
        "fsm-chunks: overcoverage rejected"
      -- No snapshot at LSN 0, by definition.
      check h ((← loadFsmSnapshot reader 0 10).isNone)
        "fsm-chunks: LSN 0 rejected"
      reader.close
    -- An incomplete set (first chunk only, stream ends) is
    -- unusable.
    let lone : FsmChunkData :=
      { firstPageId := kFirstTreePageId,
        entries := #[array[2]!, array[3]!] }
    match ← appendChunk lone 0 2 false with
    | .error _ => check h false "fsm-chunks: lone chunk appended"
    | .ok lsn =>
      check h true "fsm-chunks: lone chunk appended"
      match ← inner.log.flushUpTo (← inner.log.nextLsn) with
      | .ok () => check h true "fsm-chunks: log flushed (2)"
      | .error _ => check h false "fsm-chunks: log flushed (2)"
      match ← LogReader.open base inner.log.segmentSize with
      | .error _ => check h false "fsm-chunks: reader opens (2)"
      | .ok reader =>
        check h true "fsm-chunks: reader opens (2)"
        check h ((← loadFsmSnapshot reader lsn 100).isNone)
          "fsm-chunks: incomplete set rejected"
        reader.close
    checkShutdown h inner "fsm-chunks: shutdown"
  cleanup base

-- ------------------------------------------------------------------
-- A torn snapshot set falls back to the rebuild.
-- ------------------------------------------------------------------
private def tornSnapshotFallsBack (h : Harness) : IO Unit := do
  let base ← scratchPath "torn"
  cleanup base
  let big := pattern 5000 5
  match ← Db.openWithOptions base Options.defaults with
  | .error _ => check h false "fsm-torn: open"
  | .ok db =>
    check h true "fsm-torn: open"
    commitPut h db (bytesOf "k1") (bytesOf "v1")
    commitPut h db (bytesOf "big") big
    commitPut h db (bytesOf "k2") (bytesOf "v2")
    checkDbShutdown h db "fsm-torn: shutdown"
  let metaPage ← readCurrentMeta h base
  check h (metaPage.fsmSnapshotLsn != 0) "fsm-torn: snapshot named"
  if metaPage.fsmSnapshotLsn != 0 then
    -- Corrupt one byte inside the first chunk record: its CRC
    -- fails, the log's valid prefix ends in front of it, and
    -- the snapshot — sitting inside the shutdown checkpoint,
    -- ahead of its End record — is gone with the fast path.
    -- Everything before it is untouched.
    let segment := metaPage.logSegmentSize
    let segFile := walSegmentFileName base
      (metaPage.fsmSnapshotLsn / segment + 1)
    let offset := metaPage.fsmSnapshotLsn % segment + 24
    match ← File.open segFile oRdWr with
    | .error _ => check h false "fsm-torn: segment opens"
    | .ok f =>
      check h true "fsm-torn: segment opens"
      match ← f.readAt offset 1 with
      | .error _ => check h false "fsm-torn: byte read"
      | .ok byte =>
        check h true "fsm-torn: byte read"
        match ← f.writeAt offset ⟨#[byte[0]! ^^^ 0xFF]⟩ with
        | .ok () => check h true "fsm-torn: byte flipped"
        | .error _ => check h false "fsm-torn: byte flipped"
      f.close
  match ← Db.openWithOptions base Options.defaults with
  | .error _ => check h false "fsm-torn: reopen"
  | .ok db =>
    check h true "fsm-torn: reopen"
    -- The open succeeds by the recovery path, the data is
    -- intact, and the session's shutdown writes a fresh, valid
    -- snapshot.
    match ← committedGet h db (bytesOf "big") with
    | some v => checkBytes h v big "fsm-torn: big value intact"
    | none => check h false "fsm-torn: big value intact"
    match ← committedGet h db (bytesOf "k1") with
    | some v => checkBytes h v (bytesOf "v1") "fsm-torn: k1 intact"
    | none => check h false "fsm-torn: k1 intact"
    checkDbShutdown h db "fsm-torn: shutdown (2)"
  match ← DbInner.openExistingWithOptions base Options.defaults with
  | .error _ => check h false "fsm-torn: open_existing"
  | .ok inner =>
    check h true "fsm-torn: open_existing"
    -- The rebuilt FSM is sane: full coverage, the root in the
    -- tree, the chained value's pages InUse.
    check h ((← inner.metaSnapshot).fsmSnapshotLsn != 0)
      "fsm-torn: snapshot named after rebuild"
    let entries ← inner.fsm.entries
    checkEq h entries.size (← inner.pageCount).toNat
      "fsm-torn: full coverage"
    match ← inner.fsm.entry (← inner.rootPageId) with
    | some e =>
      check h (e.state == .inTree || e.state == .empty)
        "fsm-torn: root in tree"
    | none => check h false "fsm-torn: root entry"
    let mut inUseOverflow : Nat := 0
    for e in entries do
      if e.kind == .overflow && e.state == .inUse then
        inUseOverflow := inUseOverflow + 1
    check h (inUseOverflow >= 2) "fsm-torn: chain pages in use"
    checkShutdown h inner "fsm-torn: shutdown (3)"
  cleanup base

def run (h : Harness) : IO Unit := do
  allocationReusesFreedPages h
  snapshotSurvivesRestart h
  rebuildRecoversLeakedChain h
  chunkBoundaries h
  tornSnapshotFallsBack h

end Test.FsmTest
