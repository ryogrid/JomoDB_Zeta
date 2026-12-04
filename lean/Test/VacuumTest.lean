/-
  JomoDB — Test/VacuumTest.lean

  A port of `tests/vacuum_test.cpp`: the vacuum task
  (design-mvcc/05) end to end — registration and the idle
  round, version collection to the visible minimum, hot-key
  spill-batch relief, horizon protection under a live
  snapshot, delete collection with key chains, chain freeing
  order, empty-leaf unlink and the quarantine epoch, bounded
  rounds and the conversion-chain leak they leave for the
  open-time rebuild, a crash mid-vacuum, the chain garbage
  figures / ratio trigger / aggregate ranking, the
  aborted-outcome drop rule (end to end through a commit
  phase-1 failure, at the DbInner gate, and through the
  released-batch deferral), and the round start line naming
  its trigger.

  Adaptations, none of which changes an assertion:

  - The C++ suite's per-process scratch paths become the
    harness's per-suite scratch directory; `cleanup` also
    unlinks the `.conf` / `.log` / `.test.conf` siblings, as
    the C++ cleanup does.
  - `DbInner::create(path, Options{...}, loaded)` /
    `open_existing` map to the port's `DbInner.create` /
    `DbInner.openExisting` over a `LoadedConfig` (the port's
    three-argument forms take the settings from `loaded`
    alone; the frame count is stamped into the config here,
    64 as the C++ options name).
  - The C++ RAII operation ticket becomes an explicit
    `beginOpTicket` / `endOpTicket` pair at the same points.
  - Spill-file discovery reads the scratch directory through
    `System.FilePath.readDir` (the C++ iterates the database
    directory with the same filename prefix), and the file
    is truncated by opening it with `oTrunc`.
  - `wait_until` polls every 100 ms against
    `IO.monoMsNow`, as the C++ polls a steady clock.
-/

import JomoDB
import Test.Harness
import Test.TreeChecker

namespace Test.VacuumTest

open JomoDB

/-! ## Harness glue -/

private def scratchPath (name : String) : IO String :=
  Test.scratchPath "vacuum" name

private def cleanup (base : String) : IO Unit := do
  Test.removeDbFiles base
  for suffix in [".conf", ".log", ".test.conf"] do
    try IO.FS.removeFile (base ++ suffix) catch _ => pure ()

private def writeTextFile (path text : String) : IO Unit := do
  match ← File.open path (oWrOnly ||| oCreat ||| oTrunc) with
  | .error _ => pure ()
  | .ok f =>
    let _ ← f.writeAt 0 text.toUTF8
    f.close

private def readTextFile (path : String) : IO String := do
  match ← File.open path oRdOnly with
  | .error _ => return ""
  | .ok f =>
    let size ← match ← f.size with
      | .ok s => pure s.toNat
      | .error _ => pure 0
    let bytes ← match ← f.readAt 0 size with
      | .ok b => pure b
      | .error _ => pure ByteArray.empty
    f.close
    return String.fromUTF8! bytes

private def readWholeFile (path : String) : IO ByteArray := do
  match ← File.open path oRdOnly with
  | .error _ => return ByteArray.empty
  | .ok f =>
    let size ← match ← f.size with
      | .ok s => pure s.toNat
      | .error _ => pure 0
    let bytes ← match ← f.readAt 0 size with
      | .ok b => pure b
      | .error _ => pure ByteArray.empty
    f.close
    return bytes

private def writeWholeFile (path : String) (bytes : ByteArray) :
    IO Unit := do
  match ← File.open path (oWrOnly ||| oCreat ||| oTrunc) with
  | .error _ => pure ()
  | .ok f =>
    let _ ← f.writeAt 0 bytes
    f.close

/-- The C++ `pattern(size, seed)`: byte i is
`(i * 31 + seed) & 0xFF`. -/
private def pattern (size seed : Nat) : ByteArray :=
  ⟨(List.range size).map (fun i => ((i * 31 + seed) % 256).toUInt8)
    |>.toArray⟩

/-- `v` padded with '.' to exactly 8 bytes (the C++
`std::string::resize(8, '.')` on the short version names). -/
private def pad8 (s : String) : String :=
  s ++ String.ofList (List.replicate (8 - s.length) '.')

/-- Opens a public `Db`; `none` after recording the failure. -/
private def openDb (h : Test.Harness) (base : String) :
    IO (Option Db) := do
  match ← Db.open base with
  | .error e =>
    Test.check h false s!"open({base}) failed: {repr e.error}"
    return none
  | .ok db => return some db

private def openDbWithOptions (h : Test.Harness) (base : String)
    (options : Options) : IO (Option Db) := do
  match ← Db.openWithOptions base options with
  | .error e =>
    Test.check h false s!"open({base}) failed: {repr e.error}"
    return none
  | .ok db => return some db

/-- The C++ `commit_put`: begin / put / commit, each checked. -/
private def commitPut (h : Test.Harness) (db : Db) (key : String)
    (val : ByteArray) : IO Unit := do
  match ← db.begin with
  | .error e => Test.check h false s!"begin failed: {repr e.error}"
  | .ok parts =>
    let tx := Tx.ofParts db.txDb parts
    match ← tx.put (Test.bytesOf key) val with
    | .error e => Test.check h false s!"put failed: {repr e.error}"
    | .ok () => pure ()
    match ← tx.commit with
    | .error e => Test.check h false s!"commit failed: {repr e.error}"
    | .ok () => pure ()
    tx.destroy

private def commitPutStr (h : Test.Harness) (db : Db) (key : String)
    (val : String) : IO Unit :=
  commitPut h db key (Test.bytesOf val)

/-- The C++ `committed_get`: a begin/commit read; `none` when
the key does not resolve. -/
private def committedGet (h : Test.Harness) (db : Db) (key : String) :
    IO (Option ByteArray) := do
  match ← db.begin with
  | .error e =>
    Test.check h false s!"begin failed: {repr e.error}"
    return none
  | .ok parts =>
    let tx := Tx.ofParts db.txDb parts
    let value ← match ← tx.get (Test.bytesOf key) with
      | .ok v => pure (some v)
      | .error _ => pure none
    match ← tx.commit with
    | .error e => Test.check h false s!"commit failed: {repr e.error}"
    | .ok () => pure ()
    tx.destroy
    return value

/-- The C++ `committed_not_found`: a begin/rollback read
resolving to NotFound. -/
private def committedNotFound (h : Test.Harness) (db : Db)
    (key : String) : IO Bool := do
  match ← db.begin with
  | .error e =>
    Test.check h false s!"begin failed: {repr e.error}"
    return false
  | .ok parts =>
    let tx := Tx.ofParts db.txDb parts
    let result ← match ← tx.get (Test.bytesOf key) with
      | .ok _ => pure false
      | .error e => pure (e.error == .notFound)
    match ← tx.rollback with
    | .error e => Test.check h false s!"rollback failed: {repr e.error}"
    | .ok () => pure ()
    tx.destroy
    return result

/-- A configuration with every vacuum trigger disarmed, so
rounds happen only when the test drives them, with the
given work quantum (the C++ `quiet_config`). -/
private def quietConfig (maxPages maxMs : UInt64) : LoadedConfig :=
  ⟨{ Config.defaults with
      frame_count := 64,
      vacuum_interval_seconds := 0,
      vacuum_dead_percent_threshold := 0,
      vacuum_delete_threshold := 0,
      vacuum_max_pages := maxPages,
      vacuum_max_ms := maxMs }, "test"⟩

/-- The garbage-ratio configuration (the C++ `ratio_config`):
the delete arm parked at a huge threshold, no interval. -/
private def ratioConfig (deadPercent maxPages maxMs : UInt64) :
    LoadedConfig :=
  ⟨{ Config.defaults with
      frame_count := 64,
      vacuum_interval_seconds := 0,
      vacuum_dead_percent_threshold := deadPercent,
      vacuum_delete_threshold := 100000000,
      vacuum_max_pages := maxPages,
      vacuum_max_ms := maxMs }, "test"⟩

private def defaultLoaded : LoadedConfig :=
  ⟨{ Config.defaults with frame_count := 64 }, "test"⟩

private def createInner (h : Test.Harness) (base : String)
    (loaded : LoadedConfig) : IO (Option DbInner) := do
  match ← DbInner.create base loaded with
  | .error e =>
    Test.check h false s!"create({base}) failed: {repr e.error}"
    return none
  | .ok inner => return some inner

private def openInner (h : Test.Harness) (base : String)
    (loaded : LoadedConfig) : IO (Option DbInner) := do
  match ← DbInner.openExisting base loaded with
  | .error e =>
    Test.check h false s!"open_existing({base}) failed: {repr e.error}"
    return none
  | .ok inner => return some inner

private def shutdownInner (h : Test.Harness) (inner : DbInner) :
    IO Unit := do
  match ← inner.shutdown with
  | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
  | .ok () => pure ()

private def shutdownDb (h : Test.Harness) (db : Db) : IO Unit := do
  match ← db.shutdown with
  | .error e => Test.check h false s!"shutdown failed: {repr e.error}"
  | .ok () => pure ()
  db.destroy

private def checkTreeClean (h : Test.Harness) (inner : DbInner) :
    IO Unit := do
  let checker ← TreeChecker.InvariantChecker.new inner
  let ok ← checker.run
  Test.check h ok "tree invariant checker failed"

/-- The version chain of `key`, newest first (the C++
`chain_of`; the visit itself is checked). -/
private def chainOf (h : Test.Harness) (inner : DbInner)
    (key : String) : IO (List Tree.VersionInfo) := do
  let ref ← IO.mkRef ([] : List Tree.VersionInfo)
  match ← Tree.visitChain (Tree.new inner.treeDb) (Test.bytesOf key)
      (fun chain => ref.set chain.toList) with
  | .error e =>
    Test.check h false s!"visit_chain failed: {repr e.error}"
    return []
  | .ok () => ref.get

/-- Every page of the overflow chain headed at `head`, in
walk order (the C++ `chain_pages`). -/
private def chainPages (h : Test.Harness) (inner : DbInner)
    (head : PageId) : IO (List PageId) := do
  let mut pages : List PageId := []
  let mut current := head
  while current != 0 do
    match ← inner.pool.fetch current .read with
    | .error e =>
      Test.check h false s!"fetch failed: {repr e.error}"
      break
    | .ok guard =>
      let bytes ← guard.bytes
      guard.release
      if !OverflowPage.isOverflowImage bytes then break
      pages := pages ++ [current]
      current := OverflowPage.nextPage bytes
      Test.check h (pages.length < 1000) "chain walk cycle guard"
      if pages.length >= 1000 then break
  return pages

/-- Every overflow page referenced by any version of `key`
(the C++ `version_chain_pages`). -/
private def versionChainPages (h : Test.Harness) (inner : DbInner)
    (key : String) : IO (List PageId) := do
  let mut pages : List PageId := []
  for version in ← chainOf h inner key do
    if version.valueChainHead != 0 then
      for id in ← chainPages h inner version.valueChainHead do
        if !pages.contains id then
          pages := pages ++ [id]
  return pages

/-- The garbage total over tree entries alone (the C++
`tree_garbage_bytes`). -/
private def treeGarbageBytes (inner : DbInner) : IO UInt64 := do
  let mut total : UInt64 := 0
  for entry in ← inner.fsm.entries do
    if entry.kind == .treeLeaf || entry.kind == .treeInternal then
      total := total + entry.garbageBytes.toUInt64
  return total

private def checkState (h : Test.Harness) (inner : DbInner)
    (id : PageId) (state : FsmState) (what : String) : IO Unit := do
  match ← inner.fsm.entry id with
  | some entry => Test.check h (entry.state == state) what
  | none => Test.check h false what

/-- The C++ `wait_until`: poll every 100 ms until the
deadline; the predicate is evaluated once more at it. -/
private def waitUntil (pred : IO Bool) (timeoutMs : Nat) : IO Bool := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  let mut done := false
  let mut result := false
  while !done do
    if ← pred then
      result := true
      done := true
    else if (← IO.monoMsNow) >= deadline then
      result := ← pred
      done := true
    else
      IO.sleep 100
  return result

/-- Occurrences of `needle` in `text`. -/
private def countOccurrences (text needle : String) : Nat :=
  (text.splitOn needle).length - 1

/-- Vacuum rounds that reclaimed at least one version,
counted from the text log's done lines (the C++
`productive_vacuum_lines`). -/
private def productiveVacuumLines (logPath : String) : IO Nat := do
  let text ← readTextFile logPath
  let tails := (text.splitOn "versions_reclaimed=").tailD []
  let mut count := 0
  for tail in tails do
    let digits := tail.toList.takeWhile (fun c => c.isDigit)
    if !digits.isEmpty then
      let n := digits.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
      if n > 0 then count := count + 1
  return count

/-- Vacuum rounds that started, counted from the text log's
start lines (the C++ `vacuum_start_lines`). -/
private def vacuumStartLines (logPath : String) : IO Nat := do
  let text ← readTextFile logPath
  return countOccurrences text "[vacuum] start"

/-- Copies the DB file and every WAL segment (the frozen
crash pattern; segment indices are probed in order, as the
segments are contiguous from 1). -/
private def copyDbFiles (base copy : String) : IO Unit := do
  writeWholeFile copy (← readWholeFile base)
  let mut i : Nat := 1
  let mut more := true
  while more do
    let suffix := (toString (10000000000 + i)).drop 1
    let src := base ++ ".wal." ++ suffix
    if ← Test.pathExists src then
      writeWholeFile (copy ++ ".wal." ++ suffix) (← readWholeFile src)
      i := i + 1
    else
      more := false

/-- The last path component of `path`. -/
private def fileName (path : String) : String :=
  (path.splitOn "/").getLastD ""

/-- The spill file of the currently spilling transaction at
`base`, found by name in the scratch directory (the C++
searches the database directory for the `.spill.` prefix);
"" when there is none. -/
private def findSpillFile (base : String) : IO String := do
  let spillPrefix := fileName base ++ ".spill."
  let entries ← System.FilePath.readDir (System.FilePath.mk Test.scratchDir)
  let mut found := ""
  for entry in entries do
    if entry.fileName.startsWith spillPrefix then
      found := Test.scratchDir ++ "/" ++ entry.fileName
  return found

/-- Truncates `path` to zero bytes (the C++ `::truncate`);
the caller checks the returned success. -/
private def truncateFile (path : String) : IO Bool := do
  match ← File.open path (oWrOnly ||| oTrunc) with
  | .error _ => return false
  | .ok f =>
    f.close
    return true

/-! ## Scenarios -/

private def registrationAndIdleRound (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "registration"
  cleanup base
  if let some inner ← createInner h base (quietConfig 64 1000) then
    -- The task is registered under its design name, and a
    -- manual run on an empty database reports idle.
    match ← inner.scheduler.runTaskNow "vacuum" with
    | .error e =>
      Test.check h false s!"run_task_now vacuum failed: {repr e.error}"
    | .ok outcome =>
      Test.check h (outcome == .idle) "vacuum on an empty db did work"
    -- (The name is not vacuously accepted: an unknown task
    -- errors.)
    match ← inner.scheduler.runTaskNow "no-such-task" with
    | .ok _ => Test.check h false "run_task_now accepted a ghost task"
    | .error _ => pure ()
    match ← runVacuumRound inner.vacuumDb with
    | .error e =>
      Test.check h false s!"direct round failed: {repr e.error}"
    | .ok round =>
      Test.check h (!round.didWork) "idle round reported work"
    shutdownInner h inner
  cleanup base

private def versionCollection (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "versions"
  cleanup base
  if let some db ← openDb h base then
    for i in [1:7] do
      commitPutStr h db "K" ("value-" ++ toString i)
    commitPutStr h db "a" "1"
    commitPutStr h db "b" "2"
    shutdownDb h db
  if let some inner ← openInner h base (quietConfig 64 10000) then
    let root ← inner.rootPageId
    match ← inner.fsm.entry root with
    | some entry =>
      Test.check h (entry.garbageBytes > 0) "root carries no garbage"
    | none => Test.check h false "root has no FSM entry"
    Test.checkEq h (← chainOf h inner "K").length 6 "chain before the round"
    -- The round runs through the scheduler registration
    -- itself (run_task_now drives the real task body).
    match ← inner.scheduler.runTaskNow "vacuum" with
    | .error e =>
      Test.check h false s!"run_task_now vacuum failed: {repr e.error}"
    | .ok outcome =>
      Test.check h (outcome == .didWork) "registered round did no work"
    Test.checkEq h (← chainOf h inner "K").length 1 "chain after the round"
    match ← inner.fsm.entry root with
    | some entry =>
      Test.check h (entry.garbageBytes == 0) "root garbage survived"
    | none => Test.check h false "root has no FSM entry"
    checkTreeClean h inner
    shutdownInner h inner
  if let some db ← openDb h base then
    match ← committedGet h db "K" with
    | some v => Test.checkBytes h v (Test.bytesOf "value-6") "K after vacuum"
    | none => Test.check h false "K missing after vacuum"
    shutdownDb h db
  cleanup base

private def hotKeyRelief (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "hotkey"
  cleanup base
  if let some db ← openDb h base then
    -- 300 committed updates of one key: every one succeeds
    -- (the spill absorbs the growth).
    for i in [0:300] do
      commitPutStr h db "hot" (pad8 ("v" ++ toString i))
    shutdownDb h db
  if let some inner ← openInner h base (quietConfig 64 10000) then
    -- The in-leaf segment is short and carries a spill link:
    -- most of the 300 versions live in batches.
    let before ← chainOf h inner "hot"
    Test.check h (before.length < 100) "in-leaf segment unexpectedly long"
    Test.check h (!before.isEmpty &&
        (before.getLast!.versionChainHead != 0)) "chain has no spill link"
    match ← runVacuumRound inner.vacuumDb with
    | .error e => Test.check h false s!"round failed: {repr e.error}"
    | .ok round =>
      Test.check h (round.versionsReclaimed >= 250)
        "round reclaimed too few versions"
    -- The chain is its head alone, batch link gone.
    let after ← chainOf h inner "hot"
    Test.checkEq h after.length 1 "chain after relief"
    Test.check h (!after.isEmpty &&
        (after.getLast!.versionChainHead == 0)) "spill link survived relief"
    checkTreeClean h inner
    shutdownInner h inner
  if let some db ← openDb h base then
    commitPutStr h db "hot" "vvvvvvvv"
    commitPutStr h db "hot" "wwwwwwww"
    match ← committedGet h db "hot" with
    | some v => Test.checkBytes h v (Test.bytesOf "wwwwwwww") "hot latest"
    | none => Test.check h false "hot missing"
    shutdownDb h db
  cleanup base

private def horizonProtection (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "horizon"
  cleanup base
  let conf := base ++ ".test.conf"
  let logPath := base ++ ".log"
  writeTextFile conf
    ("vacuum.interval_seconds = 1\n" ++
     "vacuum.dead_percent_threshold = 1\n" ++
     "vacuum.delete_threshold = 100000000\n" ++
     "vacuum.max_pages = 10000\n" ++
     "vacuum.max_ms = 5000\n" ++
     "log.file = " ++ logPath ++ "\n")
  if let some db ← openDbWithOptions h base { config_path := conf } then
    -- Seed: J accumulates garbage (all committed before the
    -- reader begins), K starts at v0.
    for i in [0:30] do
      commitPutStr h db "J" ("j" ++ toString i)
    commitPutStr h db "K" "v0"
    match ← db.begin with
    | .error e => Test.check h false s!"begin reader failed: {repr e.error}"
    | .ok parts =>
      let reader := Tx.ofParts db.txDb parts
      let linesBefore ← productiveVacuumLines logPath
      -- K moves on past the reader's snapshot; J keeps
      -- producing collectable garbage.
      commitPutStr h db "K" "v1"
      commitPutStr h db "K" "v2"
      commitPutStr h db "K" "v3"
      for i in [30:35] do
        commitPutStr h db "J" ("j" ++ toString i)
      -- A productive round runs while the reader is live...
      Test.check h (← waitUntil
        (do return (← productiveVacuumLines logPath) > linesBefore) 90000)
        "no productive round while the reader was live"
      -- ...and the reader still resolves K to its snapshot's
      -- version: v0's cell survived the round.
      match ← reader.get (Test.bytesOf "K") with
      | .error e =>
        Test.check h false s!"reader get failed: {repr e.error}"
      | .ok v =>
        Test.checkBytes h v (Test.bytesOf "v0") "reader lost its snapshot"
      match ← reader.commit with
      | .error e =>
        Test.check h false s!"reader commit failed: {repr e.error}"
      | .ok () => pure ()
      reader.destroy
      -- With the snapshot gone, the next productive round
      -- collects K's dead versions.
      let linesMid ← productiveVacuumLines logPath
      for i in [35:40] do
        commitPutStr h db "J" ("j" ++ toString i)
      Test.check h (← waitUntil
        (do return (← productiveVacuumLines logPath) > linesMid) 90000)
        "no productive round after the horizon released"
    shutdownDb h db
  if let some inner ← openInner h base defaultLoaded then
    Test.checkEq h (← chainOf h inner "K").length 1
      "chain size after the horizon rounds"
    match ← Tree.getLatest (Tree.new inner.treeDb) (Test.bytesOf "K") with
    | .error e => Test.check h false s!"get_latest failed: {repr e.error}"
    | .ok v =>
      Test.checkBytes h v (Test.bytesOf "v3") "K latest after the rounds"
    checkTreeClean h inner
    shutdownInner h inner
  cleanup base

private def deleteCollectionAndKeyChain (h : Test.Harness) :
    IO Unit := do
  let base := ← scratchPath "deletes"
  cleanup base
  let longKey := String.ofList (List.replicate 1500 'L')
  if let some db ← openDb h base then
    commitPutStr h db longKey "lv"
    commitPutStr h db "gone" "x"
    for i in [0:5] do
      commitPutStr h db ("f" ++ toString i) "fv"
    match ← db.begin with
    | .error e => Test.check h false s!"begin failed: {repr e.error}"
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.delete_ (Test.bytesOf longKey) with
      | .error e =>
        Test.check h false s!"delete long key failed: {repr e.error}"
      | .ok () => pure ()
      match ← tx.delete_ (Test.bytesOf "gone") with
      | .error e =>
        Test.check h false s!"delete gone failed: {repr e.error}"
      | .ok () => pure ()
      match ← tx.commit with
      | .error e => Test.check h false s!"commit failed: {repr e.error}"
      | .ok () => pure ()
      tx.destroy
    shutdownDb h db
  if let some inner ← openInner h base (quietConfig 64 10000) then
    -- The tombstone still references the key chain.
    Test.checkEq h (← chainOf h inner longKey).length 1
      "tombstone chain missing"
    let mut keyChainHead : PageId := 0
    let root ← inner.rootPageId
    match ← inner.pool.fetch root .read with
    | .error e => Test.check h false s!"fetch root failed: {repr e.error}"
    | .ok guard =>
      let img ← guard.bytes
      guard.release
      for i in [0 : TreePage.cellCount img] do
        let cell := TreePage.leafCell img i
        if cell.keyChainHead != 0 then
          keyChainHead := cell.keyChainHead
    Test.check h (keyChainHead != 0) "no key chain head on the tombstone"
    let keyPages ← chainPages h inner keyChainHead
    Test.check h (!keyPages.isEmpty) "key chain is empty"
    let freeBefore ← inner.fsm.freePageCount
    match ← runVacuumRound inner.vacuumDb with
    | .error e => Test.check h false s!"round failed: {repr e.error}"
    | .ok round =>
      Test.check h (round.versionsReclaimed >= 2)
        "round reclaimed too few versions"
    -- Both keys are gone entirely — no tombstone cells — and
    -- the key chain's pages are Free.
    Test.checkEq h (← chainOf h inner longKey).length 0
      "long key tombstone survived"
    Test.checkEq h (← chainOf h inner "gone").length 0
      "gone tombstone survived"
    for id in keyPages do
      checkState h inner id .free "key chain page not freed"
    Test.check h ((← inner.fsm.freePageCount) >= freeBefore + keyPages.length)
      "free page count did not grow by the chain"
    checkTreeClean h inner
    shutdownInner h inner
  if let some db ← openDb h base then
    Test.check h (← committedNotFound h db longKey) "long key still visible"
    Test.check h (← committedNotFound h db "gone") "gone still visible"
    match ← committedGet h db "f3" with
    | some v => Test.checkBytes h v (Test.bytesOf "fv") "f3 after vacuum"
    | none => Test.check h false "f3 missing"
    shutdownDb h db
  cleanup base

private def chainFreeingOrder (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "chains"
  cleanup base
  if let some db ← openDb h base then
    commitPut h db "K" (pattern 5000 1)  -- 2-page chain
    commitPut h db "K" (pattern 6000 2)  -- 2-page chain
    commitPutStr h db "K" "small"
    shutdownDb h db
  if let some inner ← openInner h base (quietConfig 64 10000) then
    let chain ← chainOf h inner "K"
    Test.checkEq h chain.length 3 "chain before the round"
    let pageSet ← versionChainPages h inner "K"
    Test.checkEq h pageSet.length 4 "chain page count before the round"
    for id in pageSet do
      checkState h inner id .inUse "chain page not InUse before the round"
    match ← runVacuumRound inner.vacuumDb with
    | .error e => Test.check h false s!"round failed: {repr e.error}"
    | .ok round =>
      Test.checkEq h round.versionsReclaimed 2 "versions reclaimed"
      Test.checkEq h round.chainPagesFreed 4 "chain pages freed"
    for id in pageSet do
      checkState h inner id .free "chain page not Free after the round"
    Test.checkEq h (← chainOf h inner "K").length 1 "chain after the round"
    match ← Tree.getLatest (Tree.new inner.treeDb) (Test.bytesOf "K") with
    | .error e => Test.check h false s!"get_latest failed: {repr e.error}"
    | .ok v =>
      Test.checkBytes h v (Test.bytesOf "small") "K latest after the round"
    checkTreeClean h inner
    shutdownInner h inner
  cleanup base

private def emptyLeafUnlinkAndQuarantine (h : Test.Harness) :
    IO Unit := do
  let base := ← scratchPath "unlink"
  cleanup base
  let keyName (i : Nat) : String :=
    "key-" ++ (String.ofList (List.replicate (4 - (toString i).length) '0'))
      ++ toString i
  if let some db ← openDb h base then
    for i in [0:300] do
      commitPut h db (keyName i) (pattern 200 (i % 251))
    shutdownDb h db
  -- Find the second leaf and its keys.
  let mut leafId : PageId := 0
  let mut leafKeys : List String := []
  if let some inner ← openInner h base defaultLoaded then
    -- Descend to the leftmost leaf, then follow right links.
    let mut current ← inner.rootPageId
    let mut descended := false
    let mut guardCount : Nat := 0
    while !descended && guardCount < 100 do
      guardCount := guardCount + 1
      match ← inner.pool.fetch current .read with
      | .error e =>
        Test.check h false s!"fetch failed: {repr e.error}"
        descended := true
      | .ok guard =>
        let img ← guard.bytes
        guard.release
        if TreePage.type img == .leaf then
          descended := true
        else
          current := (TreePage.internalCell img 0).child
    let mut leaves : List PageId := []
    let mut walk := current
    let mut walkGuard : Nat := 0
    while walk != 0 && walkGuard < 1000 do
      walkGuard := walkGuard + 1
      leaves := leaves ++ [walk]
      match ← inner.pool.fetch walk .read with
      | .error e =>
        Test.check h false s!"fetch failed: {repr e.error}"
        walk := 0
      | .ok guard =>
        let img ← guard.bytes
        guard.release
        walk := TreePage.rightLink img
    Test.check h (leaves.length >= 3) "fewer than three leaves"
    if leaves.length >= 3 then
      leafId := leaves[1]!
      match ← inner.pool.fetch leafId .read with
      | .error e => Test.check h false s!"fetch failed: {repr e.error}"
      | .ok guard =>
        let img ← guard.bytes
        guard.release
        Test.check h (TreePage.cellCount img > 0) "second leaf is empty"
        for i in [0 : TreePage.cellCount img] do
          let cell := TreePage.leafCell img i
          Test.check h (cell.keyChainHead == 0)
            "leaf key unexpectedly chained"
          leafKeys := leafKeys ++ [Test.stringOf cell.key]
    Test.check h (!leafKeys.isEmpty) "no keys collected from the leaf"
    shutdownInner h inner
  -- Delete exactly that leaf's keys.
  if let some db ← openDb h base then
    match ← db.begin with
    | .error e => Test.check h false s!"begin failed: {repr e.error}"
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      for key in leafKeys do
        match ← tx.delete_ (Test.bytesOf key) with
        | .error e =>
          Test.check h false s!"delete failed: {repr e.error}"
        | .ok () => pure ()
      match ← tx.commit with
      | .error e => Test.check h false s!"commit failed: {repr e.error}"
      | .ok () => pure ()
      tx.destroy
    shutdownDb h db
  if let some inner ← openInner h base (quietConfig 64 10000) then
    checkState h inner leafId .empty "leaf not Empty before the round"
    -- An operation ticket taken before the round stands in
    -- for an in-flight descent: while it is outstanding, the
    -- unlinked page must not be reused.
    let ticket ← inner.beginOpTicket
    match ← runVacuumRound inner.vacuumDb with
    | .error e => Test.check h false s!"round failed: {repr e.error}"
    | .ok round =>
      Test.check h (round.pagesTouched >= 1) "round touched no page"
    checkState h inner leafId .quarantined "leaf not Quarantined"
    checkTreeClean h inner
    match ← inner.allocatePage with
    | .error e =>
      Test.check h false s!"allocate failed: {repr e.error}"
    | .ok id =>
      Test.check h (id != leafId) "quarantined page was reused"
    inner.endOpTicket ticket
    -- The ticket is returned. One more tree operation issues
    -- (and returns) a fresh ticket, moving the epoch past
    -- the splice; the allocator's release pass then frees
    -- the page and hands it out.
    match ← Tree.getLatest (Tree.new inner.treeDb) (Test.bytesOf (keyName 0)) with
    | .error e => Test.check h false s!"probe failed: {repr e.error}"
    | .ok _ => pure ()
    match ← inner.allocatePage with
    | .error e =>
      Test.check h false s!"allocate failed: {repr e.error}"
    | .ok id =>
      Test.checkEq h id leafId "released page not handed out"
    checkState h inner leafId .inTree "claimed page not InTree"
    checkTreeClean h inner
    shutdownInner h inner
  if let some db ← openDb h base then
    for key in leafKeys do
      Test.check h (← committedNotFound h db key) "deleted key still visible"
    match ← committedGet h db (keyName 0) with
    | some v => Test.checkEq h v.size 200 "survivor value size"
    | none => Test.check h false "survivor key missing"
    shutdownDb h db
  cleanup base

private def boundedRound (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "bounded"
  cleanup base
  let keyName (i : Nat) : String :=
    "b-" ++ (String.ofList (List.replicate (3 - (toString i).length) '0'))
      ++ toString i
  if let some db ← openDb h base then
    for i in [0:60] do
      for v in [0:3] do
        commitPut h db (keyName i) (pattern 300 (i * 3 + v))
    shutdownDb h db
  if let some inner ← openInner h base (quietConfig 1 100000) then
    Test.check h ((← inner.fsm.totalGarbageBytes) > 0) "no garbage at all"
    -- One page of quantum: exactly one leaf is rewritten,
    -- and garbage remains for later rounds.
    match ← runVacuumRound inner.vacuumDb with
    | .error e => Test.check h false s!"round failed: {repr e.error}"
    | .ok round =>
      Test.checkEq h round.pagesTouched 1 "first round touched != 1 page"
      Test.check h (round.versionsReclaimed > 0)
        "first round reclaimed nothing"
    Test.check h ((← inner.fsm.totalGarbageBytes) > 0)
      "garbage drained in one round"
    -- Rounds proceed until no leaf carries garbage. The
    -- total does NOT reach zero in-session, by design: the
    -- dead versions' one-page conversion chains are never
    -- funded by a one-page round and leak at the refreshed
    -- figure until the open-time rebuild (asserted below).
    let leafGarbage : IO UInt64 := do
      let mut total : UInt64 := 0
      for entry in ← inner.fsm.entries do
        if entry.kind == .treeLeaf then
          total := total + entry.garbageBytes.toUInt64
      return total
    let mut rounds : Nat := 1
    while (← leafGarbage) > 0 && rounds < 60 do
      match ← runVacuumRound inner.vacuumDb with
      | .error e => Test.check h false s!"round failed: {repr e.error}"
      | .ok _ => pure ()
      rounds := rounds + 1
    Test.checkEq h (← leafGarbage) 0 "leaf garbage remains"
    Test.check h (rounds >= 2) "finished in the first round"
    Test.checkEq h (← chainOf h inner "b-000").length 1 "b-000 chain"
    Test.checkEq h (← chainOf h inner "b-059").length 1 "b-059 chain"
    -- 60 keys x 2 dead versions x 1 conversion-chain page,
    -- all leaked in-session at the refreshed figure.
    let mut leaked : Nat := 0
    for entry in ← inner.fsm.entries do
      if entry.kind == .overflow && entry.state == .inUse then
        Test.check h (entry.garbageBytes == 4096)
          "leaked chain page figure != 4096"
        leaked := leaked + 1
    Test.checkEq h leaked 120 "leaked chain page count"
    Test.checkEq h (← inner.fsm.totalGarbageBytes) (120 * 4096)
      "total garbage after the rounds"
    checkTreeClean h inner
    shutdownInner h inner
  if let some inner ← openInner h base defaultLoaded then
    -- The rebuild at open recovers the leaked chains: the
    -- total reaches zero at last.
    Test.checkEq h (← inner.fsm.totalGarbageBytes) 0
      "rebuild did not recover the leaked chains"
    checkTreeClean h inner
    shutdownInner h inner
  cleanup base

private def crashMidVacuum (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "crash"
  let copy := ← scratchPath "crash-copy"
  cleanup base
  cleanup copy
  if let some db ← openDb h base then
    commitPut h db "K" (pattern 5000 1)
    commitPut h db "K" (pattern 6000 2)
    commitPutStr h db "K" "small"
    for i in [0:10] do
      commitPutStr h db ("x" ++ toString i) "xv"
    shutdownDb h db
  let mut leakedPages : List PageId := []
  if let some inner ← openInner h base (quietConfig 1 100000) then
    leakedPages ← versionChainPages h inner "K"
    Test.checkEq h leakedPages.length 4 "chain page count before the round"
    -- A one-page round: the leaf rewrite is logged (the
    -- versions are reclaimed), but the quantum is spent
    -- before a single chain page can be marked.
    match ← runVacuumRound inner.vacuumDb with
    | .error e => Test.check h false s!"round failed: {repr e.error}"
    | .ok round =>
      Test.checkEq h round.versionsReclaimed 2 "versions reclaimed"
      Test.checkEq h round.chainPagesFreed 0 "chain pages freed early"
    for id in leakedPages do
      checkState h inner id .inUse "chain page marked before the crash"
    -- Make the WAL durable, then freeze the file family.
    match ← inner.log.flushUpTo (← inner.log.nextLsn) with
    | .error e => Test.check h false s!"flush failed: {repr e.error}"
    | .ok () => pure ()
    copyDbFiles base copy
    shutdownInner h inner
  if let some inner ← openInner h copy defaultLoaded then
    -- Recovery on the frozen copy: the rewrite replays, the
    -- tree is consistent, and the never-freed chain pages
    -- are recovered as Free by the FSM rebuild.
    Test.checkEq h (← chainOf h inner "K").length 1 "chain after recovery"
    match ← Tree.getLatest (Tree.new inner.treeDb) (Test.bytesOf "K") with
    | .error e => Test.check h false s!"get_latest failed: {repr e.error}"
    | .ok v =>
      Test.checkBytes h v (Test.bytesOf "small") "K latest after recovery"
    for id in leakedPages do
      checkState h inner id .free "leaked page not recovered as Free"
    match ← Tree.scanLatest (Tree.new inner.treeDb) ByteArray.empty ByteArray.empty with
    | .error e => Test.check h false s!"scan failed: {repr e.error}"
    | .ok rows => Test.checkEq h rows.size 11 "scan row count"
    checkTreeClean h inner
    shutdownInner h inner
  cleanup base
  cleanup copy

private def chainGarbageFigures (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "chainfigures"
  cleanup base
  if let some db ← openDb h base then
    commitPut h db "live" (pattern 5000 7)  -- retained
    commitPut h db "K" (pattern 5000 1)     -- 2-page chain
    commitPut h db "K" (pattern 6000 2)     -- 2-page chain
    commitPutStr h db "K" "small"
    shutdownDb h db
  if let some inner ← openInner h base (quietConfig 0 10000) then
    -- K's two dead versions own four chain pages between
    -- them; "live" owns two more, retained.
    let chain ← chainOf h inner "K"
    Test.checkEq h chain.length 3 "chain before evaluation"
    let mut deadPages : List PageId := []
    for version in chain.drop 1 do
      if version.valueChainHead != 0 then
        for id in ← chainPages h inner version.valueChainHead do
          if !deadPages.contains id then
            deadPages := deadPages ++ [id]
    Test.checkEq h deadPages.length 4 "dead chain page count"
    let livePages ← versionChainPages h inner "live"
    Test.checkEq h livePages.length 2 "live chain page count"
    for id in deadPages do
      checkState h inner id .inUse "dead page not InUse"
      match ← inner.fsm.entry id with
      | some entry =>
        Test.check h (entry.garbageBytes == 0) "dead page figure not zero"
      | none => Test.check h false "dead page has no FSM entry"
    -- Before any evaluation, the total is the in-leaf
    -- accounting alone — well below the chains' footprint.
    let inLeaf ← treeGarbageBytes inner
    Test.checkEq h (← inner.fsm.totalGarbageBytes) inLeaf
      "total before evaluation"
    Test.check h (inLeaf < 4 * 4096) "in-leaf garbage unexpectedly large"
    -- A zero-quantum round: evaluation and the refresh
    -- happen, collection cannot.
    match ← runVacuumRound inner.vacuumDb with
    | .error e => Test.check h false s!"round failed: {repr e.error}"
    | .ok round => Test.check h (!round.didWork) "zero-quantum round worked"
    Test.checkEq h (← chainOf h inner "K").length 3 "chain after evaluation"
    for id in deadPages do
      checkState h inner id .inUse "dead page not InUse after evaluation"
      match ← inner.fsm.entry id with
      | some entry =>
        Test.check h (entry.garbageBytes == 4096)
          "dead page figure not refreshed"
      | none => Test.check h false "dead page has no FSM entry"
    for id in livePages do
      checkState h inner id .inUse "live page not InUse after evaluation"
      match ← inner.fsm.entry id with
      | some entry =>
        Test.check h (entry.garbageBytes == 0)
          "retained page figure refreshed"
      | none => Test.check h false "live page has no FSM entry"
    Test.checkEq h (← inner.fsm.totalGarbageBytes) (inLeaf + 4 * 4096)
      "total after the refresh"
    checkTreeClean h inner
    shutdownInner h inner
  cleanup base

private def chainGarbageTrigger (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "chaintrigger"
  cleanup base
  if let some db ← openDb h base then
    commitPut h db "K" (pattern 5000 1)
    commitPut h db "K" (pattern 6000 2)
    commitPutStr h db "K" "small"
    for i in [0:4] do
      commitPutStr h db ("s" ++ toString i) "sv"
    shutdownDb h db
  -- The predicate's own comparison (the vacuum task's
  -- garbage arm), restated on the FSM's figures.
  let ratioDue (inner : DbInner) (total : UInt64) : IO Bool := do
    let fileBytes := (← inner.pageCount) * kPageSize.toUInt64
    return total * 100 >= fileBytes * 20
  let mut chainPageSet : List PageId := []
  if let some inner ← openInner h base (ratioConfig 20 0 10000) then
    chainPageSet ← versionChainPages h inner "K"
    Test.checkEq h chainPageSet.length 4 "chain page count"
    -- Unarmed: neither the total nor its in-leaf part
    -- reaches 20% of the file's bytes.
    Test.check h (!(← ratioDue inner (← inner.fsm.totalGarbageBytes)))
      "ratio armed before the refresh"
    Test.check h (!(← ratioDue inner (← treeGarbageBytes inner)))
      "in-leaf ratio armed before the refresh"
    -- A zero-quantum round through the registered task: it
    -- evaluates (and refreshes) but cannot collect.
    match ← inner.scheduler.runTaskNow "vacuum" with
    | .error e =>
      Test.check h false s!"run_task_now failed: {repr e.error}"
    | .ok outcome =>
      Test.check h (outcome == .idle) "zero-quantum task round did work"
    Test.checkEq h (← chainOf h inner "K").length 3 "chain after evaluation"
    -- Armed — by the chains alone: the in-leaf part is
    -- unchanged and still below the threshold.
    Test.check h (← ratioDue inner (← inner.fsm.totalGarbageBytes))
      "ratio not armed by the chains"
    Test.check h (!(← ratioDue inner (← treeGarbageBytes inner)))
      "in-leaf ratio armed after the refresh"
    Test.checkEq h (← inner.fsm.totalGarbageBytes)
      ((← treeGarbageBytes inner) + 4 * 4096) "total after the refresh"
    shutdownInner h inner
  if let some inner ← openInner h base (ratioConfig 20 64 10000) then
    -- A funded round collects the versions and frees the
    -- chains; the total returns to zero.
    match ← inner.scheduler.runTaskNow "vacuum" with
    | .error e =>
      Test.check h false s!"run_task_now failed: {repr e.error}"
    | .ok outcome =>
      Test.check h (outcome == .didWork) "funded task round did no work"
    for id in chainPageSet do
      checkState h inner id .free "chain page not freed"
    Test.checkEq h (← inner.fsm.totalGarbageBytes) 0 "total after collection"
    Test.checkEq h (← chainOf h inner "K").length 1 "chain after collection"
    checkTreeClean h inner
    shutdownInner h inner
  if let some db ← openDb h base then
    match ← committedGet h db "K" with
    | some v => Test.checkBytes h v (Test.bytesOf "small") "K after trigger"
    | none => Test.check h false "K missing"
    shutdownDb h db
  cleanup base

private def aggregateRanking (h : Test.Harness) : IO Unit := do
  let base := ← scratchPath "ranking"
  cleanup base
  let keyName (pfx : String) (i : Nat) : String :=
    pfx ++ "-" ++ (String.ofList (List.replicate (3 - (toString i).length) '0'))
      ++ toString i
  if let some db ← openDb h base then
    for i in [0:100] do
      commitPut h db (keyName "a" i) (pattern 200 (i % 251))
      commitPut h db (keyName "z" i) (pattern 200 ((i + 50) % 251))
    -- Leaf A material: six filler keys deleted — six
    -- tombstone cells of in-leaf garbage, no chains.
    match ← db.begin with
    | .error e => Test.check h false s!"begin failed: {repr e.error}"
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      for i in [40:46] do
        match ← tx.delete_ (Test.bytesOf (keyName "a" i)) with
        | .error e =>
          Test.check h false s!"delete failed: {repr e.error}"
        | .ok () => pure ()
      match ← tx.commit with
      | .error e => Test.check h false s!"commit failed: {repr e.error}"
      | .ok () => pure ()
      tx.destroy
    -- Leaf B material: z-500 with two dead versions whose
    -- values are 2-page chains each.
    commitPut h db "z-500" (pattern 5000 1)
    commitPut h db "z-500" (pattern 5000 2)
    commitPutStr h db "z-500" "sv"
    shutdownDb h db
  if let some inner ← openInner h base (ratioConfig 20 1 100000) then
    Test.checkEq h (← chainOf h inner "a-040").length 1 "a-040 tombstone"
    Test.checkEq h (← chainOf h inner "z-500").length 3 "z-500 chain"
    let bPages ← versionChainPages h inner "z-500"
    Test.checkEq h bPages.length 4 "z-500 chain page count"
    -- One page of quantum: exactly one leaf is rewritten,
    -- and by aggregate garbage it is z-500's.
    match ← runVacuumRound inner.vacuumDb with
    | .error e => Test.check h false s!"round failed: {repr e.error}"
    | .ok round =>
      Test.checkEq h round.versionsReclaimed 2 "versions reclaimed"
      Test.checkEq h round.pagesTouched 1 "pages touched"
    Test.checkEq h (← chainOf h inner "z-500").length 1 "z-500 after"
    -- The tombstones were not touched this round.
    Test.checkEq h (← chainOf h inner "a-040").length 1 "a-040 after"
    Test.checkEq h (← chainOf h inner "a-045").length 1 "a-045 after"
    -- z-500's chains were not freed (the quantum went to the
    -- rewrite) — they stay InUse at the refreshed figure.
    for id in bPages do
      checkState h inner id .inUse "z-500 chain page freed early"
      match ← inner.fsm.entry id with
      | some entry =>
        Test.check h (entry.garbageBytes == 4096)
          "z-500 chain figure not refreshed"
      | none => Test.check h false "chain page has no FSM entry"
    checkTreeClean h inner
    shutdownInner h inner
  cleanup base

/-- The phase-1 failure configuration shared by the two
commit phase-1 scenarios (the C++ `.test.conf` there). -/
private def phase1Conf (base logPath : String) : String :=
  "memory.transaction_limit_bytes = 1000000\n" ++
  "vacuum.interval_seconds = 1\n" ++
  "vacuum.dead_percent_threshold = 1\n" ++
  "vacuum.delete_threshold = 100000000\n" ++
  "vacuum.max_pages = 10000\n" ++
  "vacuum.max_ms = 5000\n" ++
  "log.file = " ++ logPath ++ "\n"

private def commitPhase1FailureStaysInvisible (h : Test.Harness) :
    IO Unit := do
  let base := ← scratchPath "phase1fail"
  cleanup base
  let conf := base ++ ".test.conf"
  let logPath := base ++ ".log"
  writeTextFile conf (phase1Conf base logPath)
  if let some db ← openDbWithOptions h base { config_path := conf } then
    commitPutStr h db "victim" "old-value"
    for i in [0:6] do
      commitPutStr h db "churn" ("churn-" ++ toString i)
    -- The failing transaction: an applied insert and an
    -- applied delete first, then a value too large for the
    -- memory limit, which spill-stages and defers to commit
    -- phase 1.
    let big := pattern 2000000 7
    match ← db.begin with
    | .error e => Test.check h false s!"begin failed: {repr e.error}"
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.put (Test.bytesOf "ins") (Test.bytesOf "planted") with
      | .error e => Test.check h false s!"put ins failed: {repr e.error}"
      | .ok () => pure ()
      match ← tx.delete_ (Test.bytesOf "victim") with
      | .error e =>
        Test.check h false s!"delete victim failed: {repr e.error}"
      | .ok () => pure ()
      match ← tx.put (Test.bytesOf "big") big with
      | .error e => Test.check h false s!"put big failed: {repr e.error}"
      | .ok () => pure ()
      -- Damage the spill file under the transaction: phase
      -- 1's read-back of the deferred payload then fails
      -- with Io — the one abort path that publishes without
      -- undo.
      let spill ← findSpillFile base
      Test.check h (!spill.isEmpty) "no spill file found"
      if !spill.isEmpty then
        Test.check h (← truncateFile spill) "spill truncate failed"
      match ← tx.commit with
      | .ok () => Test.check h false "damaged commit succeeded"
      | .error e =>
        Test.check h (e.error == .io) "phase-1 failure error kind"
      tx.destroy
    -- The status entry alone keeps the traces invisible.
    Test.check h (← committedNotFound h db "ins") "ins became visible"
    Test.check h (← committedNotFound h db "big") "big became visible"
    match ← committedGet h db "victim" with
    | some v =>
      Test.checkBytes h v (Test.bytesOf "old-value") "victim was deleted"
    | none => Test.check h false "victim missing"
    -- Scheduler rounds run; after each, the same assertions
    -- must hold.
    let mut lines ← productiveVacuumLines logPath
    for roundNo in [0:2] do
      for i in [0:5] do
        commitPutStr h db "churn"
          ("more-" ++ toString roundNo ++ "-" ++ toString i)
      Test.check h (← waitUntil
        (do return (← productiveVacuumLines logPath) > lines) 60000)
        "no productive round after the failure"
      lines ← productiveVacuumLines logPath
      Test.check h (← committedNotFound h db "ins") "ins became visible"
      Test.check h (← committedNotFound h db "big") "big became visible"
      match ← committedGet h db "victim" with
      | some v =>
        Test.checkBytes h v (Test.bytesOf "old-value") "victim was deleted"
      | none => Test.check h false "victim missing"
    shutdownDb h db
  if let some db ← openDb h base then
    -- After a restart the loser is undone by recovery; the
    -- end state is the same.
    Test.check h (← committedNotFound h db "ins") "ins visible after restart"
    Test.check h (← committedNotFound h db "big") "big visible after restart"
    match ← committedGet h db "victim" with
    | some v =>
      Test.checkBytes h v (Test.bytesOf "old-value")
        "victim changed after restart"
    | none => Test.check h false "victim missing after restart"
    shutdownDb h db
  cleanup base

private def statusOutcomeDropRule (h : Test.Harness) : IO Unit := do
  -- A complete pass drops both outcomes.
  let base := ← scratchPath "dropfull"
  cleanup base
  if let some inner ← createInner h base (quietConfig 64 10000) then
    let _ ← inner.beginSnapshot 501
    inner.publishAborted 501
    let _ ← inner.beginSnapshot 502
    Test.checkEq h (← inner.publishCommitted 502) 1 "committed csn"
    match ← runVacuumRound inner.vacuumDb with
    | .error e => Test.check h false s!"round failed: {repr e.error}"
    | .ok _ => pure ()
    Test.check h ((← inner.statusOf 501).kind == .unknown)
      "aborted outcome kept after a complete pass"
    Test.check h ((← inner.statusOf 502).kind == .unknown)
      "committed outcome kept after a complete pass"
    shutdownInner h inner
  cleanup base
  -- A cut-short round keeps the aborted outcome; the
  -- committed arm is not gated and drops either way.
  let base2 := ← scratchPath "dropcut"
  cleanup base2
  if let some inner ← createInner h base2 (quietConfig 0 100000) then
    let _ ← inner.beginSnapshot 601
    inner.publishAborted 601
    let _ ← inner.beginSnapshot 602
    Test.checkEq h (← inner.publishCommitted 602) 1 "committed csn"
    match ← runVacuumRound inner.vacuumDb with
    | .error e => Test.check h false s!"round failed: {repr e.error}"
    | .ok _ => pure ()
    Test.check h ((← inner.statusOf 601).kind == .aborted)
      "aborted outcome dropped by a cut-short round"
    Test.check h ((← inner.statusOf 602).kind == .unknown)
      "committed outcome kept by a cut-short round"
    shutdownInner h inner
  cleanup base2

private def abortedDropDeferredByReleasedBatch (h : Test.Harness) :
    IO Unit := do
  let base := ← scratchPath "dropdefer"
  cleanup base
  if let some inner ← createInner h base (quietConfig 10000 10000) then
    let _ ← inner.beginSnapshot 501
    inner.publishAborted 501
    let _ ← inner.beginSnapshot 502
    inner.publishAborted 502
    -- A reader's ticket in flight, as a batch stream holds:
    -- the release point a severing in this state records is
    -- the current epoch value, and the deferral for 501 is
    -- registered against it. 502's deferral names a point
    -- the epoch has already passed (0), so it must not
    -- block.
    let ticket ← inner.beginOpTicket
    let releaseAfter ← inner.opTicketsIssued
    inner.deferAbortedOutcomeDrop 501 releaseAfter
    inner.deferAbortedOutcomeDrop 502 0
    -- A complete round runs while the ticket is held: 501's
    -- outcome survives — its batch's quarantine has not
    -- drained — while 502's drops.
    match ← runVacuumRound inner.vacuumDb with
    | .error e => Test.check h false s!"round failed: {repr e.error}"
    | .ok _ => pure ()
    Test.check h ((← inner.statusOf 501).kind == .aborted)
      "deferred outcome dropped early"
    Test.check h ((← inner.statusOf 502).kind == .unknown)
      "undeferred outcome kept"
    -- The stream ends; one more operation issued and drained
    -- moves the oldest active ticket past the release point.
    inner.endOpTicket ticket
    let past ← inner.beginOpTicket
    inner.endOpTicket past
    -- The next complete round re-checks the deferral against
    -- the epoch and now drops the outcome.
    match ← runVacuumRound inner.vacuumDb with
    | .error e => Test.check h false s!"round failed: {repr e.error}"
    | .ok _ => pure ()
    Test.check h ((← inner.statusOf 501).kind == .unknown)
      "deferred outcome kept after the drain"
    shutdownInner h inner
  cleanup base

private def phase1FailureRecordInReleasedBatch (h : Test.Harness) :
    IO Unit := do
  let base := ← scratchPath "phase1batch"
  cleanup base
  let conf := base ++ ".test.conf"
  let logPath := base ++ ".log"
  writeTextFile conf (phase1Conf base logPath)
  if let some db ← openDbWithOptions h base { config_path := conf } then
    -- Garbage committed before any snapshot, so productive
    -- rounds have work even while a snapshot is pinned.
    for i in [0:50] do
      commitPutStr h db "junk" ("junk-" ++ toString i)
    commitPutStr h db "hot" "seed-v0."
    -- The failing transaction: its "hot" update is
    -- memory-staged and applied at call time; the oversized
    -- value spill-stages and defers to commit phase 1, whose
    -- read-back of the damaged spill file fails.
    let big := pattern 2000000 7
    match ← db.begin with
    | .error e => Test.check h false s!"begin failed: {repr e.error}"
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.put (Test.bytesOf "hot") (Test.bytesOf "planted!") with
      | .error e => Test.check h false s!"put hot failed: {repr e.error}"
      | .ok () => pure ()
      match ← tx.put (Test.bytesOf "big") big with
      | .error e => Test.check h false s!"put big failed: {repr e.error}"
      | .ok () => pure ()
      let spill ← findSpillFile base
      Test.check h (!spill.isEmpty) "no spill file found"
      if !spill.isEmpty then
        Test.check h (← truncateFile spill) "spill truncate failed"
      match ← tx.commit with
      | .ok () => Test.check h false "damaged commit succeeded"
      | .error e =>
        Test.check h (e.error == .io) "phase-1 failure error kind"
      tx.destroy
    -- The status entry alone keeps the loser's version
    -- invisible.
    match ← committedGet h db "hot" with
    | some v =>
      Test.checkBytes h v (Test.bytesOf "seed-v0.") "loser version visible"
    | none => Test.check h false "hot missing"
    -- A snapshot pinned now: its walk of "hot" streams every
    -- later version, the loser's record among them.
    match ← db.begin with
    | .error e => Test.check h false s!"begin pinned failed: {repr e.error}"
    | .ok parts =>
      let pinned := Tx.ofParts db.txDb parts
      -- 300 further updates push the loser's record into
      -- spill batches.
      for i in [1:301] do
        commitPutStr h db "hot" (pad8 ("v" ++ toString i))
      -- Rounds run while the snapshot is pinned: the start
      -- lines are the witness.
      let starts ← vacuumStartLines logPath
      for i in [50:55] do
        commitPutStr h db "junk" ("junk-" ++ toString i)
      Test.check h (← waitUntil
        (do return (← vacuumStartLines logPath) >= starts + 2) 90000)
        "rounds did not run under the pin"
      let mut lines ← productiveVacuumLines logPath
      -- After rounds ran over the chain, the pinned walk
      -- still resolves to the seed.
      match ← pinned.get (Test.bytesOf "hot") with
      | .error e =>
        Test.check h false s!"pinned get failed: {repr e.error}"
      | .ok v =>
        Test.checkBytes h v (Test.bytesOf "seed-v0.")
          "pinned walk resolved to the loser"
      match ← pinned.commit with
      | .error e =>
        Test.check h false s!"pinned commit failed: {repr e.error}"
      | .ok () => pure ()
      pinned.destroy
      -- With the snapshot gone, the batches holding the
      -- loser's record become releasable; the rounds that
      -- release them leave every read correct.
      for i in [55:60] do
        commitPutStr h db "junk" ("junk-" ++ toString i)
      Test.check h (← waitUntil
        (do return (← productiveVacuumLines logPath) > lines) 90000)
        "no productive round after the pin released"
      lines ← productiveVacuumLines logPath
      let _ := lines
      match ← committedGet h db "hot" with
      | some v =>
        Test.checkBytes h v (Test.bytesOf "v300....") "hot latest wrong"
      | none => Test.check h false "hot missing"
      Test.check h (← committedNotFound h db "big") "big became visible"
    shutdownDb h db
  if let some db ← openDb h base then
    -- After a restart the loser is undone by recovery; the
    -- end state is the same.
    match ← committedGet h db "hot" with
    | some v =>
      Test.checkBytes h v (Test.bytesOf "v300....")
        "hot latest wrong after restart"
    | none => Test.check h false "hot missing after restart"
    shutdownDb h db
  cleanup base

private def startLineNamesTrigger (h : Test.Harness) : IO Unit := do
  -- Manual: run_task_now and a direct round both report
  -- trigger=manual.
  let base := ← scratchPath "startline"
  cleanup base
  let logPath := base ++ ".log"
  let loaded : LoadedConfig :=
    ⟨{ Config.defaults with
        vacuum_interval_seconds := 0,
        vacuum_dead_percent_threshold := 0,
        vacuum_delete_threshold := 0,
        log_file := logPath }, "test"⟩
  if let some inner ← createInner h base loaded then
    match ← inner.scheduler.runTaskNow "vacuum" with
    | .error e =>
      Test.check h false s!"run_task_now failed: {repr e.error}"
    | .ok _ => pure ()
    match ← runVacuumRound inner.vacuumDb with
    | .error e => Test.check h false s!"round failed: {repr e.error}"
    | .ok _ => pure ()
    shutdownInner h inner
  let text ← readTextFile logPath
  Test.checkEq h (countOccurrences text "[vacuum] start (trigger=manual)") 2
    "manual start lines"
  cleanup base
  -- Garbage-share: with the interval disabled and the delete
  -- arm parked, a garbage-heavy workload can only be
  -- summoned by the garbage-share arm, and the start line
  -- says so.
  let base2 := ← scratchPath "startshare"
  cleanup base2
  let conf2 := base2 ++ ".test.conf"
  let log2 := base2 ++ ".log"
  writeTextFile conf2
    ("vacuum.interval_seconds = 0\n" ++
     "vacuum.dead_percent_threshold = 1\n" ++
     "vacuum.delete_threshold = 100000000\n" ++
     "vacuum.max_pages = 10000\n" ++
     "vacuum.max_ms = 5000\n" ++
     "log.file = " ++ log2 ++ "\n")
  if let some db ← openDbWithOptions h base2 { config_path := conf2 } then
    -- The garbage must be IN-LEAF garbage, so the workload
    -- spreads its dead versions over many keys.
    for k in [0:80] do
      for i in [0:3] do
        commitPut h db ("k" ++ toString k) (pattern 100 (k + i))
    Test.check h (← waitUntil
      (do return Test.strContains (← readTextFile log2)
            "[vacuum] start (trigger=garbage-share)") 30000)
      "no garbage-share round started"
    shutdownDb h db
  cleanup base2

/-- The suite entry point. -/
def run (h : Test.Harness) : IO Unit := do
  registrationAndIdleRound h
  versionCollection h
  hotKeyRelief h
  horizonProtection h
  deleteCollectionAndKeyChain h
  chainFreeingOrder h
  emptyLeafUnlinkAndQuarantine h
  boundedRound h
  crashMidVacuum h
  chainGarbageFigures h
  chainGarbageTrigger h
  aggregateRanking h
  commitPhase1FailureStaysInvisible h
  statusOutcomeDropRule h
  abortedDropDeferredByReleasedBatch h
  phase1FailureRecordInReleasedBatch h
  startLineNamesTrigger h

end Test.VacuumTest
