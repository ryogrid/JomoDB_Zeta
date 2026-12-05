/-
  JomoDB_Zeta Lean port — test suite: byte-level fuzzing
  (tests/fuzz_bytes_test.cpp).

  Part A fuzzes the config parser over mutated config texts
  (30,000 seeded iterations): the parser must return, with
  the same verdict on a repeat parse. Part B builds pristine
  baseline databases (a plain one and one carrying streamed
  artefacts), restores one per iteration, applies one
  seeded mutation, and exercises the copy in a CHILD
  PROCESS under a 30 s parent-enforced timeout: the
  assertion is robustness — clean success or a clean error,
  never a crash or a hang — except mode 9 (streamed-chain
  header corruption), whose exercise additionally requires
  the live streamed values to read back byte-exact or fail
  cleanly (a wrong-bytes success exits 3 and fails the
  iteration).

  All rng draws use the harness's exact std::mt19937_64
  port, so every seeded sequence — the pinned regressions
  5358 and 5366 included — replays bit-for-bit.

  Adaptations:
  - fork/waitpid becomes a spawned child: this binary
    re-invoked with `fuzz-bytes-exercise <base> <mode>`,
    polled with tryWait in 100 ms slices. A signal death in
    the C++ is a distinct report; here any nonzero wait
    status is the failure, naming seed and mode.
  - The C++ globals holding the streamed baselines'
    expected values are recomputed in the child from
    `streamedPattern` (they are deterministic).
  - The streamed chain walk reads page images from the DB
    file right after the driven checkpoint (the file then
    equals the pool state), where the C++ fetches through
    the buffer pool.
  - The JOMODB_FUZZ_BYTES_SEED / argv overrides are manual
    reproduction aids and are not ported; the default
    campaign (150 iterations from seed 1, then the pinned
    seeds) runs in full.
-/
import JomoDB
import JomoDB.Stream
import Test.Harness
import Test.TreeChecker

namespace Test
namespace FuzzBytesTest

open JomoDB Test

private def cleanup (base : String) : IO Unit := do
  removeDbFiles base
  removeQuiet (base ++ ".conf")
  removeQuiet (base ++ ".test.conf")

private def writeTextFile (path text : String) : IO Unit :=
  IO.FS.writeFile ⟨path⟩ text

/-- Reads a whole file through the File layer; a missing
file reads as empty, as the C++ helper does. -/
private def readWholeFile (path : String) : IO ByteArray := do
  match ← File.open path oRdOnly with
  | .error _ => return ByteArray.empty
  | .ok f =>
    let size ← match ← f.size with
      | .ok n => pure n.toNat
      | .error _ => pure 0
    let data ← f.readAt 0 size
    f.close
    match data with
    | .ok bytes => return bytes
    | .error _ => return ByteArray.empty

private def writeWholeFile (path : String)
    (bytes : ByteArray) : IO Unit := do
  match ← File.open path
      (oWrOnly ||| oCreat ||| oTrunc) with
  | .error _ => return
  | .ok f =>
    let _ ← f.writeAt 0 bytes
    f.close

private def padNum (n width : Nat) : String :=
  String.ofList (List.replicate (width - (toString n).length)
    '0') ++ toString n

/-- Existing WAL segment paths of `base`, sorted by index
(the C++ `segment_files`): a directory scan, because WAL
truncation may have removed the low indices, so the set is
not necessarily contiguous from 1. -/
private def segmentPaths (base : String) :
    IO (Array (Nat × String)) := do
  let dbPath := System.FilePath.mk base
  let dir := match dbPath.parent with
    | some p => if p.toString.isEmpty then "." else p.toString
    | none => "."
  let pfx := (dbPath.fileName.getD "") ++ ".wal."
  let entries ← try System.FilePath.readDir ⟨dir⟩
    catch _ => pure #[]
  let mut out : Array (Nat × String) := #[]
  for entry in entries do
    let name := entry.fileName
    if name.toByteArray.size == pfx.toByteArray.size + 10 &&
        name.startsWith pfx then
      out := out.push
        ((name.drop pfx.length).toNat!, entry.path.toString)
  return out.qsort (fun a b => a.1 < b.1)

private def findByte (bytes : ByteArray) (b : UInt8)
    (start : Nat) : Option Nat := Id.run do
  let mut i := start
  while i < bytes.size do
    if bytes[i]! == b then return some i
    i := i + 1
  return none

private def insertBytes (bytes : ByteArray) (pos : Nat)
    (ins : ByteArray) : ByteArray :=
  bytes.extract 0 pos ++ ins ++ bytes.extract pos bytes.size

private def eraseBytes (bytes : ByteArray) (pos len : Nat) :
    ByteArray :=
  bytes.extract 0 pos ++ bytes.extract (pos + len) bytes.size

-- ------------------------------------------------------------------
-- Part A: config text fuzzing.
-- ------------------------------------------------------------------

private def configFuzz (h : Harness) : IO Unit := do
  let seedText := bytesOf (
    "# a comment\n" ++
    "frame_count = 128\n" ++
    "storage.max_key_bytes = 1048576\n" ++
    "storage.max_value_bytes = 10737418240\n" ++
    "checkpoint.interval_seconds = 0\n" ++
    "checkpoint.wal_threshold_bytes = 67108864\n" ++
    "wal.segment_size_bytes = 16384\n" ++
    "vacuum.interval_seconds = 600 # trailing comment\n" ++
    "vacuum.dead_percent_threshold = 20\n" ++
    "vacuum.delete_threshold = 10000\n" ++
    "vacuum.max_pages = 64\n" ++
    "vacuum.max_ms = 25\n" ++
    "scheduler.backoff_max_seconds = 3600\n" ++
    "deadlock.detection_interval_ms = 100\n" ++
    "tx.lock_wait_timeout_ms = 5000\n" ++
    "memory.transaction_limit_bytes = 268435456\n" ++
    "log.file = /tmp/somewhere.log\n" ++
    "log.level = info\n" ++
    "log.max_file_bytes = 16777216\n" ++
    "log.max_files = 5\n" ++
    "log.stderr = false\n")
  let tokens : Array String :=
    #["=", "frame_count", "#", "\n", "  ", "true",
      "log.level =", "0x10", "-1", "1e3", ".."]
  let rng ← MtRng.new 0xC0FFEE
  for _ in [0:30000] do
    let mut text := seedText
    let mutations := 1 + (← rng.below 4).toNat
    for _ in [0:mutations] do
      if text.isEmpty then text := bytesOf "x"
      match (← rng.below 6).toNat with
      | 0 =>
        let pos := (← rng.below text.size.toUInt64).toNat
        let c := (32 + (← rng.below 95)).toUInt8
        text := text.set! pos c
      | 1 =>
        let n := (← rng.below (text.size + 1).toUInt64).toNat
        text := text.extract 0 n
      | 2 =>
        let pos := (← rng.below text.size.toUInt64).toNat
        match findByte text 10 pos with
        | some nl =>
          text := insertBytes text (nl + 1)
            (text.extract pos (nl + 1))
        | none => pure ()
      | 3 =>
        let pos := (← rng.below text.size.toUInt64).toNat
        text := insertBytes text pos
          (bytesOf "99999999999999999999")
      | 4 =>
        let pos := (← rng.below (text.size + 1).toUInt64).toNat
        let tok := tokens[(← rng.below 11).toNat]!
        text := insertBytes text pos (bytesOf tok)
      | _ =>
        let pos := (← rng.below text.size.toUInt64).toNat
        let len := min (1 + (← rng.below 24).toNat)
          (text.size - pos)
        text := eraseBytes text pos len
    if !text.isEmpty then
      let v1 := (Config.parseText (stringOf text) "fuzz").isOk
      let v2 := (Config.parseText (stringOf text) "fuzz").isOk
      check h (v1 == v2) "config fuzz: verdict agreement"
    if (← h.failures.get) > 20 then return

-- ------------------------------------------------------------------
-- Part B: database file fuzzing.
-- ------------------------------------------------------------------

private structure Pristine where
  dbFile : ByteArray
  segments : Array (Nat × ByteArray)
  confText : String
  pageCount : Nat
  streamedPages : Array Nat

private def pristineEmpty : Pristine :=
  { dbFile := ByteArray.empty, segments := #[], confText := "",
    pageCount := 0, streamedPages := #[] }

private def commitPut (h : Harness) (db : Db)
    (key value : ByteArray) : IO Unit := do
  match ← db.begin with
  | .error _ => check h false "build: begin"
  | .ok parts =>
    check h true "build: begin"
    let tx := Tx.ofParts db.txDb parts
    check h (← tx.put key value).isOk "build: put"
    check h (← tx.commit).isOk "build: commit"
    tx.destroy

private def commitStreamPut (h : Harness) (db : Db)
    (key value : ByteArray) (chunk : Nat) : IO Unit := do
  match ← db.begin with
  | .error _ => check h false "build: begin (stream)"
  | .ok parts =>
    check h true "build: begin (stream)"
    let tx := Tx.ofParts db.txDb parts
    match ← tx.streamPut key with
    | .error _ =>
      check h false "build: stream_put open"
      tx.destroy
    | .ok sparts =>
      check h true "build: stream_put open"
      let stream := PutStream.ofParts tx sparts
      let mut pos := 0
      while pos < value.size do
        let n := min chunk (value.size - pos)
        check h (← stream.write
          (value.extract pos (pos + n))).isOk "build: write"
        pos := pos + n
      check h (← stream.finish).isOk "build: finish"
      stream.destroy
      check h (← tx.commit).isOk "build: commit (stream)"
      tx.destroy

/-- The streamed baseline's deterministic pattern. -/
private def streamedPattern (size seed : Nat) : ByteArray :=
  Id.run do
    let mut out := ByteArray.empty
    for i in [0:size] do
      out := out.push
        ((seed * 131 + i * 7 + (i >>> 4)) &&& 0xFF).toUInt8
    return out

private def buildPristine (h : Harness) (base : String)
    (withStreamed : Bool) : IO Pristine := do
  cleanup base
  let mut pristine := pristineEmpty
  pristine := { pristine with confText :=
    "wal.segment_size_bytes = 16384\n" ++
    "checkpoint.interval_seconds = 0\n" ++
    "checkpoint.wal_threshold_bytes = 0\n" ++
    "vacuum.interval_seconds = 0\n" ++
    "vacuum.dead_percent_threshold = 0\n" ++
    "vacuum.delete_threshold = 0\n" }
  writeTextFile (base ++ ".test.conf") pristine.confText
  match ← Db.openWithOptions base
      { frame_count := 128, config_path := base ++ ".test.conf" } with
  | .error _ =>
    check h false "build: open"
    return pristine
  | .ok db =>
    check h true "build: open"
    for i in [0:240] do
      let key := bytesOf ("b" ++ padNum i 3)
      let value := filled ((i * 37) % 280 + 20)
        (('a'.toNat + i % 26).toUInt8)
      commitPut h db key value
    commitPut h db ((filled 1100 'x'.toNat.toUInt8).push
      'A'.toNat.toUInt8) (bytesOf "long-a")
    commitPut h db ((filled 1100 'x'.toNat.toUInt8).push
      'B'.toNat.toUInt8) (bytesOf "long-b")
    commitPut h db (filled 2500 'y'.toNat.toUInt8)
      (bytesOf "long-y")
    commitPut h db (bytesOf "big0") (filled 5000 'p'.toNat.toUInt8)
    commitPut h db (bytesOf "big1") (filled 12000 'q'.toNat.toUInt8)
    commitPut h db (bytesOf "big2") (filled 30000 'r'.toNat.toUInt8)
    commitPut h db (bytesOf "big3") (filled 4032 's'.toNat.toUInt8)
    commitPut h db (bytesOf "big4") (filled 4033 't'.toNat.toUInt8)
    for i in [0:260] do
      let value := bytesOf ("hv" ++ toString i) ++
        filled 36 '.'.toNat.toUInt8
      commitPut h db (bytesOf "hot") value
    for i in [0:240:6] do
      match ← db.begin with
      | .error _ => check h false "build: begin (tombstone)"
      | .ok parts =>
        check h true "build: begin (tombstone)"
        let tx := Tx.ofParts db.txDb parts
        check h (← tx.delete_ (bytesOf ("b" ++ padNum i 3))).isOk
          "build: delete"
        check h (← tx.commit).isOk "build: commit (tombstone)"
        tx.destroy
    match ← db.begin with
    | .error _ => check h false "build: begin (delete big2)"
    | .ok parts =>
      check h true "build: begin (delete big2)"
      let tx := Tx.ofParts db.txDb parts
      check h (← tx.delete_ (bytesOf "big2")).isOk
        "build: delete big2"
      check h (← tx.commit).isOk "build: commit (delete big2)"
      tx.destroy
    if withStreamed then
      commitStreamPut h db (bytesOf "streamed-big")
        (streamedPattern 20000 5) 3000
      commitStreamPut h db (bytesOf "streamed-small")
        (streamedPattern 500 6) 128
      commitStreamPut h db (bytesOf "streamed-gone")
        (streamedPattern 12000 7) 4032
      commitPut h db (bytesOf "streamed-gone") (bytesOf "gone")
    check h (← db.shutdown).isOk "build: shutdown"
    db.destroy
  if withStreamed then
    let loaded : LoadedConfig :=
      { config := { Config.defaults with
          frame_count := 128
          checkpoint_interval_seconds := 0
          checkpoint_wal_threshold_bytes := 0
          vacuum_interval_seconds := 0
          vacuum_dead_percent_threshold := 0
          vacuum_delete_threshold := 0
          vacuum_max_pages := 100000
          vacuum_max_ms := 10000 }
        source := "" }
    match ← DbInner.openExisting base loaded with
    | .error _ => check h false "build: inner open"
    | .ok inner =>
      check h true "build: inner open"
      check h (← Scheduler.runTaskNow inner.scheduler
        "vacuum").isOk "build: vacuum round"
      check h (← Scheduler.runTaskNow inner.scheduler
        "checkpoint").isOk "build: checkpoint round"
      let tree := Tree.new inner.treeDb
      let versionsRef ← IO.mkRef (#[] : Array Tree.VersionInfo)
      check h (← tree.visitChain (bytesOf "streamed-big")
        (fun c => versionsRef.set c)).isOk "build: visit chain"
      let versions ← versionsRef.get
      check h (versions.size == 1) "build: one version"
      if versions.size == 1 then
        let head := versions[0]!.valueChainHead
        check h (head != kNoPage) "build: chain head present"
        let want := (versions[0]!.valueLength.toNat +
          kOverflowPayloadSize - 1) / kOverflowPayloadSize
        let image ← readWholeFile base
        let mut page := head
        let mut pages : Array Nat := #[]
        let mut guard := 0
        while page != kNoPage && guard < 10000 do
          pages := pages.push page.toNat
          let off := page.toNat * kPageSize
          page := loadU64 image (off + 16)
          guard := guard + 1
        pristine := { pristine with streamedPages := pages }
        check h (pages.size == want) "build: chain length"
      check h (← inner.shutdown).isOk "build: inner shutdown"
  let dbFile ← readWholeFile base
  let mut segments : Array (Nat × ByteArray) := #[]
  for (idx, path) in ← segmentPaths base do
    segments := segments.push (idx, ← readWholeFile path)
  pristine := { pristine with dbFile := dbFile, segments := segments, pageCount := dbFile.size / kPageSize }
  cleanup base
  return pristine

/-- Reseals the checksum of the page at `pageOff` in a
file image. -/
private def reseal (file : ByteArray) (pageOff : Nat) :
    ByteArray :=
  let sealed := sealPageChecksum
    (file.extract pageOff (pageOff + kPageSize))
  Id.run do
    let mut out := file
    for i in [0:kPageSize] do
      out := out.set! (pageOff + i) sealed[i]!
    return out

/-- Applies one mutation; returns the mutated file set
and the mode name (the C++ `apply_mutation`). -/
private def applyMutation (rng : MtRng) (files : Pristine)
    (mode : Nat) : IO (Pristine × String) := do
  let mut dbFile := files.dbFile
  let mut segments := files.segments
  let pages := files.pageCount
  let flip : ByteArray → Nat → Nat → Nat → IO ByteArray :=
    fun bytes lo hi count => do
      let mut out := bytes
      for _ in [0:count] do
        if hi > lo then
          let pos := lo + (← rng.below (hi - lo).toUInt64).toNat
          let v := (1 + (← rng.below 255)).toUInt8
          out := out.set! pos (out[pos]! ^^^ v)
      return out
  let name ← match mode with
    | 0 => do
      let count := 1 + (← rng.below 10).toNat
      dbFile ← flip dbFile 0 dbFile.size count
      pure "db-flips"
    | 1 => do
      let page := (← rng.below pages.toUInt64).toNat
      let count := 1 + (← rng.below 6).toNat
      dbFile ← flip dbFile (page * kPageSize)
        (page * kPageSize + 64) count
      pure "header-flips"
    | 2 => do
      let page := (← rng.below pages.toUInt64).toNat
      let off := page * kPageSize
      let fields : Array (Nat × Nat) :=
        if dbFile[off]! == 3 then
          #[(2, 2), (4, 2), (16, 8), (24, 8), (32, 8)]
        else
          #[(0, 1), (2, 2), (4, 2), (6, 2), (16, 8), (24, 2),
            (32, 8), (40, 8)]
      let (foff, width) := fields[(← rng.below
        fields.size.toUInt64).toNat]!
      match width with
      | 1 => do
        dbFile := dbFile.set! (off + foff)
          (← rng.below 256).toUInt8
      | 2 => do
        dbFile := storeU16 dbFile (off + foff)
          (← rng.below 65536).toUInt16
      | _ => do
        dbFile := storeU64 dbFile (off + foff) (← rng.next)
      dbFile := reseal dbFile off
      pure "field-corruption"
    | 3 => do
      let page := (← rng.below pages.toUInt64).toNat
      let off := page * kPageSize
      let bogusVals : Array UInt64 :=
        #[0, 1, 0xFFFFFFFFFFFFFFFF, 777777]
      let bogus := bogusVals[(← rng.below 4).toNat]!
      let field ← if (← rng.below 3) == 0 then
          pure (64 + 8 * (← rng.below 504).toNat)
        else if dbFile[off]! == 3 then
          pure (if (← rng.below 2) == 0 then 16 else 32)
        else
          pure (if (← rng.below 2) == 0 then 16 else 40)
      dbFile := storeU64 dbFile (off + field) bogus
      dbFile := reseal dbFile off
      pure "bogus-reference"
    | 4 => do
      let len := 8192 + (← rng.below
        (dbFile.size - 8192).toUInt64).toNat
      dbFile := dbFile.extract 0 len
      pure "db-truncate"
    | 5 => do
      let page := (← rng.below pages.toUInt64).toNat
      for i in [0:kPageSize] do
        dbFile := dbFile.set! (page * kPageSize + i) 0
      pure "page-zero"
    | 6 => do
      let a := (← rng.below pages.toUInt64).toNat
      let mut b := (← rng.below pages.toUInt64).toNat
      if a == b then b := (b + 1) % pages
      let pageA := dbFile.extract (a * kPageSize)
        ((a + 1) * kPageSize)
      let pageB := dbFile.extract (b * kPageSize)
        ((b + 1) * kPageSize)
      for i in [0:kPageSize] do
        dbFile := dbFile.set! (a * kPageSize + i) pageB[i]!
        dbFile := dbFile.set! (b * kPageSize + i) pageA[i]!
      pure "page-swap"
    | 9 => do
      if files.streamedPages.isEmpty then
        dbFile ← flip dbFile 0 dbFile.size 1
      else
        let page := files.streamedPages[(← rng.below
          files.streamedPages.size.toUInt64).toNat]!
        let off := page * kPageSize
        match (← rng.below 5).toNat with
        | 0 => do dbFile := storeU64 dbFile (off + 24) (← rng.next)
        | 1 => do dbFile := dbFile.set! (off + 1) (dbFile[off + 1]! &&& 0xFD)
        | 2 => do dbFile := storeU64 dbFile (off + 16) (← rng.below (pages + 64).toUInt64)
        | 3 => do dbFile := storeU16 dbFile (off + 4) (← rng.below 8192).toUInt16
        | _ => do dbFile := storeU16 dbFile (off + 2) (← rng.below 8).toUInt16
        dbFile := reseal dbFile off
      pure "streamed-header"
    | 7 => do
      let idx := (← rng.below segments.size.toUInt64).toNat
      let (index, bytes) := segments[idx]!
      let count := 1 + (← rng.below 10).toNat
      let flipped ← flip bytes 0 bytes.size count
      segments := segments.set! idx (index, flipped)
      pure "wal-flips"
    | _ => do
      let idx := (← rng.below segments.size.toUInt64).toNat
      let (index, bytes) := segments[idx]!
      let n := (← rng.below (bytes.size + 1).toUInt64).toNat
      segments := segments.set! idx (index, bytes.extract 0 n)
      pure "wal-truncate"
  return ({ files with dbFile := dbFile, segments := segments }, name)

/-- The child-side exercise (the C++ `exercise`): open the
mutated copy and use it. Exit 0 = clean success, clean
error, or (mode 9) exact streamed reads; exit 3 = a mode-9
misread. -/
def exerciseMain (base : String) (mode : Nat) : IO UInt32 := do
  match ← Db.openWithOptions base
      { frame_count := 64, config_path := base ++ ".test.conf" } with
  | .error _ => return 0  -- clean rejection
  | .ok db =>
    let mut scanned := false
    match ← db.begin with
    | .error _ => pure ()
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.scanRange ByteArray.empty ByteArray.empty with
      | .error _ => pure ()
      | .ok _ =>
        let _ ← tx.get (bytesOf "b100")
        scanned := (← tx.commit).isOk
      tx.destroy
    match ← db.begin with
    | .error _ => pure ()
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.put (bytesOf "fuzz-probe") (bytesOf "x") with
      | .ok _ => let _ ← tx.commit
      | .error _ => let _ ← tx.rollback
      tx.destroy
    if mode == 9 then
      let bigExpected := streamedPattern 20000 5
      let smallExpected := streamedPattern 500 6
      match ← db.begin with
      | .error _ => pure ()
      | .ok parts =>
        let tx := Tx.ofParts db.txDb parts
        let mut misread := false
        match ← tx.get (bytesOf "streamed-big") with
        | .ok v => if v != bigExpected then misread := true
        | .error _ => pure ()
        if !misread then
          match ← tx.get (bytesOf "streamed-small") with
          | .ok v => if v != smallExpected then misread := true
          | .error _ => pure ()
        if !misread then
          match ← tx.streamGet (bytesOf "streamed-big") with
          | .error _ => pure ()
          | .ok gparts =>
            let gs := GetStream.ofParts tx gparts
            if (← gs.size) != bigExpected.size.toUInt64 then
              misread := true
            else
              let mut assembled := ByteArray.empty
              let mut readError := false
              let mut stop := false
              while assembled.size < bigExpected.size && !stop do
                match ← gs.read 5000 with
                | .error _ =>
                  readError := true
                  stop := true
                | .ok chunk =>
                  if chunk.isEmpty then
                    stop := true
                  else
                    assembled := assembled ++ chunk
              if !readError && assembled != bigExpected then
                misread := true
            gs.destroy
        let _ ← tx.rollback
        tx.destroy
        if misread then
          db.destroy
          return 3
    let _ ← db.shutdown
    db.destroy
    if scanned then
      match ← DbInner.openExistingWithOptions base {} with
      | .error _ => pure ()
      | .ok inner =>
        let checker ← TreeChecker.InvariantChecker.new inner
        let _ ← checker.run
        let _ ← inner.shutdown
    return 0

private def recordFailure (h : Harness) (msg : String) :
    IO Unit := do
  h.failures.modify (· + 1)
  IO.eprintln s!"FAIL fuzz_bytes {msg}"

private def dbFuzz (h : Harness) (iterations firstSeed : Nat) :
    IO Unit := do
  let pristineBase ← scratchPath "fuzz_bytes" "pristine"
  let pristine ← buildPristine h pristineBase false
  check h (pristine.pageCount > 10) "pristine baseline size"
  check h (!pristine.segments.isEmpty) "pristine has segments"
  if pristine.pageCount <= 10 then return
  IO.println s!"fuzz_bytes: pristine baseline {pristine.pageCount} pages, {pristine.segments.size} segment(s)"
  let streamedBase ← scratchPath "fuzz_bytes" "pristine-streamed"
  let streamed ← buildPristine h streamedBase true
  check h (streamed.pageCount > 10) "streamed baseline size"
  if streamed.pageCount <= 10 then return
  IO.println s!"fuzz_bytes: streamed baseline {streamed.pageCount} pages, {streamed.streamedPages.size} live streamed-chain page(s)"
  let base ← scratchPath "fuzz_bytes" "case"
  let helper := (← IO.appPath).toString
  let mut mode9Iters := 0
  let mut stop := false
  for iter in [0:iterations] do
    if stop then break
    let seed := firstSeed + iter
    let seedU : UInt64 := seed.toUInt64
    let rng ← MtRng.new (seedU * 0xD1B54A32D192ED03 + 3)
    let targeted := ((seedU * 2654435761) >>> 32) % 5 == 0
    if targeted then mode9Iters := mode9Iters + 1
    let files := if targeted then streamed else pristine
    let mut mode := 9
    if !targeted then mode := (← rng.below 9).toNat
    let (files, modeName) ← applyMutation rng files mode
    cleanup base
    writeWholeFile base files.dbFile
    for (index, bytes) in files.segments do
      writeWholeFile (base ++ ".wal." ++ padNum index 10) bytes
    writeTextFile (base ++ ".test.conf") files.confText
    let spawned ← try
        some <$> IO.Process.spawn
          { cmd := helper
            args := #["fuzz-bytes-exercise", base, toString mode]
            stdin := .null, stdout := .null, stderr := .null }
      catch _ => pure none
    match spawned with
    | none =>
      recordFailure h
        s!"seed {seed} mode {modeName}: spawn failed"
    | some child =>
      let mut status : Option UInt32 := none
      let mut waited := 0
      while status.isNone && waited < 300 do
        match ← child.tryWait with
        | some code => status := some code
        | none =>
          IO.sleep 100
          waited := waited + 1
      match status with
      | none =>
        child.kill
        let _ ← child.wait
        recordFailure h s!"seed {seed} mode {modeName}: hang (child killed after 30 s)"
      | some code =>
        if code == 0 then
          h.checks.modify (· + 1)
        else
          recordFailure h
            s!"seed {seed} mode {modeName}: child exit status {code}"
    if (← h.failures.get) > 10 then stop := true
  if iterations > 1 then
    IO.println s!"fuzz_bytes: {mode9Iters} of {iterations} iterations ran mode 9 against the live streamed chain"
  cleanup base

/-- The suite entry point. -/
def runFuzzBytesTest (h : Harness) : IO Unit := do
  configFuzz h
  dbFuzz h 150 1
  dbFuzz h 1 5358
  dbFuzz h 1 5366

end FuzzBytesTest
end Test
