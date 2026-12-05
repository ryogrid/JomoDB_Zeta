/-
Port of `tests/stream_test.cpp`: the streaming API
(design-mvcc/08) — Tx::stream_put, Tx::stream_get and
Tx::stream_scan_range, the one-stream slot, the streamed
overflow-chain format, chain-resident staged entries, the
scan cursor, and the error/abort rules of 08 section 7.
Check-for-check correspondence with the C++ file, including
the FCW-reworked scenarios (fcw_stream_put, stream_locking
part 1 in its retry form).

Adaptations:
- Handles live in Type 1, so helpers traffic in the
  Type-0 parts (`Tx.BeginParts`, `PutStreamParts`, ...) and
  each scenario assembles its handles with `Tx.ofParts` /
  `PutStream.ofParts` / ... in place, as in the earlier
  batches; handles are destroyed explicitly where the C++
  relies on destructors, and a stream the C++ destroys by
  scope exit mid-scenario (the abort_discards unfinished
  stream, the chain_reclamation one) is destroyed by an
  explicit `destroy` call at the same point.
- The RLIMIT_FSIZE fault injection maps to the File shim's
  `capFileSize` / `restoreFileSize` pair, as in the log and
  tx suites; the getrlimit CHECK maps to checking the
  shim's result.
- The DbInner-level used-page probes fold the C++ Options
  frame count (64) into the LoadedConfig, as in the spill
  suite; the tree checker is the port's `InvariantChecker`.
- std::thread + atomics in stream_locking map to a
  dedicated-priority IO task plus IO.Ref flags; the 300 ms
  sleeps are IO.sleep.
- The moved-from GetStream of handle_semantics has no
  direct counterpart (Lean handles are shared values, not
  moved); the inert husk is reproduced by constructing a
  GetStream over a fresh inert state with owner id 0, which
  is exactly the state a moved-from C++ stream is in: read
  reports TxNotActive, size() is 0, close() is a no-op that
  frees nothing. Moving the Tx needs no counterpart (the
  port's handles already share the heap-held state).
- std::filesystem::resize_file (read_io_error_aborts) is
  a read-prefix/rewrite through the File layer.
-/
import JomoDB.Api
import JomoDB.Config
import JomoDB.File
import JomoDB.Page
import JomoDB.Tree
import JomoDB.Tx
import JomoDB.Stream
import JomoDB.Vacuum
import JomoDB.Db
import JomoDB.Open
import Test.Harness
import Test.TreeChecker

namespace Test.StreamTest

open JomoDB

private def scratch (name : String) : IO String :=
  Test.scratchPath "stream" name

private def cleanup (base : String) : IO Unit := do
  removeDbFiles base
  removeQuiet (base ++ ".conf")
  removeQuiet (base ++ ".test.conf")

/-- The C++ `pattern(size, seed)`: byte i is
(i * 131 + seed * 7 + (i >> 8)) & 0xFF. -/
private def pattern (size seed : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in [0:size] do
    out := out.push ((i * 131 + seed * 7 + (i >>> 8)) &&& 0xFF).toUInt8
  return out

/-- A LoadedConfig with every vacuum trigger disarmed (the
C++ `quiet_config`), with the frame count folded in. -/
private def quietConfig (frame maxPages maxMs : UInt64) :
    LoadedConfig where
  config := { Config.defaults with
    frame_count := frame
    vacuum_interval_seconds := 0
    vacuum_dead_percent_threshold := 0
    vacuum_delete_threshold := 0
    vacuum_max_pages := maxPages
    vacuum_max_ms := maxMs }
  source := ""

/-- checkErr without the Repr requirement (ByteArray
results), as in the spill suite. -/
private def expectErr (h : Harness) (r : Except ErrorState α)
    (e : Error) (msg : String) : IO Unit := do
  h.checks.modify (· + 1)
  match r with
  | .error es =>
    if es.error != e then
      h.failures.modify (· + 1)
      IO.eprintln s!"FAIL: {msg}: got error {es.error}, want {e}"
  | .ok _ =>
    h.failures.modify (· + 1)
    IO.eprintln s!"FAIL: {msg}: got ok, want error {e}"

private def beginParts (h : Harness) (db : Db) :
    IO (Option Tx.BeginParts) := do
  match ← db.begin with
  | .error es => check h false s!"begin failed: {es.error}"; return none
  | .ok parts => return some parts

private def openDb (h : Harness) (base : String) :
    IO (Option Db) := do
  match ← Db.open base with
  | .error es => check h false s!"Db.open failed: {es.error}"; return none
  | .ok db => return some db

private def openPut (h : Harness) (tx : Tx) (key : ByteArray) :
    IO (Option PutStreamParts) := do
  match ← tx.streamPut key with
  | .error es =>
    check h false s!"stream_put open failed: {es.error}"; return none
  | .ok parts => return some parts

private def openGet (h : Harness) (tx : Tx) (key : ByteArray) :
    IO (Option GetStreamParts) := do
  match ← tx.streamGet key with
  | .error es =>
    check h false s!"stream_get open failed: {es.error}"; return none
  | .ok parts => return some parts

private def openScan (h : Harness) (tx : Tx)
    (start finish : ByteArray) : IO (Option ScanStreamParts) := do
  match ← tx.streamScanRange start finish with
  | .error es =>
    check h false s!"stream_scan_range open failed: {es.error}"
    return none
  | .ok parts => return some parts

/-- Writes `value` through the stream in chunks of `chunk`
bytes; false when any write fails. -/
private def writeInChunks (ps : PutStream) (value : ByteArray)
    (chunk : Nat) : IO Bool := do
  let mut pos := 0
  let mut ok := true
  while pos < value.size do
    let n := min chunk (value.size - pos)
    match ← ps.write (value.extract pos (pos + n)) with
    | .error _ => ok := false; break
    | .ok _ => pos := pos + n
  return ok

/-- Reads a GetStream to its end in chunks of `chunk`
bytes, checking every read. -/
private def readAllGet (h : Harness) (gs : GetStream)
    (chunk : Nat) : IO ByteArray := do
  let mut out := ByteArray.empty
  let mut done := false
  while !done do
    match ← gs.read chunk with
    | .error es =>
      check h false s!"read_all_get: read failed: {es.error}"
      done := true
    | .ok bytes =>
      if bytes.size == 0 then done := true
      else out := out ++ bytes
  return out

/-- Reads one scan entry's key fully, in chunks. -/
private def readScanKey (h : Harness) (ss : ScanStream)
    (chunk : Nat) : IO ByteArray := do
  let mut out := ByteArray.empty
  let mut done := false
  while !done do
    match ← ss.readKey chunk with
    | .error es =>
      check h false s!"read_scan_key: read failed: {es.error}"
      done := true
    | .ok bytes =>
      if bytes.size == 0 then done := true
      else out := out ++ bytes
  return out

/-- Reads one scan entry's value fully, in chunks. -/
private def readScanValue (h : Harness) (ss : ScanStream)
    (chunk : Nat) : IO ByteArray := do
  let mut out := ByteArray.empty
  let mut done := false
  while !done do
    match ← ss.readValue chunk with
    | .error es =>
      check h false s!"read_scan_value: read failed: {es.error}"
      done := true
    | .ok bytes =>
      if bytes.size == 0 then done := true
      else out := out ++ bytes
  return out

private def commitPut (h : Harness) (db : Db) (key val : ByteArray) :
    IO Unit := do
  let some bp ← beginParts h db | return
  let tx := Tx.ofParts db.txDb bp
  check h (← tx.put key val).isOk "commit_put: put"
  check h (← tx.commit).isOk "commit_put: commit"
  tx.destroy

/-- Commits `value` under `key` through a stream_put written
in chunks of `chunk` bytes. -/
private def commitStreamPut (h : Harness) (db : Db)
    (key value : ByteArray) (chunk : Nat) : IO Unit := do
  let some bp ← beginParts h db | return
  let tx := Tx.ofParts db.txDb bp
  let some pp ← openPut h tx key | tx.destroy; return
  let ps := PutStream.ofParts tx pp
  check h (← writeInChunks ps value chunk) "commit_stream_put: writes"
  checkEq h (← ps.bytesWritten) value.size.toUInt64
    "commit_stream_put: bytes_written"
  check h (← ps.finish).isOk "commit_stream_put: finish"
  ps.destroy
  check h (← tx.commit).isOk "commit_stream_put: commit"
  tx.destroy

private def committedGet (h : Harness) (db : Db)
    (key : ByteArray) : IO (Option ByteArray) := do
  let some bp ← beginParts h db | return none
  let tx := Tx.ofParts db.txDb bp
  let got ← tx.get key
  check h (← tx.commit).isOk "committed_get: commit"
  tx.destroy
  return match got with
    | .ok v => some v
    | .error _ => none

private def committedNotFound (h : Harness) (db : Db)
    (key : ByteArray) : IO Bool := do
  let some bp ← beginParts h db | return false
  let tx := Tx.ofParts db.txDb bp
  let got ← tx.get key
  check h (← tx.rollback).isOk "committed_not_found: rollback"
  tx.destroy
  return match got with
    | .error es => es.error == .notFound
    | .ok _ => false

private def copyFileBytes (h : Harness) (src dst : String) :
    IO Unit := do
  match ← File.open src oRdOnly with
  | .error _ => check h false s!"copy open {src}"
  | .ok f =>
    let size ← match ← f.size with
      | .ok n => pure n
      | .error _ => pure 0
    let data ← f.readAt 0 size.toNat
    f.close
    match data with
    | .error _ => check h false s!"copy read {src}"
    | .ok bytes =>
      match ← File.open dst (oRdWr ||| oCreat ||| oTrunc) with
      | .error _ => check h false s!"copy create {dst}"
      | .ok out =>
        check h (← out.writeAt 0 bytes).isOk s!"copy write {dst}"
        out.close

/-- Copies the database file and every WAL segment of
`base` to `copyBase`, preserving segment suffixes (the C++
`freeze_copy`). -/
private def freezeCopy (h : Harness) (base copyBase : String) :
    IO Unit := do
  removeDbFiles copyBase
  copyFileBytes h base copyBase
  let path := System.FilePath.mk base
  let fileName := path.fileName.getD ""
  let copyName := (System.FilePath.mk copyBase).fileName.getD ""
  let dir : String := match path.parent with
    | some p => if p.toString.isEmpty then "." else p.toString
    | none => "."
  let pfx := fileName ++ ".wal."
  let entries ← try System.FilePath.readDir ⟨dir⟩ catch _ => pure #[]
  for entry in entries do
    let name := entry.fileName
    if name.length == pfx.length + 10 && name.startsWith pfx then
      copyFileBytes h entry.path.toString
        (dir ++ "/" ++ copyName ++ ".wal." ++ name.drop pfx.length)

/-- Used pages (page count minus FSM free count) of `base`,
measured at the DbInner level with a quiet config. -/
private def usedPages (h : Harness) (base : String)
    (maxPages maxMs : UInt64) : IO Nat := do
  match ← DbInner.openExisting base (quietConfig 64 maxPages maxMs) with
  | .error es =>
    check h false s!"used_pages: open failed: {es.error}"
    return 0
  | .ok inner =>
    let used := (← inner.pageCount).toNat - (← inner.fsm.freePageCount)
    check h (← inner.shutdown).isOk "used_pages: shutdown"
    return used

/-- `"k\xff"`-style upper bounds: the key bytes plus 0xFF. -/
private def keyFF (s : String) : ByteArray :=
  s.toUTF8 ++ ⟨#[0xFF]⟩

/-- Item 1: round-trips at the boundary sizes. -/
private def roundTrips (h : Harness) : IO Unit := do
  let base ← scratch "roundtrip"
  cleanup base
  let sizes : Array Nat :=
    #[0, 1, 100, 1024, 1025, 5055, 5056, 5057, 9088, 9089,
      100000, 3 * 1024 * 1024 + 123]
  if let some db ← openDb h base then
    for i in [0:sizes.size] do
      let size := sizes[i]!
      let key := bytesOf s!"k{i}"
      let value := pattern size i
      let chunk := if size <= 6000 then (if i % 3 == 0 then 1 else 7)
        else 65536 - 1
      commitStreamPut h db key value chunk
      let got ← committedGet h db key
      check h got.isSome "round_trips: committed get"
      if let some g := got then
        checkBytes h g value "round_trips: value"
      if let some bp ← beginParts h db then
        let tx := Tx.ofParts db.txDb bp
        if let some gp ← openGet h tx key then
          let gs := GetStream.ofParts tx gp
          checkEq h (← gs.size) size.toUInt64 "round_trips: stream size"
          let read ← readAllGet h gs 4099
          checkBytes h read value "round_trips: streamed value"
          gs.close
          gs.destroy
          check h (← tx.commit).isOk "round_trips: commit"
        tx.destroy
    check h (← db.shutdown).isOk "round_trips: shutdown"
  if let some db ← openDb h base then
    for i in [0:sizes.size] do
      let key := bytesOf s!"k{i}"
      let value := pattern sizes[i]! i
      let got ← committedGet h db key
      check h got.isSome "round_trips: reopened get"
      if let some g := got then
        checkBytes h g value "round_trips: reopened value"
    check h (← db.shutdown).isOk "round_trips: shutdown 2"
  cleanup base

/-- Item 2: read-your-writes holds only after finish(). -/
private def readYourWritesAfterFinish (h : Harness) : IO Unit := do
  let base ← scratch "ryw"
  cleanup base
  let some db ← openDb h base | return
  commitPut h db (bytesOf "k") (bytesOf "old-value")
  let fresh := pattern 9000 3
  if let some bp ← beginParts h db then
    let tx := Tx.ofParts db.txDb bp
    if let some pp ← openPut h tx (bytesOf "k") then
      let ps := PutStream.ofParts tx pp
      check h (← writeInChunks ps fresh 3000) "ryw: writes"
      let during ← tx.get (bytesOf "k")
      check h during.isOk "ryw: get during"
      if let .ok v := during then
        checkBytes h v (bytesOf "old-value") "ryw: old during"
      check h (← ps.finish).isOk "ryw: finish"
      ps.destroy
      let after ← tx.get (bytesOf "k")
      check h after.isOk "ryw: get after"
      if let .ok v := after then
        checkBytes h v fresh "ryw: fresh after"
      let other ← committedGet h db (bytesOf "k")
      check h other.isSome "ryw: other get"
      if let some v := other then
        checkBytes h v (bytesOf "old-value") "ryw: other old"
      check h (← tx.commit).isOk "ryw: commit"
    tx.destroy
  let now ← committedGet h db (bytesOf "k")
  check h now.isSome "ryw: now get"
  if let some v := now then
    checkBytes h v fresh "ryw: now fresh"
  if let some bp ← beginParts h db then
    let tx := Tx.ofParts db.txDb bp
    if let some pp ← openPut h tx (bytesOf "absent") then
      let ps := PutStream.ofParts tx pp
      check h (← writeInChunks ps (bytesOf "v") 1) "ryw: writes 2"
      let missing ← tx.get (bytesOf "absent")
      expectErr h missing .notFound "ryw: absent during"
      check h (← ps.finish).isOk "ryw: finish 2"
      ps.destroy
      let present ← tx.get (bytesOf "absent")
      check h present.isOk "ryw: present after"
      if let .ok v := present then
        checkBytes h v (bytesOf "v") "ryw: present value"
      check h (← tx.commit).isOk "ryw: commit 2"
    tx.destroy
  check h (← db.shutdown).isOk "ryw: shutdown"
  cleanup base

/-- Item 3: snapshot isolation of read streams. -/
private def snapshotIsolation (h : Harness) : IO Unit := do
  let base ← scratch "snapshot"
  cleanup base
  let some db ← openDb h base | return
  let v1 := pattern 6000 1
  let v2 := pattern 7000 2
  commitStreamPut h db (bytesOf "k") v1 4096
  if let some bp ← beginParts h db then
    let oldTx := Tx.ofParts db.txDb bp
    if let some gp ← openGet h oldTx (bytesOf "k") then
      let gs := GetStream.ofParts oldTx gp
      commitStreamPut h db (bytesOf "k") v2 4096
      let read ← readAllGet h gs 1024
      checkBytes h read v1 "snapshot: old stream serves v1"
      gs.close
      gs.destroy
    check h (← oldTx.commit).isOk "snapshot: old commit"
    oldTx.destroy
  if let some bp ← beginParts h db then
    let tx := Tx.ofParts db.txDb bp
    if let some gp ← openGet h tx (bytesOf "k") then
      let gs := GetStream.ofParts tx gp
      let read ← readAllGet h gs 1024
      checkBytes h read v2 "snapshot: new stream serves v2"
      gs.close
      gs.destroy
    check h (← tx.commit).isOk "snapshot: commit"
    tx.destroy
  if let some bp ← beginParts h db then
    let scanTx := Tx.ofParts db.txDb bp
    commitPut h db (bytesOf "k") (bytesOf "third")
    if let some sp ← openScan h scanTx (bytesOf "k") (keyFF "k") then
      let ss := ScanStream.ofParts scanTx sp
      match ← ss.next with
      | .error es => check h false s!"snapshot: scan next {es.error}"
      | .ok has => check h has "snapshot: scan has entry"
      let value ← readScanValue h ss 2048
      checkBytes h value v2 "snapshot: scan serves v2"
      ss.close
      ss.destroy
    check h (← scanTx.rollback).isOk "snapshot: scan rollback"
    scanTx.destroy
  check h (← db.shutdown).isOk "snapshot: shutdown"
  cleanup base

/-- FCW at stream open: stream_put on a key whose head was
committed after the snapshot fails at open with TxAborted. -/
private def fcwStreamPut (h : Harness) : IO Unit := do
  let base ← scratch "fcwstream"
  cleanup base
  let some db ← openDb h base | return
  commitPut h db (bytesOf "k") (bytesOf "v0")
  if let some bp ← beginParts h db then
    let t := Tx.ofParts db.txDb bp
    commitPut h db (bytesOf "k") (bytesOf "v1")
    match ← t.streamPut (bytesOf "k") with
    | .ok parts =>
      check h false "fcw: open should have aborted"
      (PutStream.ofParts t parts).destroy
    | .error es =>
      check h (es.error == .txAborted) "fcw: open aborted"
    let committed ← t.commit
    expectErr h committed .txNotActive "fcw: commit after abort"
    t.destroy
  let now ← committedGet h db (bytesOf "k")
  check h now.isSome "fcw: get"
  if let some v := now then
    checkBytes h v (bytesOf "v1") "fcw: v1 stands"
  if let some bp ← beginParts h db then
    let t := Tx.ofParts db.txDb bp
    if let some pp ← openPut h t (bytesOf "k") then
      let ps := PutStream.ofParts t pp
      check h (← writeInChunks ps (bytesOf "v2") 1) "fcw: writes"
      check h (← ps.finish).isOk "fcw: finish"
      ps.destroy
    check h (← t.commit).isOk "fcw: commit"
    t.destroy
  let after ← committedGet h db (bytesOf "k")
  check h after.isSome "fcw: get 2"
  if let some v := after then
    checkBytes h v (bytesOf "v2") "fcw: v2 stands"
  check h (← db.shutdown).isOk "fcw: shutdown"
  cleanup base

/-- Item 4: abort discards — rollback of a finished stream,
destruction of an unfinished one, commit with a put stream
open (TxAborted), commit with a read stream open (implicit
close); every chain page returns to the free pool. -/
private def abortDiscards (h : Harness) : IO Unit := do
  let base ← scratch "abort"
  cleanup base
  if let some db ← openDb h base then
    commitPut h db (bytesOf "stable") (bytesOf "keep-me")
    check h (← db.shutdown).isOk "abort: shutdown 1"
  let baseline ← usedPages h base 64 1000
  if let some db ← openDb h base then
    if let some bp ← beginParts h db then
      let tx := Tx.ofParts db.txDb bp
      if let some pp ← openPut h tx (bytesOf "gone") then
        let ps := PutStream.ofParts tx pp
        check h (← writeInChunks ps (pattern 9000 5) 4096)
          "abort: writes"
        check h (← ps.finish).isOk "abort: finish"
        ps.destroy
      check h (← tx.rollback).isOk "abort: rollback"
      tx.destroy
    check h (← committedNotFound h db (bytesOf "gone"))
      "abort: gone absent"
    if let some bp ← beginParts h db then
      let tx := Tx.ofParts db.txDb bp
      if let some pp ← openPut h tx (bytesOf "gone2") then
        let ps := PutStream.ofParts tx pp
        check h (← writeInChunks ps (pattern 20000 6) 4096)
          "abort: writes 2"
        ps.destroy  -- destroyed unfinished: aborts the tx
      let after ← tx.put (bytesOf "x") (bytesOf "y")
      expectErr h after .txNotActive "abort: put after abandon"
      tx.destroy
    check h (← committedNotFound h db (bytesOf "gone2"))
      "abort: gone2 absent"
    if let some bp ← beginParts h db then
      let tx := Tx.ofParts db.txDb bp
      if let some pp ← openPut h tx (bytesOf "gone3") then
        let ps := PutStream.ofParts tx pp
        check h (← writeInChunks ps (pattern 9000 7) 4096)
          "abort: writes 3"
        let committed ← tx.commit
        expectErr h committed .txAborted
          "abort: commit with open put stream"
        let write ← ps.write (bytesOf "z")
        expectErr h write .txNotActive "abort: write after abort"
        ps.destroy
      tx.destroy
    check h (← committedNotFound h db (bytesOf "gone3"))
      "abort: gone3 absent"
    if let some bp ← beginParts h db then
      let tx := Tx.ofParts db.txDb bp
      check h (← tx.put (bytesOf "other") (bytesOf "1")).isOk
        "abort: put other"
      if let some gp ← openGet h tx (bytesOf "stable") then
        let gs := GetStream.ofParts tx gp
        check h (← tx.commit).isOk "abort: commit with read stream"
        let read ← gs.read 4
        expectErr h read .txNotActive "abort: read after commit"
        gs.destroy
      tx.destroy
    let stable ← committedGet h db (bytesOf "stable")
    check h stable.isSome "abort: stable get"
    if let some v := stable then
      checkBytes h v (bytesOf "keep-me") "abort: stable value"
    check h (← db.shutdown).isOk "abort: shutdown 2"
  checkEq h (← usedPages h base 64 1000) baseline
    "abort: pages reclaimed"
  cleanup base

/-- Items 5 and 12: crash behaviour via frozen copies —
mid-stream (in the publication-lag window) and after
finish(), both uncommitted. -/
private def crashMidStream (h : Harness) : IO Unit := do
  let base ← scratch "crash"
  let copy ← scratch "crashcopy"
  let precopy ← scratch "crashpre"
  let copy2 ← scratch "crashcopy2"
  cleanup base
  cleanup copy
  cleanup precopy
  if let some db ← openDb h base then
    commitPut h db (bytesOf "stable") (bytesOf "keep-me")
    freezeCopy h base precopy
    let baselineUsed ← usedPages h precopy 64 1000
    cleanup precopy
    if let some bp ← beginParts h db then
      let tx := Tx.ofParts db.txDb bp
      if let some pp ← openPut h tx (bytesOf "partial") then
        let ps := PutStream.ofParts tx pp
        check h (← writeInChunks ps (pattern 10000 8) 3000)
          "crash: writes"
        -- A second transaction's commit flushes the WAL
        -- through the stream's first PageImage, so the
        -- frozen copy contains the publication-lag window.
        commitPut h db (bytesOf "flushmark") (bytesOf "x")
        freezeCopy h base copy
        check h (← tx.rollback).isOk "crash: rollback"
        ps.destroy
      tx.destroy
    if let some bp ← beginParts h db then
      let tx := Tx.ofParts db.txDb bp
      if let some pp ← openPut h tx (bytesOf "finished") then
        let ps := PutStream.ofParts tx pp
        check h (← writeInChunks ps (pattern 9000 9) 4096)
          "crash: writes 2"
        check h (← ps.finish).isOk "crash: finish 2"
        ps.destroy
        freezeCopy h base copy2
        check h (← tx.rollback).isOk "crash: rollback 2"
      tx.destroy
    check h (← db.shutdown).isOk "crash: shutdown"
    for frozen in [copy, copy2] do
      if let some rd ← openDb h frozen then
        check h (← committedNotFound h rd (bytesOf "partial"))
          "crash: partial absent"
        check h (← committedNotFound h rd (bytesOf "finished"))
          "crash: finished absent"
        let stable ← committedGet h rd (bytesOf "stable")
        check h stable.isSome "crash: stable get"
        if let some v := stable then
          checkBytes h v (bytesOf "keep-me") "crash: stable value"
        check h (← rd.shutdown).isOk "crash: reopened shutdown"
      match ← DbInner.openExistingWithOptions frozen
          Options.defaults with
      | .error es => check h false s!"crash: checker open {es.error}"
      | .ok inner =>
        let checker ← TreeChecker.InvariantChecker.new inner
        let ok ← checker.run
        if !ok then
          IO.eprintln s!"tree checker: {← checker.why}"
        check h ok "crash: tree checker"
        check h (← inner.shutdown).isOk "crash: checker shutdown"
      if frozen == copy then
        checkEq h (← usedPages h frozen 64 1000) baselineUsed
          "crash: tail reclaimed"
      cleanup frozen
  cleanup base

/-- Item 6: scan streaming — every value home, the at-open
overlay, empty ranges, past-the-end next(), accessors
before the first next(), a batch-resident version. -/
private def scanStreaming (h : Harness) : IO Unit := do
  let base ← scratch "scan"
  cleanup base
  let some db ← openDb h base | return
  commitPut h db (bytesOf "a-inline") (bytesOf "small")
  let chained := pattern 9000 11
  commitPut h db (bytesOf "b-chained") chained
  let streamed := pattern 12000 12
  commitStreamPut h db (bytesOf "c-streamed") streamed 5000
  let bigKey := filled 2000 'K'.toNat.toUInt8
  let bigValue := pattern 6000 13
  commitStreamPut h db bigKey bigValue 4096
  commitPut h db (bytesOf "z-last") (bytesOf "end")
  if let some bp ← beginParts h db then
    let tx := Tx.ofParts db.txDb bp
    if let some sp ← openScan h tx ByteArray.empty ByteArray.empty then
      let ss := ScanStream.ofParts tx sp
      let ks ← ss.keySize
      expectErr h ks .invalidArgument "scan: key_size before next"
      let rk ← ss.readKey 8
      expectErr h rk .invalidArgument "scan: read_key before next"
      let mut keys : Array ByteArray := #[]
      let mut values : Array ByteArray := #[]
      let mut loopDone := false
      while !loopDone do
        match ← ss.next with
        | .error es =>
          check h false s!"scan: next failed: {es.error}"
          loopDone := true
        | .ok false => loopDone := true
        | .ok true =>
          let key ← readScanKey h ss 777
          let value ← readScanValue h ss 1031
          let ksr ← ss.keySize
          check h ksr.isOk "scan: key_size ok"
          if let .ok n := ksr then
            checkEq h n key.size.toUInt64 "scan: key_size value"
          let vsr ← ss.valueSize
          check h vsr.isOk "scan: value_size ok"
          if let .ok n := vsr then
            checkEq h n value.size.toUInt64 "scan: value_size value"
          keys := keys.push key
          values := values.push value
      match ← ss.next with
      | .error es => check h false s!"scan: past-end {es.error}"
      | .ok has => check h (!has) "scan: past end false"
      ss.close
      ss.destroy
      checkEq h keys.size 5 "scan: entry count"
      if keys.size == 5 then
        checkBytes h keys[0]! bigKey "scan: key 0"
        checkBytes h values[0]! bigValue "scan: value 0"
        checkBytes h keys[1]! (bytesOf "a-inline") "scan: key 1"
        checkBytes h values[1]! (bytesOf "small") "scan: value 1"
        checkBytes h keys[2]! (bytesOf "b-chained") "scan: key 2"
        checkBytes h values[2]! chained "scan: value 2"
        checkBytes h keys[3]! (bytesOf "c-streamed") "scan: key 3"
        checkBytes h values[3]! streamed "scan: value 3"
        checkBytes h keys[4]! (bytesOf "z-last") "scan: key 4"
        checkBytes h values[4]! (bytesOf "end") "scan: value 4"
    check h (← tx.commit).isOk "scan: commit"
    tx.destroy
  if let some bp ← beginParts h db then
    let tx := Tx.ofParts db.txDb bp
    if let some sp ← openScan h tx (bytesOf "m") (bytesOf "m") then
      let ss := ScanStream.ofParts tx sp
      match ← ss.next with
      | .error es => check h false s!"scan: empty next {es.error}"
      | .ok has => check h (!has) "scan: empty range"
      ss.close
      ss.destroy
    check h (← tx.rollback).isOk "scan: empty rollback"
    tx.destroy
  if let some bp ← beginParts h db then
    let tx := Tx.ofParts db.txDb bp
    let overlayValue := pattern 1200000 95
    check h (← tx.put (bytesOf "a-inline") (pattern 1500000 96)).isOk
      "scan: overlay spill put"
    check h (← tx.delete_ (bytesOf "a-inline")).isOk
      "scan: overlay delete"
    check h (← tx.put (bytesOf "b-chained") (bytesOf "overlaid")).isOk
      "scan: overlay applied put"
    check h (← tx.put (bytesOf "c-streamed") overlayValue).isOk
      "scan: overlay deferred put"
    if let some sp ← openScan h tx ByteArray.empty (bytesOf "d") then
      let ss := ScanStream.ofParts tx sp
      let mut keys : Array ByteArray := #[]
      let mut values : Array ByteArray := #[]
      let mut loopDone := false
      while !loopDone do
        match ← ss.next with
        | .error es =>
          check h false s!"scan: overlay next failed: {es.error}"
          loopDone := true
        | .ok false => loopDone := true
        | .ok true =>
          keys := keys.push (← readScanKey h ss 64)
          values := values.push (← readScanValue h ss 65536)
      ss.close
      ss.destroy
      checkEq h keys.size 3 "scan: overlay count"
      if keys.size == 3 then
        checkBytes h keys[0]! bigKey "scan: overlay key 0"
        checkBytes h values[0]! bigValue "scan: overlay value 0"
        checkBytes h keys[1]! (bytesOf "b-chained")
          "scan: overlay key 1"
        checkBytes h values[1]! (bytesOf "overlaid")
          "scan: overlay value 1"
        checkBytes h keys[2]! (bytesOf "c-streamed")
          "scan: overlay key 2"
        checkBytes h values[2]! overlayValue "scan: overlay value 2"
    check h (← tx.rollback).isOk "scan: overlay rollback"
    tx.destroy
  commitPut h db (bytesOf "batched") (pattern 200 20)
  if let some bp ← beginParts h db then
    let old := Tx.ofParts db.txDb bp
    for i in [0:16] do
      commitPut h db (bytesOf "batched") (pattern 200 (21 + i))
    if let some sp ← openScan h old (bytesOf "batched")
        (keyFF "batched") then
      let ss := ScanStream.ofParts old sp
      match ← ss.next with
      | .error es => check h false s!"scan: batch next {es.error}"
      | .ok has => check h has "scan: batch has entry"
      let value ← readScanValue h ss 64
      checkBytes h value (pattern 200 20) "scan: batch value"
      ss.close
      ss.destroy
    check h (← old.rollback).isOk "scan: batch rollback"
    old.destroy
  check h (← db.shutdown).isOk "scan: shutdown"
  cleanup base

/-- Opens stream kind `kind` (0 put, 1 get, 2 scan) on
`tx` as a second stream: the error it failed with, or
none when it unexpectedly opened (the handle is then
destroyed at once). -/
private def secondOpenError (tx : Tx) (kind : Nat) :
    IO (Option Error) := do
  match kind with
  | 0 =>
    match ← tx.streamPut (bytesOf "pk") with
    | .ok parts =>
      (PutStream.ofParts tx parts).destroy
      return none
    | .error es => return some es.error
  | 1 =>
    match ← tx.streamGet (bytesOf "seed") with
    | .ok parts =>
      (GetStream.ofParts tx parts).destroy
      return none
    | .error es => return some es.error
  | _ =>
    match ← tx.streamScanRange ByteArray.empty ByteArray.empty with
    | .ok parts =>
      (ScanStream.ofParts tx parts).destroy
      return none
    | .error es => return some es.error

/-- One one-stream pairing: the second open fails with
InvalidArgument, the first completes. -/
private def pairing (h : Harness) (db : Db) (first second : Nat) :
    IO Unit := do
  let some bp ← beginParts h db | return
  let tx := Tx.ofParts db.txDb bp
  match first with
  | 0 =>
    match ← tx.streamPut (bytesOf "pk") with
    | .error es => check h false s!"one_stream: first open {es.error}"
    | .ok parts =>
      let ps := PutStream.ofParts tx parts
      let e2 ← secondOpenError tx second
      check h (e2 == some .invalidArgument)
        "one_stream: second refused"
      check h (← ps.write (bytesOf "v")).isOk "one_stream: put write"
      check h (← ps.finish).isOk "one_stream: put finish"
      ps.destroy
      if let some gp ← openGet h tx (bytesOf "seed") then
        let gs := GetStream.ofParts tx gp
        gs.close
        gs.destroy
  | 1 =>
    match ← tx.streamGet (bytesOf "seed") with
    | .error es => check h false s!"one_stream: first open {es.error}"
    | .ok parts =>
      let gs := GetStream.ofParts tx parts
      let e2 ← secondOpenError tx second
      check h (e2 == some .invalidArgument)
        "one_stream: second refused"
      match ← gs.read 1 with
      | .error es => check h false s!"one_stream: get read {es.error}"
      | .ok _ => pure ()
      gs.close
      gs.destroy
      if let some gp ← openGet h tx (bytesOf "seed") then
        let gs2 := GetStream.ofParts tx gp
        gs2.close
        gs2.destroy
  | _ =>
    match ← tx.streamScanRange ByteArray.empty ByteArray.empty with
    | .error es => check h false s!"one_stream: first open {es.error}"
    | .ok parts =>
      let ss := ScanStream.ofParts tx parts
      let e2 ← secondOpenError tx second
      check h (e2 == some .invalidArgument)
        "one_stream: second refused"
      check h (← ss.next).isOk "one_stream: scan next"
      ss.close
      ss.destroy
      if let some gp ← openGet h tx (bytesOf "seed") then
        let gs := GetStream.ofParts tx gp
        gs.close
        gs.destroy
  check h (← tx.rollback).isOk "one_stream: rollback"
  tx.destroy

/-- Item 7: the one-stream rule, all 3x3 pairings, plus the
open put stream's own-key refusal. -/
private def oneStreamRule (h : Harness) : IO Unit := do
  let base ← scratch "oneslot"
  cleanup base
  let some db ← openDb h base | return
  commitPut h db (bytesOf "seed") (bytesOf "s")
  for first in [0:3] do
    for second in [0:3] do
      pairing h db first second
  if let some bp ← beginParts h db then
    let tx := Tx.ofParts db.txDb bp
    if let some pp ← openPut h tx (bytesOf "mine") then
      let ps := PutStream.ofParts tx pp
      let put ← tx.put (bytesOf "mine") (bytesOf "x")
      expectErr h put .invalidArgument "one_stream: own put refused"
      let del ← tx.delete_ (bytesOf "mine")
      expectErr h del .invalidArgument "one_stream: own delete refused"
      check h (← tx.put (bytesOf "other") (bytesOf "x")).isOk
        "one_stream: other key proceeds"
      check h (← ps.write (bytesOf "v")).isOk "one_stream: write"
      check h (← ps.finish).isOk "one_stream: finish"
      ps.destroy
      check h (← tx.put (bytesOf "mine") (bytesOf "w")).isOk
        "one_stream: put after finish"
      check h (← tx.commit).isOk "one_stream: commit"
    tx.destroy
  let got ← committedGet h db (bytesOf "mine")
  check h got.isSome "one_stream: mine get"
  if let some v := got then
    checkBytes h v (bytesOf "w") "one_stream: mine value"
  check h (← db.shutdown).isOk "one_stream: shutdown"
  cleanup base

/-- Rewrites `path` to its first `newSize` bytes (the C++
`std::filesystem::resize_file`, shrinking only). -/
private def resizeFile (h : Harness) (path : String)
    (newSize : Nat) : IO Unit := do
  match ← File.open path oRdOnly with
  | .error _ => check h false "resize: open"
  | .ok f =>
    let data ← f.readAt 0 newSize
    f.close
    match data with
    | .error _ => check h false "resize: read"
    | .ok bytes =>
      match ← File.open path (oRdWr ||| oCreat ||| oTrunc) with
      | .error _ => check h false "resize: create"
      | .ok out =>
        check h (← out.writeAt 0 bytes).isOk "resize: write"
        out.close

private def writeTextFile (path text : String) : IO Unit := do
  match ← File.open path (oRdWr ||| oCreat ||| oTrunc) with
  | .error _ => pure ()
  | .ok f =>
    let _ ← f.writeAt 0 text.toUTF8
    f.close

private def readTextFile (path : String) : IO String := do
  match ← File.open path oRdOnly with
  | .error _ => return ""
  | .ok f =>
    let size ← match ← f.size with
      | .ok n => pure n
      | .error _ => pure 0
    let data ← f.readAt 0 size.toNat
    f.close
    match data with
    | .ok bytes => return String.fromUTF8! bytes
    | .error _ => return ""

/-- Vacuum rounds that reclaimed at least one version,
counted from the text log's done lines. -/
private def productiveVacuumLines (logPath : String) :
    IO Nat := do
  let text ← readTextFile logPath
  let parts := text.splitOn "versions_reclaimed="
  let mut count := 0
  for part in parts.drop 1 do
    let s := part.dropWhile (fun c => c == ' ')
    let (neg, digits) :=
      if s.startsWith "-" then (true, (s.drop 1).takeWhile Char.isDigit)
      else (false, s.takeWhile Char.isDigit)
    if !digits.isEmpty then
      let n := digits.toNat!
      if !neg && n > 0 then count := count + 1
  return count

private def waitUntil (pred : IO Bool) (timeoutMs : Nat) :
    IO Bool := do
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

/-- Item 8: mid-stream errors abort — I/O failure during
write() and during finish() (file-size cap), and a value
crossing the configured max_value_bytes. -/
private def midStreamErrors (h : Harness) : IO Unit := do
  let base ← scratch "errors"
  cleanup base
  if let some db ← openDb h base then
    commitPut h db (bytesOf "stable") (bytesOf "keep")
    check h (← db.shutdown).isOk "errors: shutdown 1"
  let verifyAfterReopen : String → IO Unit := fun victim => do
    if let some db ← openDb h base then
      check h (← committedNotFound h db (bytesOf victim))
        "errors: victim absent"
      let stable ← committedGet h db (bytesOf "stable")
      check h stable.isSome "errors: stable get"
      if let some v := stable then
        checkBytes h v (bytesOf "keep") "errors: stable value"
      check h (← db.shutdown).isOk "errors: verify shutdown"
  if let some db ← openDb h base then
    if let some bp ← beginParts h db then
      let tx := Tx.ofParts db.txDb bp
      if let some pp ← openPut h tx (bytesOf "victim") then
        let ps := PutStream.ofParts tx pp
        check h (← capFileSize 4096).isOk "errors: cap"
        let written ← ps.write (pattern 100000 31)
        check h (← restoreFileSize).isOk "errors: uncap"
        check h (!written.isOk) "errors: write failed"
        ps.destroy
      let after ← tx.get (bytesOf "stable")
      expectErr h after .txNotActive "errors: get after failure"
      tx.destroy
    db.destroy  -- the poisoned Db destructs here
  verifyAfterReopen "victim"
  if let some db ← openDb h base then
    if let some bp ← beginParts h db then
      let tx := Tx.ofParts db.txDb bp
      if let some pp ← openPut h tx (bytesOf "victim2") then
        let ps := PutStream.ofParts tx pp
        check h (← ps.write (pattern 2000 32)).isOk
          "errors: small write"
        check h (← capFileSize 4096).isOk "errors: cap 2"
        let finished ← ps.finish
        check h (← restoreFileSize).isOk "errors: uncap 2"
        check h (!finished.isOk) "errors: finish failed"
        ps.destroy
      let after ← tx.put (bytesOf "x") (bytesOf "y")
      expectErr h after .txNotActive "errors: put after failure"
      tx.destroy
    db.destroy
  verifyAfterReopen "victim2"
  cleanup base
  -- ValueTooLarge under a small configured limit.
  let base2 ← scratch "toolarge"
  cleanup base2
  let conf := base2 ++ ".test.conf"
  writeTextFile conf "storage.max_value_bytes = 5000\n"
  match ← Db.openWithOptions base2
      { Options.defaults with config_path := conf } with
  | .error es => check h false s!"errors: toolarge open {es.error}"
  | .ok db =>
    if let some bp ← beginParts h db then
      let tx := Tx.ofParts db.txDb bp
      if let some pp ← openPut h tx (bytesOf "big") then
        let ps := PutStream.ofParts tx pp
        check h (← ps.write (pattern 4000 33)).isOk
          "errors: under-limit write"
        let crossing ← ps.write (pattern 2000 34)
        expectErr h crossing .valueTooLarge "errors: crossing write"
        checkEq h (← ps.bytesWritten) 4000 "errors: bytes kept"
        ps.destroy
      let after ← tx.get (bytesOf "big")
      expectErr h after .txNotActive "errors: get after toolarge"
      tx.destroy
    check h (← committedNotFound h db (bytesOf "big"))
      "errors: big absent"
    check h (← db.shutdown).isOk "errors: toolarge shutdown"
  cleanup base2

/-- Regression: chain pages must not leak on stream failure
paths — after a mid-write and a mid-finish failure, the
used-page count is exactly the pre-stream baseline. -/
private def failedStreamChainReclaimed (h : Harness) :
    IO Unit := do
  let base ← scratch "failreclaim"
  cleanup base
  if let some db ← openDb h base then
    commitPut h db (bytesOf "stable") (bytesOf "keep")
    check h (← db.shutdown).isOk "failreclaim: shutdown 1"
  let baseline ← usedPages h base 64 1000
  if let some db ← openDb h base then
    if let some bp ← beginParts h db then
      let tx := Tx.ofParts db.txDb bp
      if let some pp ← openPut h tx (bytesOf "victim") then
        let ps := PutStream.ofParts tx pp
        check h (← capFileSize 4096).isOk "failreclaim: cap"
        let written ← ps.write (pattern 100000 35)
        check h (← restoreFileSize).isOk "failreclaim: uncap"
        check h (!written.isOk) "failreclaim: write failed"
        ps.destroy
      let after ← tx.get (bytesOf "stable")
      expectErr h after .txNotActive "failreclaim: get after"
      tx.destroy
    db.destroy
  checkEq h (← usedPages h base 64 1000) baseline
    "failreclaim: mid-write pages reclaimed"
  if let some db ← openDb h base then
    if let some bp ← beginParts h db then
      let tx := Tx.ofParts db.txDb bp
      if let some pp ← openPut h tx (bytesOf "victim2") then
        let ps := PutStream.ofParts tx pp
        check h (← ps.write (pattern 2000 36)).isOk
          "failreclaim: small write"
        check h (← capFileSize 4096).isOk "failreclaim: cap 2"
        let finished ← ps.finish
        check h (← restoreFileSize).isOk
          "failreclaim: uncap 2"
        check h (!finished.isOk) "failreclaim: finish failed"
        ps.destroy
      let after ← tx.get (bytesOf "stable")
      expectErr h after .txNotActive "failreclaim: get after 2"
      tx.destroy
    db.destroy
  checkEq h (← usedPages h base 64 1000) baseline
    "failreclaim: mid-finish pages reclaimed"
  if let some db ← openDb h base then
    check h (← committedNotFound h db (bytesOf "victim"))
      "failreclaim: victim absent"
    check h (← committedNotFound h db (bytesOf "victim2"))
      "failreclaim: victim2 absent"
    let stable ← committedGet h db (bytesOf "stable")
    check h stable.isSome "failreclaim: stable get"
    if let some v := stable then
      checkBytes h v (bytesOf "keep") "failreclaim: stable value"
    check h (← db.shutdown).isOk "failreclaim: shutdown"
  cleanup base

/-- Item 8, read leg: an I/O failure in the middle of a
chained stream_get read aborts the transaction. The failure
is injected by truncating the database file past the
chain's third page after the stream served the first two. -/
private def readIoErrorAborts (h : Harness) : IO Unit := do
  let base ← scratch "readio"
  cleanup base
  if let some db ← openDb h base then
    commitStreamPut h db (bytesOf "k") (pattern 100000 91) 4096
    check h (← db.shutdown).isOk "readio: shutdown 1"
  let mut chainPages : Array PageId := #[]
  match ← DbInner.openExistingWithOptions base Options.defaults with
  | .error es => check h false s!"readio: inner open {es.error}"
  | .ok inner =>
    let tree := Tree.new inner.treeDb
    match ← tree.headState (bytesOf "k") with
    | .error es => check h false s!"readio: head {es.error}"
    | .ok hs =>
      check h hs.value.isSome "readio: head has value"
      if let some hv := hs.value then
        check h (hv.chainHead != 0) "readio: chain head"
        match ← File.open base oRdOnly with
        | .error _ => check h false "readio: file open"
        | .ok f =>
          let mut current := hv.chainHead
          while current != 0 do
            chainPages := chainPages.push current
            match ← f.readAt (current * 4096) kPageSize with
            | .ok img => current := OverflowPage.nextPage img
            | .error _ => current := 0
          f.close
    check h (← inner.shutdown).isOk "readio: inner shutdown"
  check h (chainPages.size >= 4) "readio: chain length"
  if chainPages.size >= 4 then
    match ← Db.openWithOptions base
        { Options.defaults with frame_count := 16 } with
    | .error es => check h false s!"readio: open {es.error}"
    | .ok db =>
      if let some bp ← beginParts h db then
        let tx := Tx.ofParts db.txDb bp
        if let some gp ← openGet h tx (bytesOf "k") then
          let gs := GetStream.ofParts tx gp
          match ← gs.read 4032 with
          | .error es => check h false s!"readio: read 1 {es.error}"
          | .ok bytes => checkEq h bytes.size 4032 "readio: read 1"
          match ← gs.read 4032 with
          | .error es => check h false s!"readio: read 2 {es.error}"
          | .ok bytes => checkEq h bytes.size 4032 "readio: read 2"
          resizeFile h base (chainPages[2]!.toNat * kPageSize)
          let third ← gs.read 4032
          expectErr h third .io "readio: read 3 is Io"
          gs.destroy
        let after ← tx.get (bytesOf "k")
        expectErr h after .txNotActive "readio: get after"
        tx.destroy
      db.destroy  -- no shutdown: the file is truncated
  cleanup base

/-- Item 9: locking — a stream_put waits on the holder's
lock; the holder's commit aborts the waiter's open under
FCW and the retry succeeds; a deadlock cycle through
stream_put opens has exactly one survivor. -/
private def streamLocking (h : Harness) : IO Unit := do
  let base ← scratch "locking"
  cleanup base
  let some db ← openDb h base | return
  commitPut h db (bytesOf "hot") (bytesOf "v0")
  if let some bp ← beginParts h db then
    let holder := Tx.ofParts db.txDb bp
    check h (← holder.put (bytesOf "hot") (bytesOf "held")).isOk
      "locking: holder put"
    let opened ← IO.mkRef false
    let openOk ← IO.mkRef false
    let firstAborted ← IO.mkRef false
    let waiter ← IO.asTask (prio := .dedicated) do
      for attempt in [0:2] do
        match ← db.begin with
        | .error _ => return
        | .ok parts =>
          let tx := Tx.ofParts db.txDb parts
          match ← tx.streamPut (bytesOf "hot") with
          | .error es =>
            if attempt == 0 then
              opened.set true
              if es.error == .txAborted then
                firstAborted.set true
                tx.destroy
                continue
            tx.destroy
            return
          | .ok sparts =>
            if attempt == 0 then opened.set true
            openOk.set true
            let ps := PutStream.ofParts tx sparts
            if (← ps.write (bytesOf "waited")).isOk then
              if (← ps.finish).isOk then
                let _ ← tx.commit
            ps.destroy
            tx.destroy
            return
    IO.sleep 300
    check h (!(← opened.get)) "locking: waiter still blocked"
    check h (← holder.commit).isOk "locking: holder commit"
    holder.destroy
    let _ ← IO.wait waiter
    check h (← opened.get) "locking: waiter opened"
    check h (← firstAborted.get) "locking: first open FCW-aborted"
    check h (← openOk.get) "locking: retry opened"
    let got ← committedGet h db (bytesOf "hot")
    check h got.isSome "locking: hot get"
    if let some v := got then
      checkBytes h v (bytesOf "waited") "locking: waited value"
  if let some bpA ← beginParts h db then
    let txA := Tx.ofParts db.txDb bpA
    if let some bpB ← beginParts h db then
      let txB := Tx.ofParts db.txDb bpB
      check h (← txA.put (bytesOf "k1") (bytesOf "a")).isOk
        "locking: A put k1"
      check h (← txB.put (bytesOf "k2") (bytesOf "b")).isOk
        "locking: B put k2"
      let aOpened ← IO.mkRef false
      let aOk ← IO.mkRef false
      let threadA ← IO.asTask (prio := .dedicated) do
        match ← txA.streamPut (bytesOf "k2") with
        | .error _ => aOpened.set true
        | .ok sparts =>
          aOpened.set true
          aOk.set true
          let ps := PutStream.ofParts txA sparts
          if (← ps.write (bytesOf "A")).isOk then
            if (← ps.finish).isOk then
              let _ ← txA.commit
          ps.destroy
      IO.sleep 300
      let streamB ← txB.streamPut (bytesOf "k1")
      let _ ← IO.wait threadA
      check h (← aOpened.get) "locking: A opened"
      let bOk := streamB.isOk
      check h ((← aOk.get) != bOk) "locking: exactly one survivor"
      if !bOk then
        match streamB with
        | .ok _ => check h false "locking: B victim"
        | .error es =>
          check h (es.error == .txAborted) "locking: B victim aborted"
        let after ← txB.get (bytesOf "k2")
        expectErr h after .txNotActive "locking: B ended"
      else if let .ok sparts := streamB then
        let ps := PutStream.ofParts txB sparts
        check h (← ps.write (bytesOf "B")).isOk "locking: B write"
        check h (← ps.finish).isOk "locking: B finish"
        ps.destroy
        check h (← txB.commit).isOk "locking: B commit"
      let k1 ← committedGet h db (bytesOf "k1")
      let k2 ← committedGet h db (bytesOf "k2")
      if ← aOk.get then
        check h k2.isSome "locking: k2 get"
        if let some v := k2 then
          checkBytes h v (bytesOf "A") "locking: k2 is A"
      else
        check h k1.isSome "locking: k1 get"
        if let some v := k1 then
          checkBytes h v (bytesOf "B") "locking: k1 is B"
      txB.destroy
    txA.destroy
  check h (← db.shutdown).isOk "locking: shutdown"
  cleanup base

/-- Item 10: interop between the streaming and one-shot
APIs, in both representations; a batch-spilled version
served by stream_get. -/
private def interop (h : Harness) : IO Unit := do
  let base ← scratch "interop"
  cleanup base
  let some db ← openDb h base | return
  let big := pattern 20000 41
  commitPut h db (bytesOf "k") big
  if let some bp ← beginParts h db then
    let tx := Tx.ofParts db.txDb bp
    if let some gp ← openGet h tx (bytesOf "k") then
      let gs := GetStream.ofParts tx gp
      let read ← readAllGet h gs 3000
      checkBytes h read big "interop: chained via stream_get"
      gs.close
      gs.destroy
    check h (← tx.commit).isOk "interop: commit"
    tx.destroy
  let big2 := pattern 15000 42
  commitStreamPut h db (bytesOf "k") big2 7000
  let got ← committedGet h db (bytesOf "k")
  check h got.isSome "interop: get"
  if let some v := got then
    checkBytes h v big2 "interop: streamed via get"
  commitStreamPut h db (bytesOf "k") (bytesOf "tiny") 1
  let tiny ← committedGet h db (bytesOf "k")
  check h tiny.isSome "interop: tiny get"
  if let some v := tiny then
    checkBytes h v (bytesOf "tiny") "interop: tiny value"
  commitPut h db (bytesOf "k") (bytesOf "also-tiny")
  commitStreamPut h db (bytesOf "k") big 8192
  let got2 ← committedGet h db (bytesOf "k")
  check h got2.isSome "interop: get 2"
  if let some v := got2 then
    checkBytes h v big "interop: rechained value"
  commitPut h db (bytesOf "bat") (pattern 200 50)
  if let some bp ← beginParts h db then
    let old := Tx.ofParts db.txDb bp
    for i in [0:16] do
      commitPut h db (bytesOf "bat") (pattern 200 (51 + i))
    if let some gp ← openGet h old (bytesOf "bat") then
      let gs := GetStream.ofParts old gp
      let read ← readAllGet h gs 50
      checkBytes h read (pattern 200 50) "interop: batch value"
      gs.close
      gs.destroy
    check h (← old.rollback).isOk "interop: rollback"
    old.destroy
  check h (← db.shutdown).isOk "interop: shutdown"
  cleanup base

/-- Item 11: reclamation — aborted streamed chains return
their pages; a committed chain is reclaimed by vacuum once
its key is deleted and the horizon passes. -/
private def chainReclamation (h : Harness) : IO Unit := do
  let base ← scratch "reclaim"
  cleanup base
  if let some db ← openDb h base then
    commitPut h db (bytesOf "anchor") (bytesOf "x")
    check h (← db.shutdown).isOk "reclaim: shutdown 1"
  let baseline ← usedPages h base 100000 100000
  if let some db ← openDb h base then
    if let some bp ← beginParts h db then
      let tx := Tx.ofParts db.txDb bp
      if let some pp ← openPut h tx (bytesOf "temp") then
        let ps := PutStream.ofParts tx pp
        check h (← writeInChunks ps (pattern 50000 61) 8192)
          "reclaim: writes"
        check h (← ps.finish).isOk "reclaim: finish"
        ps.destroy
      check h (← tx.rollback).isOk "reclaim: rollback"
      tx.destroy
    if let some bp ← beginParts h db then
      let tx := Tx.ofParts db.txDb bp
      if let some pp ← openPut h tx (bytesOf "temp2") then
        let ps := PutStream.ofParts tx pp
        check h (← writeInChunks ps (pattern 50000 62) 8192)
          "reclaim: writes 2"
        ps.destroy  -- destroyed unfinished: aborts the tx
      tx.destroy
    check h (← db.shutdown).isOk "reclaim: shutdown 2"
  checkEq h (← usedPages h base 100000 100000) baseline
    "reclaim: aborted chains reclaimed"
  if let some db ← openDb h base then
    commitStreamPut h db (bytesOf "victim") (pattern 50000 63) 8192
    if let some bp ← beginParts h db then
      let tx := Tx.ofParts db.txDb bp
      check h (← tx.delete_ (bytesOf "victim")).isOk
        "reclaim: delete"
      check h (← tx.commit).isOk "reclaim: delete commit"
      tx.destroy
    check h (← db.shutdown).isOk "reclaim: shutdown 3"
  check h ((← usedPages h base 100000 100000) > baseline)
    "reclaim: chain pages in use"
  match ← DbInner.openExisting base
      (quietConfig 64 100000 100000) with
  | .error es => check h false s!"reclaim: inner open {es.error}"
  | .ok inner =>
    check h (← runVacuumRound inner.vacuumDb).isOk
      "reclaim: vacuum round"
    checkEq h ((← inner.pageCount).toNat - (← inner.fsm.freePageCount))
      baseline "reclaim: vacuumed back to baseline"
    check h (← inner.shutdown).isOk "reclaim: inner shutdown"
  cleanup base

/-- Item 13: a corrupted cumulative-length field is
reported, not served — the second chain page's total-length
field is rewritten and the page resealed; both stream_get
and plain get reject it with Corrupt. -/
private def corruptedCumulativeLength (h : Harness) :
    IO Unit := do
  let base ← scratch "corrupt"
  cleanup base
  if let some db ← openDb h base then
    commitStreamPut h db (bytesOf "k") (pattern 9000 71) 4096
    check h (← db.shutdown).isOk "corrupt: shutdown 1"
  let mut secondPage : PageId := 0
  match ← DbInner.openExistingWithOptions base Options.defaults with
  | .error es => check h false s!"corrupt: inner open {es.error}"
  | .ok inner =>
    let tree := Tree.new inner.treeDb
    match ← tree.headState (bytesOf "k") with
    | .error es => check h false s!"corrupt: head {es.error}"
    | .ok hs =>
      check h hs.value.isSome "corrupt: head has value"
      if let some hv := hs.value then
        check h (hv.chainHead != 0) "corrupt: chain head"
        match ← File.open base oRdOnly with
        | .error _ => check h false "corrupt: file open"
        | .ok f =>
          match ← f.readAt (hv.chainHead * 4096)
              kPageSize with
          | .error _ => check h false "corrupt: page read"
          | .ok img =>
            check h (OverflowPage.streamed img)
              "corrupt: streamed flag"
            secondPage := OverflowPage.nextPage img
            check h (secondPage != 0) "corrupt: second page"
          f.close
    check h (← inner.shutdown).isOk "corrupt: inner shutdown"
  check h (secondPage != 0) "corrupt: have second page"
  if secondPage != 0 then
    match ← File.open base oRdWr with
    | .error _ => check h false "corrupt: rewrite open"
    | .ok f =>
      let off := secondPage * 4096
      match ← f.readAt off kPageSize with
      | .error _ => check h false "corrupt: rewrite read"
      | .ok img =>
        let mut img := img
        for i in [0:8] do
          img := img.set! (24 + i)
            ((999999 : UInt64) >>> (8 * i.toUInt64)).toUInt8
        let sealedImg := OverflowPage.sealChecksum img
        check h (← f.writeAt off sealedImg).isOk
          "corrupt: rewrite write"
      f.close
    if let some db ← openDb h base then
      if let some bp ← beginParts h db then
        let tx := Tx.ofParts db.txDb bp
        match ← tx.streamGet (bytesOf "k") with
        | .error es =>
          check h false s!"corrupt: stream open {es.error}"
          check h (← tx.rollback).isOk "corrupt: rollback"
        | .ok parts =>
          let gs := GetStream.ofParts tx parts
          match ← gs.read 4032 with
          | .error es =>
            check h false s!"corrupt: first read {es.error}"
          | .ok bytes =>
            checkEq h bytes.size 4032 "corrupt: first read size"
          let second ← gs.read 4032
          expectErr h second .corrupt "corrupt: second read"
          gs.destroy
          let after ← tx.get (bytesOf "k")
          expectErr h after .txNotActive "corrupt: get after"
        tx.destroy
      if let some bp ← beginParts h db then
        let tx := Tx.ofParts db.txDb bp
        let got ← tx.get (bytesOf "k")
        expectErr h got .corrupt "corrupt: plain get"
        let _ ← tx.rollback
        tx.destroy
      check h (← db.shutdown).isOk "corrupt: shutdown"
  cleanup base

/-- Item 14: stream_get over staged sources — spill-resident,
memory-resident (contagion-deferred), and a staged delete
(NotFound at open, no slot claimed). -/
private def streamGetStagedSources (h : Harness) : IO Unit := do
  let base ← scratch "staged"
  cleanup base
  let some db ← openDb h base | return
  let spillValue := pattern (2 * 1024 * 1024) 81
  let smallValue := pattern 300 82
  if let some bp ← beginParts h db then
    let tx := Tx.ofParts db.txDb bp
    check h (← tx.put (bytesOf "k") spillValue).isOk
      "staged: spill put"
    if let some gp ← openGet h tx (bytesOf "k") then
      let gs := GetStream.ofParts tx gp
      checkEq h (← gs.size) spillValue.size.toUInt64
        "staged: spill size"
      let read ← readAllGet h gs 65536
      checkBytes h read spillValue "staged: spill value"
      gs.close
      gs.destroy
    check h (← tx.put (bytesOf "k") smallValue).isOk
      "staged: memory put"
    if let some gp ← openGet h tx (bytesOf "k") then
      let gs := GetStream.ofParts tx gp
      checkEq h (← gs.size) smallValue.size.toUInt64
        "staged: memory size"
      let read ← readAllGet h gs 100
      checkBytes h read smallValue "staged: memory value"
      gs.close
      gs.destroy
    check h (← tx.delete_ (bytesOf "k")).isOk "staged: delete"
    match ← tx.streamGet (bytesOf "k") with
    | .ok parts =>
      check h false "staged: get of staged delete"
      (GetStream.ofParts tx parts).destroy
    | .error es =>
      check h (es.error == .notFound) "staged: delete is NotFound"
    if let some sp ← openScan h tx ByteArray.empty ByteArray.empty then
      let ss := ScanStream.ofParts tx sp
      ss.close
      ss.destroy
    check h (← tx.rollback).isOk "staged: rollback"
    tx.destroy
  check h (← db.shutdown).isOk "staged: shutdown"
  cleanup base

/-- Item 15: finish() behind a deferred entry — the
streamed value is staged chain-resident and wins at
commit. -/
private def finishBehindDeferred (h : Harness) : IO Unit := do
  let base ← scratch "deferred"
  cleanup base
  let some db ← openDb h base | return
  let stagedValue := pattern (2 * 1024 * 1024) 91
  let streamedValue := pattern 9000 92
  if let some bp ← beginParts h db then
    let tx := Tx.ofParts db.txDb bp
    check h (← tx.put (bytesOf "k") stagedValue).isOk
      "deferred: staged put"
    if let some pp ← openPut h tx (bytesOf "k") then
      let ps := PutStream.ofParts tx pp
      check h (← writeInChunks ps streamedValue 4096)
        "deferred: writes"
      check h (← ps.finish).isOk "deferred: finish"
      ps.destroy
    let got ← tx.get (bytesOf "k")
    check h got.isOk "deferred: get"
    if let .ok v := got then
      checkBytes h v streamedValue "deferred: get value"
    if let some gp ← openGet h tx (bytesOf "k") then
      let gs := GetStream.ofParts tx gp
      let read ← readAllGet h gs 2048
      checkBytes h read streamedValue "deferred: stream value"
      gs.close
      gs.destroy
    match ← tx.scanRange (bytesOf "k") (keyFF "k") with
    | .error es => check h false s!"deferred: scan {es.error}"
    | .ok entries =>
      checkEq h entries.size 1 "deferred: scan count"
      if entries.size == 1 then
        checkBytes h entries[0]!.value streamedValue
          "deferred: scan value"
    check h (← tx.commit).isOk "deferred: commit"
    tx.destroy
  let after ← committedGet h db (bytesOf "k")
  check h after.isSome "deferred: after get"
  if let some v := after then
    checkBytes h v streamedValue "deferred: after value"
  check h (← db.shutdown).isOk "deferred: shutdown"
  cleanup base

/-- Item 16: an idle scan stream across vacuum — the scan
completes with exactly its at-open result while a productive
round runs; a later round reclaims the dead versions once
the stream is closed. -/
private def scanAcrossVacuum (h : Harness) : IO Unit := do
  let base ← scratch "scanvacuum"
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
  match ← Db.openWithOptions base
      { Options.defaults with config_path := conf } with
  | .error es => check h false s!"scanvacuum: open {es.error}"
  | .ok db =>
    for i in [0:30] do
      commitPut h db (bytesOf "J") (bytesOf s!"j{i}")
    commitPut h db (bytesOf "k") (pattern 200 101)
    if let some bp ← beginParts h db then
      let old := Tx.ofParts db.txDb bp
      for i in [0:16] do
        commitPut h db (bytesOf "k") (pattern 200 (102 + i))
      if let some sp ← openScan h old (bytesOf "k") (keyFF "k") then
        let ss := ScanStream.ofParts old sp
        let linesBefore ← productiveVacuumLines logPath
        for i in [30:40] do
          commitPut h db (bytesOf "J") (bytesOf s!"j{i}")
        check h (← waitUntil
          (do return (← productiveVacuumLines logPath) > linesBefore)
          90000) "scanvacuum: productive round under open scan"
        match ← ss.next with
        | .error es =>
          check h false s!"scanvacuum: next {es.error}"
        | .ok has => check h has "scanvacuum: has entry"
        let value ← readScanValue h ss 64
        checkBytes h value (pattern 200 101)
          "scanvacuum: pinned value"
        match ← ss.next with
        | .error es =>
          check h false s!"scanvacuum: end next {es.error}"
        | .ok has => check h (!has) "scanvacuum: end"
        ss.close
        ss.destroy
      check h (← old.rollback).isOk "scanvacuum: rollback"
      old.destroy
      let linesMid ← productiveVacuumLines logPath
      for i in [40:50] do
        commitPut h db (bytesOf "J") (bytesOf s!"j{i}")
      check h (← waitUntil
        (do return (← productiveVacuumLines logPath) > linesMid)
        90000) "scanvacuum: later round reclaims"
    check h (← db.shutdown).isOk "scanvacuum: shutdown"
  match ← DbInner.openExisting base (quietConfig 64 100000 100000) with
  | .error es => check h false s!"scanvacuum: inner open {es.error}"
  | .ok inner =>
    let tree := Tree.new inner.treeDb
    let chainRef ← IO.mkRef (#[] : Array Tree.VersionInfo)
    match ← tree.visitChain (bytesOf "k")
        (fun c => chainRef.set c) with
    | .error es => check h false s!"scanvacuum: visit {es.error}"
    | .ok _ => pure ()
    checkEq h (← chainRef.get).size 1 "scanvacuum: one version left"
    check h (← inner.shutdown).isOk "scanvacuum: inner shutdown"
  removeQuiet logPath
  cleanup base

/-- Item 17: the scan cursor across structural change, and
the in-range write refusal. -/
private def scanAcrossSplits (h : Harness) : IO Unit := do
  let base ← scratch "scansplit"
  cleanup base
  let some db ← openDb h base | return
  for i in [0:200] do
    if i % 10 == 0 then
      commitPut h db (bytesOf s!"key{1000 + i}") (pattern 100 i)
  if let some bp ← beginParts h db then
    let tx := Tx.ofParts db.txDb bp
    if let some sp ← openScan h tx (bytesOf "key1000")
        (bytesOf "key2000") then
      let ss := ScanStream.ofParts tx sp
      match ← ss.next with
      | .error es => check h false s!"splits: first {es.error}"
      | .ok has => check h has "splits: first entry"
      let firstKey ← readScanKey h ss 64
      checkBytes h firstKey (bytesOf "key1000") "splits: first key"
      for i in [1:200] do
        if i % 10 != 0 then
          commitPut h db (bytesOf s!"key{1000 + i}")
            (bytesOf "intruder")
      let refused ← tx.put (bytesOf "key1500") (bytesOf "nope")
      expectErr h refused .invalidArgument "splits: put refused"
      let refusedDel ← tx.delete_ (bytesOf "key1500")
      expectErr h refusedDel .invalidArgument
        "splits: delete refused"
      check h (← tx.put (bytesOf "zzz-out") (bytesOf "ok")).isOk
        "splits: out-of-range proceeds"
      let mut rest : Array ByteArray := #[]
      let mut loopDone := false
      while !loopDone do
        match ← ss.next with
        | .error es =>
          check h false s!"splits: next failed: {es.error}"
          loopDone := true
        | .ok false => loopDone := true
        | .ok true =>
          rest := rest.push (← readScanKey h ss 64)
      ss.close
      ss.destroy
      checkEq h rest.size 19 "splits: rest count"
      for i in [0:rest.size] do
        checkBytes h rest[i]! (bytesOf s!"key{1010 + i * 10}")
          "splits: rest key"
    check h (← tx.rollback).isOk "splits: rollback"
    tx.destroy
  check h (← db.shutdown).isOk "splits: shutdown"
  cleanup base

/-- Handle semantics (08 section 1.2): a moved-from stream
is inert; a stream used after its transaction ended reports
TxNotActive; close() is idempotent. The moved-from husk is
constructed directly (see the header's adaptation note). -/
private def handleSemantics (h : Harness) : IO Unit := do
  let base ← scratch "handles"
  cleanup base
  let some db ← openDb h base | return
  commitPut h db (bytesOf "k") (bytesOf "value")
  if let some bp ← beginParts h db then
    let tx := Tx.ofParts db.txDb bp
    if let some gp ← openGet h tx (bytesOf "k") then
      let gs := GetStream.ofParts tx gp
      -- The moved-from husk: an inert state with owner 0.
      let huskState : GetStreamState :=
        { owner := ⟨0⟩, «open» := false }
      let husk : GetStream :=
        { tx := tx, state := ← IO.mkRef huskState }
      let read ← husk.read 4
      expectErr h read .txNotActive "handles: husk read"
      checkEq h (← husk.size) 0 "handles: husk size"
      husk.close  -- no-op; must not free the real slot
      match ← gs.read 4 with
      | .error es => check h false s!"handles: read {es.error}"
      | .ok bytes => checkEq h bytes.size 4 "handles: read 4"
      gs.close
      gs.close  -- idempotent
      gs.destroy
    check h (← tx.commit).isOk "handles: commit"
    tx.destroy
  if let some bp ← beginParts h db then
    let tx := Tx.ofParts db.txDb bp
    if let some gp ← openGet h tx (bytesOf "k") then
      let gs := GetStream.ofParts tx gp
      check h (← tx.commit).isOk "handles: commit 2"
      let late ← gs.read 4
      expectErr h late .txNotActive "handles: late read"
      gs.destroy
    tx.destroy
  check h (← db.shutdown).isOk "handles: shutdown"
  cleanup base

def runStreamTest (h : Harness) : IO Unit := do
  roundTrips h
  readYourWritesAfterFinish h
  snapshotIsolation h
  fcwStreamPut h
  abortDiscards h
  crashMidStream h
  scanStreaming h
  oneStreamRule h
  midStreamErrors h
  failedStreamChainReclaimed h
  readIoErrorAborts h
  streamLocking h
  interop h
  chainReclamation h
  corruptedCumulativeLength h
  streamGetStagedSources h
  finishBehindDeferred h
  scanAcrossVacuum h
  scanAcrossSplits h
  handleSemantics h

end Test.StreamTest
