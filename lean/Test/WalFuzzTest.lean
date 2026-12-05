/-
Port of `tests/wal_fuzz_test.cpp` (design-mvcc/04): WAL
fuzzing in three parts. Part A fuzzes analyze_log over
synthetic physiological streams damaged by truncation,
byte flips, zeroed spans and garbage tails, checked
against an independent oracle re-implementation of the
analysis rules. Part C fuzzes decode_log_record over
mutated records (accepted records must re-encode to
exactly the consumed bytes). Part B fuzzes recovery end
to end through Db.open over a frozen, tail-damaged log.
Check-for-check correspondence with the C++ file.

Adaptations:
- std::mt19937_64 is the harness's bit-exact MT19937-64
  (Test.Mt19937 / MtRng), so every pinned seed reproduces
  the C++ campaign draw for draw.
- The C++ file helpers' CHECKs (open/read/write) are
  counted the same way here.
- Session-2 loser transactions are kept in a local array
  and destroyed after the freeze copy, where the C++
  destroys them at scope exit; the session Db is destroyed
  without shutdown (the crash), as in the C++.
-/
import JomoDB.Api
import JomoDB.File
import JomoDB.Page
import JomoDB.LogRecord
import JomoDB.LogManager
import JomoDB.Recovery
import JomoDB.MetaPage
import JomoDB.Tx
import JomoDB.Db
import JomoDB.Open
import Test.Harness

namespace Test.WalFuzzTest

open JomoDB

private def scratch (name : String) : IO String :=
  Test.scratchPath "walfuzz" name

private def cleanup (base : String) : IO Unit :=
  removeDbFiles base

private def writeWholeFile (h : Harness) (path : String)
    (bytes : ByteArray) : IO Unit := do
  match ← File.open path (oRdWr ||| oCreat ||| oTrunc) with
  | .error _ => check h false s!"write_whole_file: open {path}"
  | .ok f =>
    if !bytes.isEmpty then
      check h (← f.writeAt 0 bytes).isOk "write_whole_file: write"
    f.close

private def readWholeFile (h : Harness) (path : String) :
    IO ByteArray := do
  match ← File.open path oRdOnly with
  | .error _ =>
    check h false s!"read_whole_file: open {path}"
    return ByteArray.empty
  | .ok f =>
    let size ← match ← f.size with
      | .ok n => pure n
      | .error _ =>
        check h false "read_whole_file: size"
        pure 0
    let mut out := ByteArray.empty
    if size > 0 then
      match ← f.readAt 0 size.toNat with
      | .ok bytes => out := bytes
      | .error _ => check h false "read_whole_file: read"
    f.close
    return out

/-- Flip 1..6 bytes inside the region starting at
`regionLo` (apply_damage mode 1). -/
private def flipBytes (rng : MtRng) (bytes : ByteArray)
    (regionLo : Nat) : IO ByteArray := do
  let size := bytes.size
  let flips := 1 + (← rng.below 6).toNat
  let mut out := bytes
  for _ in [0:flips] do
    if size > regionLo then
      let pos := regionLo +
        (← rng.below (size - regionLo).toUInt64).toNat
      let v := 1 + (← rng.below 255).toNat
      out := out.set! pos (out[pos]! ^^^ v.toUInt8)
  return out

/-- Damage (the C++ `apply_damage`): `regionLo` confines
flips/zeroing to a byte region; truncation and garbage
apply to the whole stream. Draw order matches the C++
exactly. -/
private def applyDamage (rng : MtRng) (bytes : ByteArray)
    (mode : Nat) (regionLo : Nat) : IO ByteArray := do
  let size := bytes.size
  match mode with
  | 0 =>
    if size > regionLo then
      let cut := regionLo +
        (← rng.below (size - regionLo + 1).toUInt64).toNat
      return bytes.extract 0 cut
    return bytes
  | 1 => flipBytes rng bytes regionLo
  | 2 =>
    if size > regionLo then
      let pos := regionLo +
        (← rng.below (size - regionLo).toUInt64).toNat
      let len := min (1 + (← rng.below 32).toNat) (size - pos)
      let mut out := bytes
      for i in [0:len] do
        out := out.set! (pos + i) 0
      return out
    return bytes
  | 3 =>
    let n := 1 + (← rng.below 64).toNat
    let mut out := bytes
    for _ in [0:n] do
      out := out.push (← rng.below 256).toUInt8
    return out
  | 4 =>
    let mut out := bytes
    if size > regionLo then
      let cut := regionLo +
        (← rng.below (size - regionLo + 1).toUInt64).toNat
      out := out.extract 0 cut
    let n := 1 + (← rng.below 32).toNat
    for _ in [0:n] do
      out := out.push (← rng.below 256).toUInt8
    return out
  | _ => flipBytes rng bytes 0

/-- The stepping walk over a byte stream: stop at the
first record that is short, impossibly sized, or fails
to decode. -/
private structure Walk where
  records : Array (Lsn × LogRecord)
  validEnd : UInt64

private def walkStream (bytes : ByteArray) : Walk := Id.run do
  let mut records : Array (Lsn × LogRecord) := #[]
  let mut offset : Nat := 0
  let mut walking := true
  while walking do
    if offset + kLogRecordMinSize > bytes.size then
      walking := false
    else
      let total := (loadU32 bytes offset).toNat
      if total < kLogRecordMinSize || offset + total > bytes.size
        then
        walking := false
      else
        match decodeLogRecord (bytes.extract offset (offset + total))
          with
        | .error _ => walking := false
        | .ok decoded =>
          records := records.push (offset.toUInt64, decoded.record)
          offset := offset + decoded.totalLength.toNat
  return { records, validEnd := offset.toUInt64 }

private def randomSpan (rng : MtRng) : IO LogSpan := do
  let offset := (← rng.below 3800).toUInt16
  let beforeLen := (← rng.below 40).toNat
  let afterLen ← if (← rng.below 3) == 0 then rng.below 40
    else pure beforeLen.toUInt64
  let mut before := ByteArray.empty
  for _ in [0:beforeLen] do
    before := before.push (← rng.below 256).toUInt8
  let mut after := ByteArray.empty
  for _ in [0:afterLen.toNat] do
    after := after.push (← rng.below 256).toUInt8
  return { offset, before, after }

/-- A random physiological script (the C++
`build_analysis_script`). -/
private structure AScript where
  bytes : ByteArray
  ends : Array Lsn
  checkpointLsns : Array Lsn

private def buildAnalysisScript (rng : MtRng) (txCount : Nat) :
    IO AScript := do
  let bytesRef ← IO.mkRef ByteArray.empty
  let endsRef ← IO.mkRef (#[] : Array Lsn)
  let ckptRef ← IO.mkRef (#[] : Array Lsn)
  let emit : LogRecord → IO Lsn := fun rec => do
    let encoded := encodeLogRecord rec
    let lsn := (← bytesRef.get).size.toUInt64
    bytesRef.modify (· ++ encoded)
    endsRef.modify (·.push (lsn + encoded.size.toUInt64))
    return lsn
  let emitCheckpoint : IO Unit := do
    let beginLsn ← emit { type := .beginCheckpoint }
    let endLsn ← emit
      { type := .endCheckpoint
        beginCheckpointLsn := beginLsn
        redoStartLsn := (← bytesRef.get).size.toUInt64
        rootPageId := kFirstTreePageId
        pageCount := 8 }
    ckptRef.modify (·.push endLsn)
  emitCheckpoint
  let mut nextTx : TxId := 1
  for _ in [0:txCount] do
    let tx := nextTx
    nextTx := nextTx + 1 + (← rng.below 3)
    let prevRef ← IO.mkRef (0 : Lsn)
    let ownRef ← IO.mkRef (#[] : Array Lsn)
    let emitTx : LogRecord → IO Lsn := fun rec => do
      let prev ← prevRef.get
      let stamped := { rec with txId := tx, prevLsn := prev }
      let lsn ← emit stamped
      prevRef.set lsn
      ownRef.modify (·.push lsn)
      return lsn
    let writes := (← rng.below 4).toNat
    for _ in [0:writes] do
      if (← rng.below 5) == 0 then
        let pageId := 2 + (← rng.below 5)
        let mut img := ByteArray.empty
        for _ in [0:kPageSize] do
          img := img.push (← rng.below 256).toUInt8
        let _ ← emitTx
          { type := .pageImage, pageId := pageId, pageImage := img }
      else
        let pageId := 2 + (← rng.below 5)
        let firstSpan ← randomSpan rng
        let mut spans := #[firstSpan]
        if (← rng.below 3) == 0 then
          let second ← randomSpan rng
          let secondOffset := firstSpan.offset.toNat +
            firstSpan.before.size + firstSpan.after.size + 8 +
            (← rng.below 64).toNat
          if secondOffset + second.before.size <= kPageSize &&
              secondOffset + second.after.size <= kPageSize then
            spans := spans.push
              { second with offset := secondOffset.toUInt16 }
        let _ ← emitTx
          { type := .update, pageId := pageId, spans := spans }
    let ending := (← rng.below 100).toNat
    if ending < 45 then
      let _ ← emitTx { type := .commit }
      let _ ← emitTx { type := .end }
    else if ending < 60 then
      let _ ← emitTx { type := .commit }
    else if ending < 80 then
      let own ← ownRef.get
      if !own.isEmpty then
        let _ ← emitTx { type := .abort }
        let written ← ownRef.get
        for i in [0:written.size] do
          let idx := written.size - 1 - i
          let pageId := 2 + (← rng.below 5)
          let span ← randomSpan rng
          let undoNext := if idx == 0 then 0 else written[idx - 1]!
          let _ ← emitTx
            { type := .clr, pageId := pageId, spans := #[span],
              undoNextLsn := undoNext }
        let _ ← emitTx { type := .end }
    if (← rng.below 3) == 0 then
      emitCheckpoint
  let finalBytes ← bytesRef.get
  let finalEnds ← endsRef.get
  let finalCkpts ← ckptRef.get
  return { bytes := finalBytes, ends := finalEnds, checkpointLsns := finalCkpts }

/-- The oracle's per-transaction state. -/
private structure OracleAtt where
  status : AttStatus := .running
  first : Lsn := 0
  last : Lsn := 0
  undoNext : Lsn := 0
  deriving Inhabited, DecidableEq

/-- The independent analysis (the C++ `oracle_analyze`):
the rules of 04 sections 2–3 re-implemented over the
walked records. -/
private structure Oracle where
  error : Bool := false
  fastPath : Bool := false
  validEnd : Lsn := 0
  scanStart : Lsn := 0
  redoStart : Lsn := 0
  lastCkpt : Lsn := 0
  maxTx : TxId := 0
  att : Std.TreeMap TxId OracleAtt := ∅
  dpt : Std.TreeMap PageId Lsn := ∅

private def oracleTouchesPage (rec : LogRecord) : Bool :=
  match rec.type with
  | .update | .pageImage | .pageRewrite => true
  | .clr => !rec.spans.isEmpty
  | _ => false

private def oracleAnalyze (walk : Walk) (metaPage : MetaPage)
    (streamSize : UInt64) : IO Oracle := do
  let mut byLsn : Std.TreeMap Lsn LogRecord := ∅
  for (lsn, rec) in walk.records do
    byLsn := byLsn.insert lsn rec
  if walk.records.isEmpty && streamSize == 0 then
    if metaPage.cleanShutdown && metaPage.logStartLsn == 0 then
      return { fastPath := true, redoStart := metaPage.redoStartLsn, lastCkpt := metaPage.lastCheckpointLsn }
    if metaPage.lastCheckpointLsn == 0 then
      return {}
    return { error := true }
  let out ← IO.mkRef (Oracle.mk false false 0 0 0 0 0 ∅ ∅)
  -- Adopt an EndCheckpoint's snapshot into the tables.
  let adopt : LogRecord → IO Bool := fun ckpt => do
    let mut att : Std.TreeMap TxId OracleAtt := ∅
    let mut dpt : Std.TreeMap PageId Lsn := ∅
    let mut maxTx := (← out.get).maxTx
    for e in ckpt.att do
      let mut state : OracleAtt :=
        { status := e.status, first := e.firstLsn, last := e.lastLsn }
      if e.status == .running then
        state := { state with undoNext := e.lastLsn }
      else if e.status == .aborting then
        match byLsn.get? e.lastLsn with
        | none => return false
        | some rec =>
          if rec.type == .clr then
            state := { state with undoNext := rec.undoNextLsn }
          else if rec.type == .abort then
            state := { state with undoNext := rec.prevLsn }
          else
            state := { state with undoNext := e.lastLsn }
      att := att.insert e.txId state
      maxTx := max maxTx e.txId
    for e in ckpt.dpt do
      dpt := dpt.insert e.pageId e.recLsn
    out.modify fun o => { o with att := att, dpt := dpt, maxTx := maxTx }
    return true
  let named : Option LogRecord :=
    if metaPage.lastCheckpointLsn == 0 then none
    else match byLsn.get? metaPage.lastCheckpointLsn with
      | some rec =>
        if rec.type == .endCheckpoint then some rec else none
      | none => none
  if let some n := named then
    if metaPage.cleanShutdown && streamSize == metaPage.logEndAtShutdown &&
        n.att.isEmpty && n.dpt.isEmpty then
      return { fastPath := true, validEnd := streamSize, scanStart := n.beginCheckpointLsn, redoStart := n.redoStartLsn, lastCkpt := metaPage.lastCheckpointLsn }
  let mut seeded := false
  let mut reached := false
  if let some n := named then
    if ← adopt n then
      out.modify fun o => { o with scanStart := n.beginCheckpointLsn, lastCkpt := metaPage.lastCheckpointLsn }
      seeded := true
    else
      return { error := true }
  let mut index := 0
  while index < walk.records.size do
    let (lsn, rec) := walk.records[index]!
    let o ← out.get
    if lsn < o.scanStart then
      index := index + 1
      continue
    out.modify fun o =>
      { o with validEnd := lsn + (encodeLogRecord rec).size.toUInt64 }
    if rec.type == .endCheckpoint then
      if seeded && lsn == metaPage.lastCheckpointLsn then
        reached := true
      if lsn > o.lastCkpt then
        if ← adopt rec then
          out.modify fun o => { o with lastCkpt := lsn, scanStart := rec.beginCheckpointLsn }
          let ns := rec.beginCheckpointLsn
          index := (walk.records.findIdx?
            (fun (l, _) => l >= ns)).getD walk.records.size
        else
          out.modify fun o => { o with error := true }
          return ← out.get
      else
        index := index + 1
      continue
    if rec.txId != 0 then
      out.modify fun o => { o with maxTx := max o.maxTx rec.txId }
    if oracleTouchesPage rec then
      let o2 ← out.get
      if !o2.dpt.contains rec.pageId then
        out.modify fun o =>
          { o with dpt := o.dpt.insert rec.pageId lsn }
    if rec.txId == 0 then
      index := index + 1
      continue
    let o3 ← out.get
    let cur := (o3.att.get? rec.txId).getD {}
    match rec.type with
    | .update | .pageImage | .pageRewrite =>
      let mut s := cur
      if s.first == 0 then s := { s with first := lsn }
      s := { s with last := lsn }
      if s.status == .running then s := { s with undoNext := lsn }
      out.modify fun o => { o with att := o.att.insert rec.txId s }
    | .clr =>
      let mut s := cur
      if s.first == 0 then s := { s with first := lsn }
      s := { s with last := lsn, status := .aborting, undoNext := rec.undoNextLsn }
      out.modify fun o => { o with att := o.att.insert rec.txId s }
    | .commit =>
      let mut s := cur
      if s.first == 0 then s := { s with first := lsn }
      s := { s with last := lsn, status := .committing }
      out.modify fun o => { o with att := o.att.insert rec.txId s }
    | .abort =>
      let mut s := cur
      if s.first == 0 then s := { s with first := lsn }
      s := { s with last := lsn, status := .aborting, undoNext := rec.prevLsn }
      out.modify fun o => { o with att := o.att.insert rec.txId s }
    | .end =>
      out.modify fun o => { o with att := o.att.erase rec.txId }
    | _ => pure ()
    index := index + 1
  if seeded && !reached then
    out.modify fun o => { o with error := true }
    return ← out.get
  let o ← out.get
  if o.dpt.isEmpty then
    out.modify fun o => { o with redoStart := o.lastCkpt }
  else
    let values := o.dpt.toList.map (·.2)
    let minRec := values.foldl min values[0]!
    out.modify fun o => { o with redoStart := minRec }
  return ← out.get

private def checkAnalysis (h : Harness) (base : String)
    (damaged : ByteArray) (metaPage : MetaPage) : IO Unit := do
  writeWholeFile h (base ++ ".wal.0000000001") damaged
  match ← LogReader.open base kLogSegmentSize with
  | .error es =>
    check h false s!"check_analysis: reader open {es.error}"
  | .ok reader =>
    check h true "check_analysis: reader open"
    let analysis ← analyzeLog reader metaPage
    let walk := walkStream damaged
    let oracle ← oracleAnalyze walk metaPage reader.streamSize
    check h (analysis.isOk == !oracle.error)
      "check_analysis: error agreement"
    if let .ok a := analysis then
      if !oracle.error then
        checkEq h a.validLogEnd oracle.validEnd
          "check_analysis: valid end"
        checkEq h a.scanStartLsn oracle.scanStart
          "check_analysis: scan start"
        checkEq h a.redoStartLsn oracle.redoStart
          "check_analysis: redo start"
        checkEq h a.lastCheckpointEndLsn oracle.lastCkpt
          "check_analysis: last ckpt"
        checkEq h a.maxTxId oracle.maxTx "check_analysis: max tx"
        check h (a.fastPath == oracle.fastPath)
          "check_analysis: fast path"
        check h (a.dpt.toList == oracle.dpt.toList)
          "check_analysis: dpt"
        checkEq h a.att.size oracle.att.size
          "check_analysis: att size"
        for (tx, want) in oracle.att.toList do
          match a.att.get? tx with
          | none =>
            check h false "check_analysis: att entry present"
          | some got =>
            check h true "check_analysis: att entry present"
            check h (got.status == want.status)
              "check_analysis: att status"
            checkEq h got.firstLsn want.first
              "check_analysis: att first"
            checkEq h got.lastLsn want.last
              "check_analysis: att last"
            checkEq h got.undoNextLsn want.undoNext
              "check_analysis: att undo next"
        match ← analyzeLog reader metaPage with
        | .error _ =>
          check h false "check_analysis: second analyze"
        | .ok again =>
          check h true "check_analysis: second analyze"
          checkEq h again.validLogEnd a.validLogEnd
            "check_analysis: deterministic end"
          checkEq h again.att.size a.att.size
            "check_analysis: deterministic att size"

/-- Part A: analyze_log over synthetic streams, seeds
1..300. -/
private def scannerFuzz (h : Harness) : IO Unit := do
  let base ← scratch "scan"
  cleanup base
  for seed in [1:301] do
    let rng ← MtRng.new (seed.toUInt64 * 0x9E3779B97F4A7C15 + 11)
    let txCount := 1 + (← rng.below 8).toNat
    let script ← buildAnalysisScript rng txCount
    let mut metaPage : MetaPage := { logSegmentSize := kLogSegmentSize }
    if !script.checkpointLsns.isEmpty && (← rng.below 4) != 0 then
      let idx := (← rng.below
        script.checkpointLsns.size.toUInt64).toNat
      metaPage := { metaPage with
        lastCheckpointLsn := script.checkpointLsns[idx]! }
    let mode := seed % 6
    let mut regionLo := 0
    if !script.ends.isEmpty && seed % 2 == 0 then
      regionLo := script.ends[(← rng.below
        script.ends.size.toUInt64).toNat]!.toNat
    let damaged ← applyDamage rng script.bytes mode regionLo
    checkAnalysis h base damaged metaPage
    if (← h.failures.get) > 20 then
      cleanup base
      return
  cleanup base

/-- Part C: decode_log_record over mutated records. -/
private def decodeFuzz (h : Harness) : IO Unit := do
  let rng ← MtRng.new 0xDEC0DE
  for _ in [0:3000] do
    let script ← buildAnalysisScript rng 1
    if !script.bytes.isEmpty then
      let mut bytes := script.bytes
      let mutations := (← rng.below 5).toNat
      for _ in [0:mutations] do
        let pos := (← rng.below bytes.size.toUInt64).toNat
        let v := 1 + (← rng.below 255).toNat
        bytes := bytes.set! pos (bytes[pos]! ^^^ v.toUInt8)
      match decodeLogRecord bytes with
      | .error _ => pure ()
      | .ok decoded =>
        let reencoded := encodeLogRecord decoded.record
        checkEq h reencoded.size decoded.totalLength.toNat
          "decode_fuzz: canonical size"
        check h (reencoded == bytes.extract 0 reencoded.size)
          "decode_fuzz: canonical bytes"

private def commitKv (h : Harness) (db : Db) (key value : String) :
    IO Unit := do
  match ← db.begin with
  | .error es => check h false s!"commit_kv: begin {es.error}"
  | .ok parts =>
    check h true "commit_kv: begin"
    let tx := Tx.ofParts db.txDb parts
    check h (← tx.put (bytesOf key) (bytesOf value)).isOk
      "commit_kv: put"
    check h (← tx.commit).isOk "commit_kv: commit"
    tx.destroy

private def scanAll (h : Harness) (db : Db) :
    IO (Std.TreeMap String String) := do
  let mut out : Std.TreeMap String String := ∅
  match ← db.begin with
  | .error es => check h false s!"scan_all: begin {es.error}"
  | .ok parts =>
    check h true "scan_all: begin"
    let tx := Tx.ofParts db.txDb parts
    match ← tx.scanRange ByteArray.empty ByteArray.empty with
    | .error es => check h false s!"scan_all: scan {es.error}"
    | .ok entries =>
      check h true "scan_all: scan"
      for e in entries do
        out := out.insert (stringOf e.key) (stringOf e.value)
    check h (← tx.commit).isOk "scan_all: commit"
    tx.destroy
  return out

private def padNum (n width : Nat) : String :=
  String.ofList (List.replicate (width - (toString n).length) '0') ++
    toString n

private def segmentFiles (base : String) : IO (Array String) := do
  let mut out : Array String := #[]
  let mut i := 1
  let mut going := true
  while going do
    let path := base ++ ".wal." ++ padNum i 10
    if ← System.FilePath.pathExists ⟨path⟩ then
      out := out.push path
      i := i + 1
    else
      going := false
  return out

private def copyDbFiles (h : Harness) (base copy : String) :
    IO Unit := do
  writeWholeFile h copy (← readWholeFile h base)
  let segments ← segmentFiles base
  let mut i := 1
  for segment in segments do
    writeWholeFile h (copy ++ ".wal." ++ padNum i 10)
      (← readWholeFile h segment)
    i := i + 1

/-- One operation of a Part B session script: a put (value
set) or a delete (value none) on one key. -/
private structure BOp where
  key : String
  value : Option String

/-- One scripted transaction; ending 0 = commit, 1 =
rollback, 2 = loser. -/
private structure BTx where
  ops : Array BOp
  ending : Nat

/-- One Part B round (the C++ `recovery_round`). -/
private def recoveryRound (h : Harness) (rng : MtRng)
    (seed : UInt64) : IO Unit := do
  let keys : Array String := #["aa", "ab", "b", "c", "dd", "e"]
  let base ← scratch "rec"
  let copy ← scratch "rec-copy"
  cleanup base
  cleanup copy
  let mut model : Std.TreeMap String String := ∅
  let mut baselineStream : UInt64 := 0
  -- Baseline: three committed transactions, clean shutdown.
  match ← Db.open base with
  | .error es =>
    check h false s!"recovery: baseline open {es.error}"
    return
  | .ok db =>
    check h true "recovery: baseline open"
    let mut baselineOk := true
    for t in [0:3] do
      if baselineOk then
        match ← db.begin with
        | .error es =>
          check h false s!"recovery: baseline begin {es.error}"
          baselineOk := false
        | .ok parts =>
          check h true "recovery: baseline begin"
          let tx := Tx.ofParts db.txDb parts
          let mut i := t
          while i < keys.size do
            let value := "base-" ++ keys[i]! ++ "-" ++ toString t
            check h (← tx.put (bytesOf keys[i]!)
              (bytesOf value)).isOk "recovery: baseline put"
            model := model.insert keys[i]! value
            i := i + 3
          check h (← tx.commit).isOk "recovery: baseline commit"
          tx.destroy
    if !baselineOk then
      db.destroy
      return
    check h (← db.shutdown).isOk "recovery: baseline shutdown"
    match ← LogReader.open base kLogSegmentSize with
    | .error es =>
      check h false s!"recovery: baseline reader {es.error}"
    | .ok reader =>
      check h true "recovery: baseline reader"
      baselineStream := reader.streamSize
  -- The script for session 2.
  let txCount := 1 + (← rng.below 4).toNat
  let mut script : Array BTx := #[]
  for t in [0:txCount] do
    let opsCount := 1 + (← rng.below 3).toNat
    let mut ops : Array BOp := #[]
    for o in [0:opsCount] do
      let key := keys[(← rng.below 6).toNat]!
      let value ← if (← rng.below 5) == 0 then pure none
        else pure (some ("s" ++ toString seed ++ "-" ++
          toString t ++ "-" ++ toString o))
      ops := ops.push { key, value }
    let endingDraw := (← rng.below 100).toNat
    let ending := if endingDraw < 60 then 0
      else if endingDraw < 80 then 1 else 2
    script := script.push { ops, ending }
  -- Session 2: run the script, freeze the files mid-session.
  let mut reachedEnding : Array Bool := #[]
  let mut sessionOk := true
  match ← Db.open base with
  | .error es =>
    check h false s!"recovery: session open {es.error}"
    return
  | .ok db =>
    check h true "recovery: session open"
    for btx in script do
      if sessionOk then
        match ← db.begin with
        | .error es =>
          check h false s!"recovery: session begin {es.error}"
          sessionOk := false
        | .ok parts =>
          check h true "recovery: session begin"
          let tx := Tx.ofParts db.txDb parts
          let mut dead := false
          for op in btx.ops do
            if !dead then
              match op.value with
              | some v =>
                match ← tx.put (bytesOf op.key) (bytesOf v) with
                | .error es =>
                  check h (es.error == .txAborted)
                    "recovery: put error is TxAborted"
                  dead := true
                | .ok _ => pure ()
              | none =>
                match ← tx.delete_ (bytesOf op.key) with
                | .error es =>
                  check h (es.error == .notFound ||
                    es.error == .txAborted)
                    "recovery: delete error kind"
                  if es.error == .txAborted then
                    dead := true
                | .ok _ => pure ()
          reachedEnding := reachedEnding.push (!dead)
          if dead then
            tx.destroy
          else
            match btx.ending with
            | 0 =>
              check h (← tx.commit).isOk "recovery: script commit"
              tx.destroy
            | 1 =>
              check h (← tx.rollback).isOk
                "recovery: script rollback"
              tx.destroy
            | _ => pure ()  -- loser: the handle is left open
                -- (never destroyed), holding its locks until
                -- the session Db is destroyed, as the C++
                -- losers vector holds its handles until scope
                -- exit after the freeze.
    if sessionOk then
      copyDbFiles h base copy
    db.destroy
    if !sessionOk then
      return
  -- Damage the frozen log's tail (session 2's region only).
  let mut segment ← readWholeFile h (copy ++ ".wal.0000000001")
  let mode := (← rng.below 5).toNat
  segment ← applyDamage rng segment mode baselineStream.toNat
  writeWholeFile h (copy ++ ".wal.0000000001") segment
  -- The expectation: walk the damaged stream and attribute
  -- its Commit records to the script's committing
  -- transactions, in order.
  match ← LogReader.open copy kLogSegmentSize with
  | .error es =>
    check h false s!"recovery: walk reader {es.error}"
    return
  | .ok reader =>
    check h true "recovery: walk reader"
    let scanner ← reader.scannerFrom 0
    let mut commitLsns : Array Lsn := #[]
    let mut scanning := true
    while scanning do
      match ← scanner.next with
      | .error _ =>
        check h false "recovery: scanner step"
        scanning := false
      | .ok none =>
        check h true "recovery: scanner step"
        scanning := false
      | .ok (some item) =>
        check h true "recovery: scanner step"
        if item.lsn >= baselineStream &&
            item.decoded.record.type == .commit then
          commitLsns := commitLsns.push item.lsn
    let mut walkedCommits := commitLsns.size
    let mut scriptIndex := 0
    for btx in script do
      let reached := reachedEnding[scriptIndex]!
      scriptIndex := scriptIndex + 1
      if reached && btx.ending == 0 then
        if walkedCommits == 0 then
          break
        walkedCommits := walkedCommits - 1
        for op in btx.ops do
          match op.value with
          | some v => model := model.insert op.key v
          | none => model := model.erase op.key
  match ← Db.open copy with
  | .error es =>
    check h false s!"recovery: reopen {es.error}"
    IO.eprintln s!"round seed {seed}: open failed"
    return
  | .ok db =>
    check h true "recovery: reopen"
    let got ← scanAll h db
    check h (got.toList == model.toList)
      "recovery: model after reopen"
    let postKey := "post-" ++ toString seed
    commitKv h db postKey "after"
    model := model.insert postKey "after"
    check h (← db.shutdown).isOk "recovery: shutdown"
  match ← Db.open copy with
  | .error es =>
    check h false s!"recovery: reopen 2 {es.error}"
  | .ok db =>
    check h true "recovery: reopen 2"
    let got ← scanAll h db
    check h (got.toList == model.toList)
      "recovery: model after reopen 2"
    check h (← db.shutdown).isOk "recovery: shutdown 2"
  cleanup base
  cleanup copy

/-- Part B: recovery through Db::open, seeds 1..120. -/
private def recoveryFuzz (h : Harness) : IO Unit := do
  for seed in [1:121] do
    let rng ← MtRng.new (seed.toUInt64 * 0xD1B54A32D192ED03 + 7)
    recoveryRound h rng seed.toUInt64
    if (← h.failures.get) > 20 then
      return

def runWalFuzzTest (h : Harness) : IO Unit := do
  scannerFuzz h
  decodeFuzz h
  recoveryFuzz h

end Test.WalFuzzTest
