/-
Port of `tests/overflow_test.cpp`: overflow storage tests
(design-mvcc/06) — the inline/chain thresholds for keys and
values, long keys and values end to end (put/get/scan/delete/
update), separator correctness after splits among long keys
(the tree checker validates the relaxed invariant of 06
section 4.1), the version-conversion rule of section 3.4,
chain freeing at the reclamation points of sections 5.3/5.4
(the crash-recovery path, whose marks live in the recovered
session's registry), and the configured size limits of
section 1.1. Check-for-check correspondence with the C++ file.

Adaptations:
- Keys and values are `ByteArray` throughout the port; the
  C++ `std::string` keys are their UTF-8 bytes, and the
  file-copy helper copies bytes (not text).
- `DbInner::open_existing` in `inspect` is
  `DbInner.openExistingWithOptions`; a `Db` handle left
  un-shut-down at a scope end is closed through `Db.destroy`,
  the port's destructor counterpart.
- The shared invariant checker lives in `Test.TreeChecker`,
  as the C++ keeps it in the shared `tree_checker.hpp`.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.OverflowChain
import JomoDB.Db
import JomoDB.Open
import JomoDB.Tree
import JomoDB.VersionStore
import Test.Harness
import Test.TreeChecker

namespace Test.OverflowTest

open JomoDB

private def scratchPath (name : String) : IO String :=
  Test.scratchPath "overflow" name

private def cleanup (base : String) : IO Unit := removeDbFiles base

/-- The C++ suite's `pattern`: byte i is
(i * 31 + seed * 17 + (i >> 8)) & 0xFF. -/
private def pattern (n seed : Nat) : ByteArray :=
  ⟨(Array.range n).map fun i =>
    ((i * 31 + seed * 17 + (i >>> 8)) &&& 0xFF).toUInt8⟩

/-- The C++ suite's `pattern_string`: `n` copies of `fill`,
with the byte at `varyAt` (when in range) bumped by one. -/
private def patternString (n : Nat) (fill : UInt8) (varyAt : Nat) :
    ByteArray :=
  ⟨(Array.range n).map fun i =>
    if i == varyAt then fill + 1 else fill⟩

private def getBytes (h : Harness) (tx : Tx) (key : ByteArray) :
    IO (Option ByteArray) := do
  match ← tx.get key with
  | .ok v => return some v
  | .error e =>
    checkEq h e.error Error.notFound "overflow: get error is NotFound"
    return none

private def commitPut (h : Harness) (db : Db) (key : ByteArray)
    (val : ByteArray) : IO Unit := do
  match ← db.begin with
  | .error _ => check h false "overflow: begin for put"
  | .ok parts =>
    let tx := Tx.ofParts db.txDb parts
    match ← tx.put key val with
    | .ok () => check h true "overflow: put"
    | .error _ => check h false "overflow: put"
    match ← tx.commit with
    | .ok () => check h true "overflow: commit put"
    | .error _ => check h false "overflow: commit put"

private def committedGet (h : Harness) (db : Db) (key : ByteArray) :
    IO (Option ByteArray) := do
  match ← db.begin with
  | .error _ => check h false "overflow: begin for get"; return none
  | .ok parts =>
    let tx := Tx.ofParts db.txDb parts
    let out ← getBytes h tx key
    match ← tx.commit with
    | .ok () => check h true "overflow: commit get"
    | .error _ => check h false "overflow: commit get"
    return out

private def createDb (h : Harness) (base : String)
    (options : Options := Options.defaults) : IO (Option Db) := do
  cleanup base
  match ← Db.openWithOptions base options with
  | .ok db => check h true "overflow: create db"; return some db
  | .error _ => check h false "overflow: create db"; return none

private def openDb (h : Harness) (base : String)
    (options : Options := Options.defaults) : IO (Option Db) := do
  match ← Db.openWithOptions base options with
  | .ok db => check h true "overflow: open db"; return some db
  | .error _ => check h false "overflow: open db"; return none

private def checkDbShutdown (h : Harness) (db : Db)
    (msg : String) : IO Unit := do
  match ← db.shutdown with
  | .ok () => check h true msg
  | .error _ => check h false msg

/-- Runs `fn` against a DbInner opened on an existing (shut
down) database, for chain and registry inspection — the
registry it sees is the recovery session's, which is where
recovery's own freeing marks live. -/
private def inspect (h : Harness) (base : String)
    (fn : DbInner → IO Unit) : IO Unit := do
  match ← DbInner.openExistingWithOptions base Options.defaults with
  | .error _ => check h false "overflow: inspect open"
  | .ok inner =>
    check h true "overflow: inspect open"
    fn inner
    match ← inner.shutdown with
    | .ok () => check h true "overflow: inspect shutdown"
    | .error _ => check h false "overflow: inspect shutdown"

private def chainOf (h : Harness) (inner : DbInner) (key : ByteArray) :
    IO (Array Tree.VersionInfo) := do
  let tree := Tree.new inner.treeDb
  let outRef ← IO.mkRef (#[] : Array Tree.VersionInfo)
  match ← tree.visitChain key (fun chain => outRef.set chain) with
  | .ok () => check h true "overflow: visit chain"
  | .error _ => check h false "overflow: visit chain"
  return ← outRef.get

private def kindIsFree (inner : DbInner) (id : PageId) : IO Bool := do
  match ← inner.pageKind id with
  | some e => return e.state == .free
  | none => return false

-- ------------------------------------------------------------------
-- The thresholds of 06 section 1.2: 1,024 bytes stores inline,
-- 1,025 chains — for keys and for values independently.
-- ------------------------------------------------------------------
private def boundarySizes (h : Harness) : IO Unit := do
  let base ← scratchPath "bounds"
  match ← createDb h base with
  | none => return
  | some db =>
    let keyInline := filled 1024 'a'.toNat.toUInt8
    let keyChained := filled 1025 'b'.toNat.toUInt8
    commitPut h db keyInline (bytesOf "v")
    commitPut h db keyChained (bytesOf "v")
    let valInline := pattern 1024 1
    let valChained := pattern 1025 2
    commitPut h db (bytesOf "vi") valInline
    commitPut h db (bytesOf "vc") valChained
    match ← committedGet h db (bytesOf "vi") with
    | some v => checkBytes h v valInline "overflow-bounds: vi value"
    | none => check h false "overflow-bounds: vi value"
    match ← committedGet h db (bytesOf "vc") with
    | some v => checkBytes h v valChained "overflow-bounds: vc value"
    | none => check h false "overflow-bounds: vc value"
    checkDbShutdown h db "overflow-bounds: shutdown"
  inspect h base fun inner => do
    let tree := Tree.new inner.treeDb
    match ← tree.headState (filled 1024 'a'.toNat.toUInt8) with
    | .error _ => check h false "overflow-bounds: head state inline key"
    | .ok hs =>
      check h true "overflow-bounds: head state inline key"
      checkEq h hs.keyChainHead 0 "overflow-bounds: inline key unchained"
    match ← tree.headState (filled 1025 'b'.toNat.toUInt8) with
    | .error _ => check h false "overflow-bounds: head state chained key"
    | .ok hs =>
      check h true "overflow-bounds: head state chained key"
      check h (hs.keyChainHead != 0) "overflow-bounds: long key chained"
    let chainI ← chainOf h inner (bytesOf "vi")
    checkEq h chainI.size 1 "overflow-bounds: vi one version"
    if chainI.size == 1 then
      checkEq h chainI[0]!.valueChainHead 0
        "overflow-bounds: inline value unchained"
      checkBytes h chainI[0]!.value (pattern 1024 1)
        "overflow-bounds: inline value in cell"
    let chainC ← chainOf h inner (bytesOf "vc")
    checkEq h chainC.size 1 "overflow-bounds: vc one version"
    if chainC.size == 1 then
      check h (chainC[0]!.valueChainHead != 0)
        "overflow-bounds: long value chained"
      check h chainC[0]!.value.isEmpty
        "overflow-bounds: nothing stored in cell"
      checkEq h chainC[0]!.valueLength 1025
        "overflow-bounds: chained value length"
  cleanup base

-- ------------------------------------------------------------------
-- A 200 KB key and a 1 MB value: round-trip through get, scan,
-- and a restart.
-- ------------------------------------------------------------------
private def longKeyAndValueRoundTrip (h : Harness) : IO Unit := do
  let base ← scratchPath "long"
  let bigKey := patternString 200000 'K'.toNat.toUInt8 150000
  let bigValue := pattern 1000000 7
  match ← createDb h base with
  | none => return
  | some db =>
    commitPut h db bigKey bigValue
    commitPut h db (bytesOf "small") (bytesOf "s")
    match ← committedGet h db bigKey with
    | some v => checkBytes h v bigValue "overflow-long: big value"
    | none => check h false "overflow-long: big value"
    -- A scan materialises the full key.
    match ← db.begin with
    | .error _ => check h false "overflow-long: begin scan"
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.scanRange ByteArray.empty ByteArray.empty with
      | .error _ => check h false "overflow-long: scan"
      | .ok entries =>
        check h true "overflow-long: scan"
        checkEq h entries.size 2 "overflow-long: scan size"
        if entries.size == 2 then
          checkBytes h entries[0]!.key bigKey "overflow-long: scan key 0"
          checkBytes h entries[0]!.value bigValue
            "overflow-long: scan value 0"
          checkBytes h entries[1]!.key (bytesOf "small")
            "overflow-long: scan key 1"
      match ← tx.commit with
      | .ok () => check h true "overflow-long: commit scan"
      | .error _ => check h false "overflow-long: commit scan"
    checkDbShutdown h db "overflow-long: shutdown"
  match ← openDb h base with
  | none => return
  | some db =>
    match ← committedGet h db bigKey with
    | some v => checkBytes h v bigValue "overflow-long: big value (2)"
    | none => check h false "overflow-long: big value (2)"
    checkDbShutdown h db "overflow-long: shutdown (2)"
  cleanup base

-- ------------------------------------------------------------------
-- Updates across the threshold, both directions.
-- ------------------------------------------------------------------
private def updateLongShort (h : Harness) : IO Unit := do
  let base ← scratchPath "upd"
  match ← createDb h base with
  | none => return
  | some db =>
    let longValue := pattern 5000 3
    let shortValue := pattern 100 4
    commitPut h db (bytesOf "k") longValue
    commitPut h db (bytesOf "k") shortValue
    match ← committedGet h db (bytesOf "k") with
    | some v => checkBytes h v shortValue "overflow-upd: short after long"
    | none => check h false "overflow-upd: short after long"
    commitPut h db (bytesOf "k") longValue
    match ← committedGet h db (bytesOf "k") with
    | some v => checkBytes h v longValue "overflow-upd: long after short"
    | none => check h false "overflow-upd: long after short"
    match ← db.begin with
    | .error _ => check h false "overflow-upd: begin"
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.put (bytesOf "k") shortValue with
      | .ok () => check h true "overflow-upd: put short"
      | .error _ => check h false "overflow-upd: put short"
      match ← tx.put (bytesOf "k") longValue with
      | .ok () => check h true "overflow-upd: put long"
      | .error _ => check h false "overflow-upd: put long"
      -- The transaction reads its own chained value back.
      match ← getBytes h tx (bytesOf "k") with
      | some v => checkBytes h v longValue "overflow-upd: own long"
      | none => check h false "overflow-upd: own long"
      match ← tx.put (bytesOf "k") shortValue with
      | .ok () => check h true "overflow-upd: put short (2)"
      | .error _ => check h false "overflow-upd: put short (2)"
      match ← getBytes h tx (bytesOf "k") with
      | some v => checkBytes h v shortValue "overflow-upd: own short"
      | none => check h false "overflow-upd: own short"
      match ← tx.commit with
      | .ok () => check h true "overflow-upd: commit"
      | .error _ => check h false "overflow-upd: commit"
    match ← committedGet h db (bytesOf "k") with
    | some v => checkBytes h v shortValue "overflow-upd: final short"
    | none => check h false "overflow-upd: final short"
    checkDbShutdown h db "overflow-upd: shutdown"
  cleanup base

-- ------------------------------------------------------------------
-- Delete of a long-key entry, and scan ordering among long keys
-- that share more than a stored prefix (06 section 4.4).
-- ------------------------------------------------------------------
private def deleteAndScanOrdering (h : Harness) : IO Unit := do
  let base ← scratchPath "scan"
  match ← createDb h base with
  | none => return
  | some db =>
    -- Keys sharing a 100-byte prefix, distinguished at byte
    -- 100 (past the 64-byte stored prefix), inserted shuffled.
    let keys : Array ByteArray := (Array.range 12).map fun i =>
      ⟨(Array.range 300).map fun j =>
        if j == 100 then ('a'.toNat + i).toUInt8
        else if j == 200 then ('z'.toNat - i).toUInt8
        else 'p'.toNat.toUInt8⟩
    let shuffledRef ← IO.mkRef keys
    for i in [0:12] do
      let s ← shuffledRef.get
      let j := (i * 5 + 3) % 12
      shuffledRef.set ((s.set! i s[j]!).set! j s[i]!)
    let shuffled ← shuffledRef.get
    for k in shuffled do
      commitPut h db k (bytesOf "v")
    match ← db.begin with
    | .error _ => check h false "overflow-scan: begin"
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.scanRange ByteArray.empty ByteArray.empty with
      | .error _ => check h false "overflow-scan: scan"
      | .ok entries =>
        check h true "overflow-scan: scan"
        checkEq h entries.size keys.size "overflow-scan: scan size"
        -- `keys` was built in ascending order of byte 100.
        for i in [0:min keys.size entries.size] do
          checkBytes h entries[i]!.key keys[i]!
            s!"overflow-scan: key at {i}"
      -- A bounded scan whose bounds are long keys themselves
      -- returns exactly the covered keys.
      match ← tx.scanRange keys[3]! keys[7]! with
      | .error _ => check h false "overflow-scan: bounded scan"
      | .ok bounded =>
        check h true "overflow-scan: bounded scan"
        checkEq h bounded.size 4 "overflow-scan: bounded size"
      match ← tx.commit with
      | .ok () => check h true "overflow-scan: commit"
      | .error _ => check h false "overflow-scan: commit"
    -- Delete one long-key entry.
    match ← db.begin with
    | .error _ => check h false "overflow-scan: begin delete"
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.delete_ keys[5]! with
      | .ok () => check h true "overflow-scan: delete"
      | .error _ => check h false "overflow-scan: delete"
      match ← tx.commit with
      | .ok () => check h true "overflow-scan: commit delete"
      | .error _ => check h false "overflow-scan: commit delete"
    match ← committedGet h db keys[5]! with
    | some _ => check h false "overflow-scan: deleted key gone"
    | none => check h true "overflow-scan: deleted key gone"
    match ← committedGet h db keys[4]! with
    | some _ => check h true "overflow-scan: neighbour survives"
    | none => check h false "overflow-scan: neighbour survives"
    checkDbShutdown h db "overflow-scan: shutdown"
  cleanup base

-- ------------------------------------------------------------------
-- Splits among long keys: the tree checker validates the
-- relaxed separator invariant over the full keys.
-- ------------------------------------------------------------------
private def splitsWithLongKeys (h : Harness) : IO Unit := do
  let base ← scratchPath "splits"
  match ← createDb h base with
  | none => return
  | some db =>
    -- 2,000-byte keys sharing a 1,900-byte prefix (the derived
    -- separators are themselves chained), small values.
    let sharedPrefix := filled 1900 's'.toNat.toUInt8
    let mut model : Array (ByteArray × ByteArray) := #[]
    for i in [0:80] do
      let k := sharedPrefix ++ bytesOf (toString (1000 + i)) ++
        filled 96 'q'.toNat.toUInt8
      let v := pattern 40 i
      commitPut h db k v
      model := model.push (k, v)
    for (k, v) in model do
      match ← committedGet h db k with
      | some got => checkBytes h got v "overflow-splits: read back"
      | none => check h false "overflow-splits: read back"
    checkDbShutdown h db "overflow-splits: shutdown"
  inspect h base fun inner => do
    TreeChecker.checkTree h inner "overflow-splits: invariant checker"
  cleanup base

-- ------------------------------------------------------------------
-- Conversion (06 section 3.4): inserting a newer version over
-- an inline head moves the head's value into a chain; a
-- snapshot taken before still reads the full value.
-- ------------------------------------------------------------------
private def conversionKeepsOldSnapshot (h : Harness) : IO Unit := do
  let base ← scratchPath "conv"
  match ← createDb h base with
  | none => return
  | some db =>
    let v1 := pattern 300 11
    let v2 := pattern 300 12
    commitPut h db (bytesOf "k") v1
    match ← db.begin with  -- snapshot before the second put
    | .error _ => check h false "overflow-conv: begin reader"
    | .ok readerParts =>
      commitPut h db (bytesOf "k") v2
      -- The old snapshot still reads the full first value, and
      -- a fresh reader reads the second.
      let reader := Tx.ofParts db.txDb readerParts
      match ← getBytes h reader (bytesOf "k") with
      | some v => checkBytes h v v1 "overflow-conv: old snapshot value"
      | none => check h false "overflow-conv: old snapshot value"
      match ← reader.commit with
      | .ok () => check h true "overflow-conv: reader commit"
      | .error _ => check h false "overflow-conv: reader commit"
    match ← committedGet h db (bytesOf "k") with
    | some v => checkBytes h v v2 "overflow-conv: fresh value"
    | none => check h false "overflow-conv: fresh value"
    checkDbShutdown h db "overflow-conv: shutdown"
  inspect h base fun inner => do
    -- The older version's representation is chained now; only
    -- the newest holds its value in its cell.
    let chain ← chainOf h inner (bytesOf "k")
    checkEq h chain.size 2 "overflow-conv: two versions"
    if chain.size == 2 then
      checkEq h chain[0]!.valueChainHead 0 "overflow-conv: head inline"
      check h (chain[1]!.valueChainHead != 0)
        "overflow-conv: older version chained"
      check h chain[1]!.value.isEmpty "overflow-conv: older cell empty"
      checkEq h chain[1]!.valueLength (pattern 300 11).size.toUInt64
        "overflow-conv: older value length"
  cleanup base

-- ------------------------------------------------------------------
-- Runtime abort with chains (06 section 5.4).
-- ------------------------------------------------------------------
private def abortRestoresChains (h : Harness) : IO Unit := do
  let base ← scratchPath "abort"
  match ← createDb h base with
  | none => return
  | some db =>
    let committed := pattern 200 21
    commitPut h db (bytesOf "victim") committed  -- inline head
    let longKey := filled 3000 'L'.toNat.toUInt8
    let longValue := pattern 9000 22
    match ← db.begin with
    | .error _ => check h false "overflow-abort: begin"
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      -- A long value under a long key (both chains), and an
      -- insert over the inline committed head (conversion).
      match ← tx.put longKey longValue with
      | .ok () => check h true "overflow-abort: put long"
      | .error _ => check h false "overflow-abort: put long"
      match ← tx.put (bytesOf "victim") (pattern 200 23) with
      | .ok () => check h true "overflow-abort: put victim"
      | .error _ => check h false "overflow-abort: put victim"
      match ← tx.rollback with
      | .ok () => check h true "overflow-abort: rollback"
      | .error _ => check h false "overflow-abort: rollback"
    match ← committedGet h db longKey with
    | some _ => check h false "overflow-abort: long key gone"
    | none => check h true "overflow-abort: long key gone"
    match ← committedGet h db (bytesOf "victim") with
    | some v => checkBytes h v committed "overflow-abort: victim restored"
    | none => check h false "overflow-abort: victim restored"
    checkDbShutdown h db "overflow-abort: shutdown"
  inspect h base fun inner => do
    let vc ← chainOf h inner (bytesOf "victim")
    checkEq h vc.size 1 "overflow-abort: victim one version"
    if vc.size == 1 then
      -- The conversion was undone with the insert: the head
      -- holds its value inline again.
      checkEq h vc[0]!.valueChainHead 0 "overflow-abort: head inline again"
      checkBytes h vc[0]!.value (pattern 200 21)
        "overflow-abort: head value restored"
    let lc ← chainOf h inner (filled 3000 'L'.toNat.toUInt8)
    check h lc.isEmpty "overflow-abort: long key chain empty"
  cleanup base

-- ------------------------------------------------------------------
-- Crash recovery with chains (06 section 5.4, 03 section 2.7).
-- ------------------------------------------------------------------

/-- Copies the DB file and its WAL segments (`<base>.wal.` +
ten digits, numbered from 1) — the C++ `copy_file_family`. -/
private def copyFileBytes (h : Harness) (srcPath dstPath : String) :
    IO Unit := do
  match ← File.open srcPath oRdOnly with
  | .error _ => check h false s!"overflow-crash: copy open {srcPath}"
  | .ok src =>
    check h true s!"overflow-crash: copy open {srcPath}"
    let size ← src.size
    match size with
    | .error _ => check h false "overflow-crash: copy size"
    | .ok n =>
      match ← src.readAt 0 n.toNat with
      | .error _ => check h false "overflow-crash: copy read"
      | .ok bytes =>
        match ← File.open dstPath (oRdWr ||| oCreat ||| oTrunc) with
        | .error _ => check h false "overflow-crash: copy create"
        | .ok dst =>
          match ← dst.writeAt 0 bytes with
          | .ok () => check h true "overflow-crash: copy written"
          | .error _ => check h false "overflow-crash: copy written"
          dst.close
    src.close

private def copyFileFamily (h : Harness) (srcBase dstBase : String) :
    IO Unit := do
  copyFileBytes h srcBase dstBase
  let mut i : Nat := 1
  let mut done := false
  while !done do
    let suffix := ".wal." ++ (toString (10000000000 + i)).drop 1
    if ← pathExists (srcBase ++ suffix) then
      copyFileBytes h (srcBase ++ suffix) (dstBase ++ suffix)
      i := i + 1
    else
      done := true

private def crashRecoveryWithChains (h : Harness) : IO Unit := do
  let base ← scratchPath "crash"
  let copyBase ← scratchPath "crashcopy"
  cleanup base
  cleanup copyBase
  let committedValue := pattern 6000 31
  let loserKey := filled 2500 'Z'.toNat.toUInt8
  let loserValue := pattern 7000 32
  match ← createDb h base with
  | none => return
  | some db =>
    commitPut h db (bytesOf "anchor") committedValue  -- chained value
    commitPut h db (bytesOf "victim") (pattern 200 33)  -- inline head
    -- The loser: a chained entry of its own, plus an insert
    -- over the victim's inline head (a conversion).
    match ← db.begin with
    | .error _ => check h false "overflow-crash: begin loser"
    | .ok parts =>
      let loser := Tx.ofParts db.txDb parts
      match ← loser.put loserKey loserValue with
      | .ok () => check h true "overflow-crash: loser put own"
      | .error _ => check h false "overflow-crash: loser put own"
      match ← loser.put (bytesOf "victim") (pattern 200 34) with
      | .ok () => check h true "overflow-crash: loser put victim"
      | .error _ => check h false "overflow-crash: loser put victim"
    -- A winner commit flushes the WAL through the loser's
    -- records, so the copy below holds them.
    commitPut h db (bytesOf "marker") (bytesOf "x")
    copyFileFamily h base copyBase
    -- Abandon the original without shutdown: the loser's fate
    -- in the ORIGINAL is irrelevant — the copy holds the
    -- pre-abandon state. (The handle's cleanup touches only
    -- the original's files.)
    db.destroy
  cleanup base
  -- Open the copy through its DbInner directly: the recovery
  -- below runs in THIS session, whose page-kind registry is
  -- where recovery's freeing marks live.
  match ← DbInner.openExistingWithOptions copyBase Options.defaults with
  | .error _ => check h false "overflow-crash: open copy"
  | .ok inner =>
    check h true "overflow-crash: open copy"
    let store : VersionStore :=
      { db := { treeDb := inner.treeDb,
                statusOf := fun id => inner.statusOf id } }
    let visibleGet (key : ByteArray) : IO (Result (Option ByteArray)) :=
      store.get 0 (~~~0) key
    -- The committed chained value survived; the loser's entry
    -- is gone; the victim reads its committed value.
    match ← visibleGet (bytesOf "anchor") with
    | .ok (some v) =>
      checkBytes h v committedValue "overflow-crash: anchor survived"
    | _ => check h false "overflow-crash: anchor survived"
    match ← visibleGet loserKey with
    | .ok none => check h true "overflow-crash: loser entry gone"
    | _ => check h false "overflow-crash: loser entry gone"
    match ← visibleGet (bytesOf "victim") with
    | .ok (some v) =>
      checkBytes h v (pattern 200 33) "overflow-crash: victim value"
    | _ => check h false "overflow-crash: victim value"
    -- The victim's surviving version still references the
    -- conversion chain the loser wrote, and recovery kept it.
    let vc ← chainOf h inner (bytesOf "victim")
    checkEq h vc.size 1 "overflow-crash: victim one version"
    if vc.size == 1 then
      check h (vc[0]!.valueChainHead != 0)
        "overflow-crash: victim conversion chain"
      check h (!(← kindIsFree inner vc[0]!.valueChainHead))
        "overflow-crash: conversion chain kept"
      let chains : OverflowChains := ⟨inner.chainDb⟩
      match ← chains.readChain vc[0]!.valueChainHead
          vc[0]!.valueLength kChainKindValue with
      | .ok bytes =>
        checkBytes h bytes (pattern 200 33)
          "overflow-crash: value reads through chain"
      | .error _ =>
        check h false "overflow-crash: value reads through chain"
    -- The anchor's committed chain is not Free either.
    let ac ← chainOf h inner (bytesOf "anchor")
    checkEq h ac.size 1 "overflow-crash: anchor one version"
    if ac.size == 1 then
      check h (ac[0]!.valueChainHead != 0) "overflow-crash: anchor chained"
      check h (!(← kindIsFree inner ac[0]!.valueChainHead))
        "overflow-crash: anchor chain kept"
    -- The loser's own chains were freed by recovery's
    -- reclamation: its value chain (7,000 bytes, 2 pages) and
    -- its key chain (2,436 bytes, 1 page) account for at least
    -- three Free overflow pages in this session's registry.
    let mut freeOverflow : Nat := 0
    let pageCount ← inner.pageCount
    for id in [2:pageCount.toNat] do
      match ← inner.pageKind id.toUInt64 with
      | some e =>
        if e.kind == .overflow && e.state == .free then
          freeOverflow := freeOverflow + 1
      | none => pure ()
    check h (freeOverflow >= 3) "overflow-crash: loser chains freed"
    match ← inner.shutdown with
    | .ok () => check h true "overflow-crash: shutdown copy"
    | .error _ => check h false "overflow-crash: shutdown copy"
  cleanup copyBase

-- ------------------------------------------------------------------
-- The configured limits (06 section 1.1).
-- ------------------------------------------------------------------
private def writeTextFile (h : Harness) (path text : String) :
    IO Unit := do
  match ← File.open path (oRdWr ||| oCreat ||| oTrunc) with
  | .error _ => check h false s!"overflow-limits: write {path}"
  | .ok f =>
    check h true s!"overflow-limits: write {path}"
    match ← f.writeAt 0 (bytesOf text) with
    | .ok () => check h true "overflow-limits: written"
    | .error _ => check h false "overflow-limits: written"
    f.close

private def configLimitEnforcement (h : Harness) : IO Unit := do
  let base ← scratchPath "limits"
  let conf := base ++ "-test.conf"
  cleanup base
  removeQuiet conf
  writeTextFile h conf "storage.max_value_bytes = 4096\n"
  match ← Db.openWithOptions base { config_path := conf } with
  | .error _ => check h false "overflow-limits: open (4096)"
  | .ok db =>
    check h true "overflow-limits: open (4096)"
    match ← db.begin with
    | .error _ => check h false "overflow-limits: begin"
    | .ok parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.put (bytesOf "k") (pattern 4097 41) with
      | .error e =>
        checkEq h e.error Error.valueTooLarge
          "overflow-limits: 4097 refused"
      | .ok () => check h false "overflow-limits: 4097 refused"
      -- The rejection leaves the transaction active.
      match ← tx.put (bytesOf "k") (pattern 4096 42) with
      | .ok () => check h true "overflow-limits: 4096 admitted"
      | .error _ => check h false "overflow-limits: 4096 admitted"
      match ← tx.commit with
      | .ok () => check h true "overflow-limits: commit"
      | .error _ => check h false "overflow-limits: commit"
    checkDbShutdown h db "overflow-limits: shutdown"
  writeTextFile h conf "storage.max_value_bytes = 8192\n"
  match ← Db.openWithOptions base { config_path := conf } with
  | .error _ => check h false "overflow-limits: open (8192)"
  | .ok db =>
    check h true "overflow-limits: open (8192)"
    commitPut h db (bytesOf "k") (pattern 4097 41)
    match ← committedGet h db (bytesOf "k") with
    | some v =>
      checkBytes h v (pattern 4097 41)
        "overflow-limits: raised limit admits"
    | none => check h false "overflow-limits: raised limit admits"
    checkDbShutdown h db "overflow-limits: shutdown (2)"
  cleanup base
  removeQuiet conf

def run (h : Harness) : IO Unit := do
  boundarySizes h
  longKeyAndValueRoundTrip h
  updateLongShort h
  deleteAndScanOrdering h
  splitsWithLongKeys h
  conversionKeepsOldSnapshot h
  abortRestoresChains h
  crashRecoveryWithChains h
  configLimitEnforcement h

end Test.OverflowTest
