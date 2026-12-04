/-
Port of `tests/boundary_test.cpp`: boundary conditions at the
public API level — the size limits of 02 section 5 (maximum
key, the guaranteed value size, per-operation values up to the
absolute ceiling), the empty value, a single-entry database,
multi-level growth driven entirely through transactions, and
scan edge cases, with persistence across shutdown/reopen.
Check-for-check correspondence with the C++ file.

Adaptations:
- Keys and values are `ByteArray` throughout the port; the
  C++ `std::map` model of a full scan is an ordered array of
  key/value pairs compared entry by entry.
- `snprintf` key formats are the zero-padding helpers below.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.Db
import JomoDB.Open
import Test.Harness

namespace Test.BoundaryTest

open JomoDB

private def scratchPath (name : String) : IO String :=
  Test.scratchPath "boundary" name

private def cleanup (base : String) : IO Unit := removeDbFiles base

/-- A value of `size` bytes whose content depends on position
and seed, so a shifted or truncated round-trip cannot pass
(the C++ `pattern_value`). -/
private def patternValue (size seed : Nat) : ByteArray :=
  ⟨(Array.range size).map fun i =>
    ((seed * 131 + i * 7 + (i >>> 3)) &&& 0xFF).toUInt8⟩

/-- Zero-pads `s` on the left to width `w` (the C++ `%0Nd`
formats, for values known to fit). -/
private def padTo (w : Nat) (s : String) : String :=
  String.ofList (List.replicate (w - s.length) '0') ++ s

private def expectOk (h : Harness) (r : Except ErrorState α)
    (msg : String) : IO Unit :=
  check h r.isOk msg

private def openFresh (h : Harness) (name : String) :
    IO (Option Db) := do
  let base ← scratchPath name
  cleanup base
  match ← Db.open base with
  | .ok db => check h true "boundary: open fresh"; return some db
  | .error _ => check h false "boundary: open fresh"; return none

private def reopen (h : Harness) (name : String) :
    IO (Option Db) := do
  let base ← scratchPath name
  match ← Db.open base with
  | .ok db => check h true "boundary: reopen"; return some db
  | .error _ => check h false "boundary: reopen"; return none

/-- Begins a transaction, returning its `Tx.BeginParts` (the
handle itself is `Type 1` and cannot ride in an `Option`;
callers assemble it with `Tx.ofParts db.txDb parts`). -/
private def beginParts (h : Harness) (db : Db) (msg : String) :
    IO (Option Tx.BeginParts) := do
  match ← db.begin with
  | .ok parts => return some parts
  | .error _ => check h false msg; return none

private def commitPut (h : Harness) (db : Db) (key value : ByteArray) :
    IO Unit := do
  match ← beginParts h db "boundary: begin for put" with
  | none => return
  | some tx =>
    let tx := Tx.ofParts db.txDb tx
    expectOk h (← tx.put key value) "boundary: put"
    expectOk h (← tx.commit) "boundary: commit put"

private def committedGet (h : Harness) (db : Db) (key : ByteArray) :
    IO (Option ByteArray) := do
  match ← beginParts h db "boundary: begin for get" with
  | none => return none
  | some tx =>
    let tx := Tx.ofParts db.txDb tx
    let out ← match ← tx.get key with
      | .ok v => pure (some v)
      | .error e =>
        checkEq h e.error Error.notFound
          "boundary: get error is NotFound"
        pure none
    expectOk h (← tx.commit) "boundary: commit get"
    return out

/-- The full scan as ordered key/value pairs (the C++ `scan_all`
map, in scan order). -/
private def scanAll (h : Harness) (db : Db) :
    IO (Array (ByteArray × ByteArray)) := do
  match ← beginParts h db "boundary: begin for scan" with
  | none => return #[]
  | some tx =>
    let tx := Tx.ofParts db.txDb tx
    let out ← match ← tx.scanRange ByteArray.empty ByteArray.empty with
      | .ok entries =>
        check h true "boundary: scan"
        pure (entries.map fun e => (e.key, e.value))
      | .error _ =>
        check h false "boundary: scan"
        pure #[]
    expectOk h (← tx.commit) "boundary: commit scan"
    return out

private def checkScanEq (h : Harness)
    (actual expected : Array (ByteArray × ByteArray))
    (msg : String) : IO Unit := do
  checkEq h actual.size expected.size s!"{msg}: size"
  for i in [0:min actual.size expected.size] do
    checkBytes h actual[i]!.1 expected[i]!.1 s!"{msg}: key {i}"
    checkBytes h actual[i]!.2 expected[i]!.2 s!"{msg}: value {i}"

private def findValue (entries : Array (ByteArray × ByteArray))
    (key : ByteArray) : Option ByteArray :=
  (entries.find? fun e => e.1 == key).map (·.2)

private def checkDbShutdown (h : Harness) (db : Db) : IO Unit := do
  expectOk h (← db.shutdown) "boundary: shutdown"

-- ----------------------------------------------------------------
-- Maximum key (1,024 bytes) with a 1,934-byte value, including
-- after the tree has split around it.
-- ----------------------------------------------------------------
private def maxKeyAndGuaranteedValue (h : Harness) : IO Unit := do
  match ← openFresh h "maxkey" with
  | none => return
  | some db =>
    let keyA := filled 1024 'K'.toNat.toUInt8
    let keyB := filled 1024 'L'.toNat.toUInt8
    let valueA := patternValue 1934 1
    let valueB := patternValue 1934 2
    commitPut h db keyA valueA
    -- Force splits with ordinary keys, then place the second
    -- max-size pair (see the C++ comment: the 1,934-byte value
    -- is within the per-operation limit for every legal
    -- high-key length).
    for i in [0:120] do
      commitPut h db (bytesOf ("f" ++ padTo 3 (toString i)))
        (patternValue 64 i)
    commitPut h db keyB valueB
    checkDbShutdown h db
  match ← reopen h "maxkey" with
  | none => return
  | some db =>
    let keyA := filled 1024 'K'.toNat.toUInt8
    let keyB := filled 1024 'L'.toNat.toUInt8
    match ← committedGet h db keyA with
    | some v => checkBytes h v (patternValue 1934 1) "boundary: value a"
    | none => check h false "boundary: value a"
    match ← committedGet h db keyB with
    | some v => checkBytes h v (patternValue 1934 2) "boundary: value b"
    | none => check h false "boundary: value b"
    let all ← scanAll h db
    checkEq h all.size 122 "boundary: 122 entries"
    checkDbShutdown h db
  cleanup (← scratchPath "maxkey")

-- ----------------------------------------------------------------
-- Values at and past the old per-operation ceiling.
-- ----------------------------------------------------------------
private def perOperationCeiling (h : Harness) : IO Unit := do
  match ← openFresh h "ceil1" with
  | none => return
  | some db =>
    let value := patternValue kAbsoluteMaxValueSize 3
    commitPut h db (bytesOf "x") value
    checkDbShutdown h db
  match ← reopen h "ceil1" with
  | none => return
  | some db =>
    match ← committedGet h db (bytesOf "x") with
    | some v =>
      checkBytes h v (patternValue kAbsoluteMaxValueSize 3)
        "boundary: ceiling value 1"
    | none => check h false "boundary: ceiling value 1"
    checkDbShutdown h db
  cleanup (← scratchPath "ceil1")
  match ← openFresh h "ceil2" with
  | none => return
  | some db =>
    let key := filled 1024 'K'.toNat.toUInt8
    commitPut h db key (patternValue 2958 4)
    checkDbShutdown h db
  match ← reopen h "ceil2" with
  | none => return
  | some db =>
    let key := filled 1024 'K'.toNat.toUInt8
    match ← committedGet h db key with
    | some v =>
        checkBytes h v (patternValue 2958 4)
          "boundary: ceiling value 2"
    | none => check h false "boundary: ceiling value 2"
    checkDbShutdown h db
  cleanup (← scratchPath "ceil2")
  -- The sizes the ceiling used to reject are ordinary chained
  -- values now (design-mvcc/06).
  match ← openFresh h "ceil3" with
  | none => return
  | some db =>
    let key := filled 1024 'K'.toNat.toUInt8
    commitPut h db key (patternValue 2959 5)
    commitPut h db (bytesOf "x") (patternValue (kAbsoluteMaxValueSize + 1) 6)
    checkDbShutdown h db
  match ← reopen h "ceil3" with
  | none => return
  | some db =>
    let key := filled 1024 'K'.toNat.toUInt8
    match ← committedGet h db key with
    | some v =>
        checkBytes h v (patternValue 2959 5)
          "boundary: ceiling value 3"
    | none => check h false "boundary: ceiling value 3"
    match ← committedGet h db (bytesOf "x") with
    | some v =>
      checkBytes h v (patternValue (kAbsoluteMaxValueSize + 1) 6)
        "boundary: ceiling value 4"
    | none => check h false "boundary: ceiling value 4"
    checkDbShutdown h db
  cleanup (← scratchPath "ceil3")

-- ----------------------------------------------------------------
-- The empty value: a real value, distinct from NotFound.
-- ----------------------------------------------------------------
private def emptyValuePersists (h : Harness) : IO Unit := do
  match ← openFresh h "emptyval" with
  | none => return
  | some db =>
    commitPut h db (bytesOf "e") ByteArray.empty
    commitPut h db (bytesOf "f") (bytesOf "x")
    checkDbShutdown h db
  match ← reopen h "emptyval" with
  | none => return
  | some db =>
    match ← committedGet h db (bytesOf "e") with
    | some v => check h v.isEmpty "boundary: empty value"
    | none => check h false "boundary: empty value"
    let all ← scanAll h db
    checkEq h all.size 2 "boundary: two entries"
    match findValue all (bytesOf "e") with
    | some v => check h v.isEmpty "boundary: scanned empty value"
    | none => check h false "boundary: scanned empty value"
    -- Delete it; after another reopen it is NotFound, not empty.
    match ← beginParts h db "boundary: begin for delete" with
    | none => return
    | some tx =>
      let tx := Tx.ofParts db.txDb tx
      expectOk h (← tx.delete_ (bytesOf "e")) "boundary: delete e"
      expectOk h (← tx.commit) "boundary: commit delete"
    checkDbShutdown h db
  match ← reopen h "emptyval" with
  | none => return
  | some db =>
    match ← committedGet h db (bytesOf "e") with
    | some _ => check h false "boundary: e is NotFound"
    | none => check h true "boundary: e is NotFound"
    match ← committedGet h db (bytesOf "f") with
    | some v => checkBytes h v (bytesOf "x") "boundary: f survives"
    | none => check h false "boundary: f survives"
    checkDbShutdown h db
  cleanup (← scratchPath "emptyval")

-- ----------------------------------------------------------------
-- A single-entry database, and an empty one.
-- ----------------------------------------------------------------
private def singleEntryDatabase (h : Harness) : IO Unit := do
  match ← openFresh h "single" with
  | none => return
  | some db =>
    let all ← scanAll h db
    check h all.isEmpty "boundary: empty scan"
    match ← beginParts h db "boundary: begin empty range" with
    | none => return
    | some tx =>
      let tx := Tx.ofParts db.txDb tx
      match ← tx.scanRange (bytesOf "a") (bytesOf "z") with
      | .ok entries => check h entries.isEmpty "boundary: empty range"
      | .error _ => check h false "boundary: empty range"
      expectOk h (← tx.commit) "boundary: commit empty"
    commitPut h db (bytesOf "only") (bytesOf "one")
    checkDbShutdown h db
  match ← reopen h "single" with
  | none => return
  | some db =>
    let all ← scanAll h db
    checkEq h all.size 1 "boundary: one entry"
    match findValue all (bytesOf "only") with
    | some v => checkBytes h v (bytesOf "one") "boundary: only value"
    | none => check h false "boundary: only value"
    match ← beginParts h db "boundary: begin ranges" with
    | none => return
    | some tx =>
      let tx := Tx.ofParts db.txDb tx
      -- Ranges that just miss the entry on either side.
      match ← tx.scanRange ByteArray.empty (bytesOf "only") with
      | .ok es => check h es.isEmpty "boundary: range before"
      | .error _ => check h false "boundary: range before"
      match ← tx.scanRange (bytesOf "only") ByteArray.empty with
      | .ok es => checkEq h es.size 1 "boundary: range from only"
      | .error _ => check h false "boundary: range from only"
      match ← tx.scanRange (bytesOf "onlz") ByteArray.empty with
      | .ok es => check h es.isEmpty "boundary: range past"
      | .error _ => check h false "boundary: range past"
      expectOk h (← tx.delete_ (bytesOf "only")) "boundary: delete only"
      expectOk h (← tx.commit) "boundary: commit only"
    let all2 ← scanAll h db
    check h all2.isEmpty "boundary: empty again"
    checkDbShutdown h db
  match ← reopen h "single" with
  | none => return
  | some db =>
    match ← committedGet h db (bytesOf "only") with
    | some _ => check h false "boundary: only is NotFound"
    | none => check h true "boundary: only is NotFound"
    let all ← scanAll h db
    check h all.isEmpty "boundary: still empty"
    commitPut h db (bytesOf "again") (bytesOf "two")
    match ← committedGet h db (bytesOf "again") with
    | some v => checkBytes h v (bytesOf "two") "boundary: again value"
    | none => check h false "boundary: again value"
    checkDbShutdown h db
  cleanup (← scratchPath "single")

-- ----------------------------------------------------------------
-- Multi-level growth through the public API: 6,000 entries.
-- ----------------------------------------------------------------
private def threeLevelGrowthViaApi (h : Harness) : IO Unit := do
  let keyOf := fun i => bytesOf ("k" ++ padTo 5 (toString i))
  let mut model : Array (ByteArray × ByteArray) := #[]
  match ← openFresh h "growth" with
  | none => return
  | some db =>
    let mut base := 0
    while base < 6000 do
      match ← beginParts h db "boundary: begin batch" with
      | none => return
      | some tx =>
        let tx := Tx.ofParts db.txDb tx
        for i in [base:base + 200] do
          let value := patternValue 200 i
          expectOk h (← tx.put (keyOf i) value) "boundary: batch put"
          model := model.push (keyOf i, value)
        expectOk h (← tx.commit) "boundary: batch commit"
      base := base + 200
    let all ← scanAll h db
    checkScanEq h all model "boundary: growth scan"
    checkDbShutdown h db
  match ← reopen h "growth" with
  | none => return
  | some db =>
    let all ← scanAll h db
    checkScanEq h all model "boundary: growth scan after reopen"
    let mut i := 0
    while i < 6000 do
      match ← committedGet h db (keyOf i) with
      | some v =>
        checkBytes h v (patternValue 200 i) s!"boundary: spot {i}"
      | none => check h false s!"boundary: spot {i}"
      i := i + 499
    match ← beginParts h db "boundary: begin range" with
    | none => return
    | some tx =>
      let tx := Tx.ofParts db.txDb tx
      match ← tx.scanRange (bytesOf "k01000") (bytesOf "k02000") with
      | .ok range =>
        checkEq h range.size 1000 "boundary: range size"
        if range.size == 1000 then
          checkBytes h range[0]!.key (bytesOf "k01000")
            "boundary: range first"
          checkBytes h range[999]!.key (bytesOf "k01999")
            "boundary: range last"
      | .error _ => check h false "boundary: range size"
      expectOk h (← tx.commit) "boundary: commit range"
    checkDbShutdown h db
  cleanup (← scratchPath "growth")

-- ----------------------------------------------------------------
-- Scan edge cases (07 section 2, decision D6).
-- ----------------------------------------------------------------
private def scanEdgeCases (h : Harness) : IO Unit := do
  match ← openFresh h "scanedge" with
  | none => return
  | some db =>
    for key in ["a1", "a2", "b1", "b2", "c1"] do
      commitPut h db (bytesOf key) (bytesOf ("v-" ++ key))
    match ← beginParts h db "boundary: begin scan edge" with
    | none => return
    | some tx =>
      let tx := Tx.ofParts db.txDb tx
      let scan := fun (start finish : String) => do
        match ← tx.scanRange (bytesOf start) (bytesOf finish) with
        | .ok entries =>
          check h true "boundary: scan ok"
          return entries.map (·.key)
        | .error _ =>
          check h false "boundary: scan ok"
          return #[]
      let keys := fun ss : List String => ss.map bytesOf |>.toArray
      check h ((← scan "" "") == keys ["a1", "a2", "b1", "b2", "c1"])
        "boundary: scan all"
      check h (← scan "a2" "a2").isEmpty "boundary: start == end at key"
      check h (← scan "b1" "b1").isEmpty "boundary: start == end b1"
      check h (← scan "c1" "a1").isEmpty "boundary: start > end"
      check h (← scan "" "a1").isEmpty "boundary: end == first key"
      check h ((← scan "" "a2") == keys ["a1"])
        "boundary: end exclusive"
      check h ((← scan "a2" "") == keys ["a2", "b1", "b2", "c1"])
        "boundary: from a2"
      check h ((← scan "c1" "") == keys ["c1"])
        "boundary: start == last"
      check h (← scan "c2" "").isEmpty "boundary: start past last"
      check h ((← scan "a" "a2") == keys ["a1"])
        "boundary: start a prefix"
      check h ((← scan "a1x" "b1") == keys ["a2"])
        "boundary: start between keys"
      check h (← scan "b" "b1").isEmpty "boundary: end key start prefix"
      check h (← scan "0" "a1").isEmpty "boundary: range before all"
      expectOk h (← tx.commit) "boundary: commit scan edge"
    checkDbShutdown h db
  cleanup (← scratchPath "scanedge")

def run (h : Harness) : IO Unit := do
  maxKeyAndGuaranteedValue h
  perOperationCeiling h
  emptyValuePersists h
  singleEntryDatabase h
  threeLevelGrowthViaApi h
  scanEdgeCases h

end Test.BoundaryTest
