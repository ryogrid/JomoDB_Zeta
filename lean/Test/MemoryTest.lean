/-
Port of `tests/memory_test.cpp`: the transaction memory
limit and spill machinery (design-mvcc/07) — the budget
tracker and DbInner's charged-bytes counter, spill staging
of oversized values, the contagion rule, cross-transaction
budget pressure, abort discarding spilled entries, open-time
cleanup of leftovers, limit 0 disabling the mechanism, huge
keys staging as key-only records, and the damaged-record
sanity check. Check-for-check correspondence with the C++
file.

Adaptations:
- Handles are assembled from `Tx.BeginParts` with
  `Tx.ofParts db.txDb parts`.
- The budget scenario's RAII charges map to explicit
  `MemoryBudget.charge` / `discharge` pairs with the same
  amounts (the port's `MemoryCharge` is a plain value, not
  an RAII guard); clearing a staged-write set in the C++ is
  discharging its charges here. The DbInner counter is the
  budget's `chargedBytes`, and the C++ three-argument
  `DbInner::create(base, Options{}, loaded)` is the port's
  `DbInner.create` with the same `LoadedConfig`.
- Config files are written through the port's `File` layer
  (the C++ `std::ofstream`), at `base ++ ".conf"` as in the
  C++ test's own cleanup list.
- The leftover-spill scenario drops the port's `SpillFile`
  value after appending (the C++ destroys the object); the
  file remains on disk either way.
- The header-corruption scenario flips the byte through the
  port's `File` positioned I/O (the C++ `std::fstream`).
-/
import JomoDB.Api
import JomoDB.Config
import JomoDB.File
import JomoDB.Page
import JomoDB.Spill
import JomoDB.Tree
import JomoDB.OverflowChain
import JomoDB.Db
import JomoDB.Open
import Test.Harness

namespace Test.MemoryTest

open JomoDB

private def scratchPath (name : String) : IO String :=
  Test.scratchPath "memory" name

private def cleanup (base : String) : IO Unit := do
  removeDbFiles base
  removeQuiet (base ++ ".conf")
  removeQuiet (base ++ ".log")

/-- The C++ `pattern(n, seed)`: byte i is
(i*31 + seed*17 + (i>>8)) & 0xFF. -/
private def pattern (n seed : Nat) : ByteArray :=
  ByteArray.mk ((List.range n).map
    (fun i => ((i * 31 + seed * 17 + (i >>> 8)) &&& 0xFF).toUInt8)).toArray

private def spillPath (base : String) (tx : TxId) : String :=
  base ++ ".spill." ++ toString tx

private def expectOk (h : Harness) (r : Except ErrorState α)
    (msg : String) : IO Unit :=
  check h r.isOk msg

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

private def writeTextFile (h : Harness) (path text : String) :
    IO Unit := do
  match ← File.open path (oRdWr ||| oCreat ||| oTrunc) with
  | .error _ => check h false s!"memory: write {path}"
  | .ok f =>
    match ← f.writeAt 0 (bytesOf text) with
    | .ok () => check h true "memory: written"
    | .error _ => check h false "memory: written"
    f.close

/-- Writes a config file naming only the memory limit and
returns the Options that load it explicitly (the C++
`options_with_limit`). -/
private def optionsWithLimit (h : Harness) (base : String)
    (limit : UInt64) : IO Options := do
  let conf := base ++ ".conf"
  writeTextFile h conf
    ("memory.transaction_limit_bytes = " ++ toString limit ++ "\n")
  return { config_path := conf }

/-- Opens a fresh database at `base` (the caller cleans up
BEFORE building the Options, as in the C++). -/
private def createDb (h : Harness) (base : String)
    (options : Options) : IO (Option Db) := do
  match ← Db.openWithOptions base options with
  | .ok db => check h true "memory: create db"; return some db
  | .error _ => check h false "memory: create db"; return none

private def beginParts (h : Harness) (db : Db) :
    IO (Option Tx.BeginParts) := do
  match ← db.begin with
  | .ok parts => check h true "memory: begin"; return some parts
  | .error _ => check h false "memory: begin"; return none

private def getBytes (h : Harness) (tx : Tx) (key : ByteArray) :
    IO (Option ByteArray) := do
  match ← tx.get key with
  | .ok v => return some v
  | .error e =>
    checkEq h e.error Error.notFound "memory: get error is NotFound"
    return none

private def committedGet (h : Harness) (db : Db)
    (key : ByteArray) : IO (Option ByteArray) := do
  match ← beginParts h db with
  | none => return none
  | some parts =>
    let tx := Tx.ofParts db.txDb parts
    let out ← getBytes h tx key
    expectOk h (← tx.commit) "memory: commit get"
    return out

private def checkDbShutdown (h : Harness) (db : Db) : IO Unit := do
  expectOk h (← db.shutdown) "memory: shutdown"

/-- The budget tracker and the DbInner counter (07 sections
2–3): charges sum, try_charge respects the limit, releases
return the bytes. -/
private def budgetTrackerAndCounter (h : Harness) : IO Unit := do
  let base ← scratchPath "budget"
  cleanup base
  let loaded : LoadedConfig :=
    { config := { Config.defaults with
        memory_transaction_limit_bytes := 4096 }
      source := "" }
  match ← DbInner.create base loaded with
  | .error _ => check h false "memory: budget create"
  | .ok db =>
    check h true "memory: budget create"
    let budget := db.budget
    checkEq h (← budget.chargedBytes) 0 "memory: counter starts at 0"
    checkEq h budget.limit 4096 "memory: limit is 4096"
    -- Two fake transactions' staged state, charged the way
    -- TxState holds it: a bookkeeping charge and entry
    -- charges.
    let aBook ← budget.charge 512
    let entryADesc ← budget.charge 128
    let entryAValue ← budget.charge 1000
    let bBook ← budget.charge 512
    checkEq h (← budget.chargedBytes) (512 + 128 + 1000 + 512)
      "memory: charges sum"
    -- try_charge admits what fits and refuses what does
    -- not — without blocking and without failing anything.
    let admitted ← budget.tryCharge 1000
    check h admitted.isSome "memory: try_charge admits"
    checkEq h (← budget.chargedBytes) 3152 "memory: counter 3152"
    let refused ← budget.tryCharge 1000
    check h refused.isNone "memory: try_charge refuses"
    match admitted with
    | some c => let _ ← budget.discharge c
    | none => pure ()
    checkEq h (← budget.chargedBytes) 2152 "memory: counter 2152"
    -- Clearing a staged write set releases its charges (the
    -- terminal-transition mechanism of 07 section 3.2).
    let _ ← budget.discharge entryADesc
    let _ ← budget.discharge entryAValue
    let _ ← budget.discharge aBook
    let _ ← budget.discharge bBook
    checkEq h (← budget.chargedBytes) 0 "memory: counter drained"
    expectOk h (← db.shutdown) "memory: budget shutdown"
  cleanup base

/-- One oversized value under a small limit (07 sections
5–7): spill-staged at Put, invisible to others, own reads
served from the spill file, chain created at commit. -/
private def singleSpillRoundTrip (h : Harness) : IO Unit := do
  let base ← scratchPath "single"
  cleanup base
  let options ← optionsWithLimit h base 3000000
  match ← createDb h base options with
  | none => return
  | some db =>
    let big := pattern 4000000 3
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put (bytesOf "big") big) "memory: put big"
      -- The value could not be charged (4 MB > 3 MB limit),
      -- so it spill-staged: the file exists and the entry is
      -- unapplied.
      check h (← pathExists (spillPath base 1))
        "memory: spill file exists"
      let got ← getBytes h tx (bytesOf "big")
      check h (got == some big) "memory: own read from spill"
      -- Another transaction's snapshot does not see the
      -- unapplied entry at all.
      match ← beginParts h db with
      | none => return
      | some op =>
        let other := Tx.ofParts db.txDb op
        expectErr h (← other.get (bytesOf "big")) .notFound
          "memory: unapplied invisible"
        expectOk h (← other.commit) "memory: other commit"
      expectOk h (← tx.commit) "memory: commit big"
      -- The terminal transition unlinked the spill file.
      check h (!(← pathExists (spillPath base 1)))
        "memory: spill file unlinked"
    let got ← committedGet h db (bytesOf "big")
    check h (got == some big) "memory: committed big"
    checkDbShutdown h db
  -- The committed value lives in an overflow chain (created
  -- at commit, 06 section 3.3): verified in a fresh session.
  match ← DbInner.openExistingWithOptions base {} with
  | .error _ => check h false "memory: chain inspect open"
  | .ok inner =>
    check h true "memory: chain inspect open"
    let tree := Tree.new inner.treeDb
    let out ← IO.mkRef #[]
    match ← tree.visitChain (bytesOf "big") fun c => out.set c with
    | .ok () => check h true "memory: visit chain"
    | .error _ => check h false "memory: visit chain"
    let chain ← out.get
    checkEq h chain.size 1 "memory: chain has one version"
    if chain.size == 1 then
      check h (chain[0]!.valueChainHead != 0)
        "memory: value in a chain"
      checkEq h chain[0]!.valueLength 4000000
        "memory: chain value length"
    expectOk h (← inner.shutdown) "memory: inspect shutdown"
  cleanup base

/-- Contagion and operation order (07 sections 4, 5.3,
7.2): after a spilled entry, later entries for the same key
defer too — even a small one — and all apply at commit in
order. Scan and delete resolve the latest staged entry. -/
private def contagionAndOrder (h : Harness) : IO Unit := do
  let base ← scratchPath "contagion"
  cleanup base
  let options ← optionsWithLimit h base 3000000
  match ← createDb h base options with
  | none => return
  | some db =>
    let v1 := pattern 4000000 5
    let v3 := pattern 4000000 9
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put (bytesOf "k") v1)
        "memory: put v1"        -- spills, defers
      expectOk h (← tx.put (bytesOf "k") (bytesOf "small-v2"))
        "memory: put small-v2"  -- defers (contagion)
      let got ← getBytes h tx (bytesOf "k")
      check h (got == some (bytesOf "small-v2"))
        "memory: reads small-v2"
      expectOk h (← tx.put (bytesOf "k") v3)
        "memory: put v3"        -- spills, defers
      let got ← getBytes h tx (bytesOf "k")
      check h (got == some v3) "memory: reads v3"
      -- The scan overlay resolves the same latest entry.
      match ← tx.scanRange ByteArray.empty ByteArray.empty with
      | .error _ => check h false "memory: contagion scan"
      | .ok entries =>
        checkEq h entries.size 1 "memory: scan one entry"
        if entries.size == 1 then
          checkBytes h entries[0]!.key (bytesOf "k") "memory: scan key"
          check h (entries[0]!.value == v3) "memory: scan value v3"
      -- A deferred delete hides the key for own reads...
      expectOk h (← tx.delete_ (bytesOf "k")) "memory: deferred delete"
      expectErr h (← tx.get (bytesOf "k")) .notFound
        "memory: deleted hides"
      -- ...and rolling back discards everything, unlinking
      -- the spill file (07 section 7.4).
      expectOk h (← tx.rollback) "memory: contagion rollback"
      check h (!(← pathExists (spillPath base 1)))
        "memory: rollback unlinks spill"
    let got ← committedGet h db (bytesOf "k")
    check h (got == none) "memory: nothing committed"
    -- The same sequence, committed: the final value is the
    -- last write, byte-identical (the entries applied in
    -- operation order at commit).
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put (bytesOf "k") v1) "memory: put v1 again"
      expectOk h (← tx.put (bytesOf "k") (bytesOf "small-v2"))
        "memory: put small-v2 again"
      expectOk h (← tx.put (bytesOf "k") v3) "memory: put v3 again"
      expectOk h (← tx.commit) "memory: contagion commit"
    let got ← committedGet h db (bytesOf "k")
    check h (got == some v3) "memory: committed v3"
    checkDbShutdown h db
  cleanup base

/-- The budget is a sum over ALL live transactions (07
section 3): a payload retained by one transaction's deferred
entry pressures another transaction into spilling. -/
private def crossTransactionPressure (h : Harness) :
    IO Unit := do
  let base ← scratchPath "pressure"
  cleanup base
  let options ← optionsWithLimit h base 3000000
  match ← createDb h base options with
  | none => return
  | some db =>
    let big := pattern 4000000 11
    let twoMb := pattern 2000000 13
    match ← beginParts h db with
    | none => return
    | some pa =>
      let txA := Tx.ofParts db.txDb pa
      -- A's first write spills and defers; its second write
      -- to the same key defers by contagion and its 2 MB
      -- payload stays memory-resident — charged against the
      -- budget for as long as A is live.
      expectOk h (← txA.put (bytesOf "shared") big) "memory: A put big"
      expectOk h (← txA.put (bytesOf "shared") twoMb) "memory: A put 2mb"
      match ← beginParts h db with
      | none => return
      | some pb =>
        let txB := Tx.ofParts db.txDb pb
        -- B's own 2 MB value would fit the 3 MB limit alone,
        -- but A's retained 2 MB leaves no room: B spills too.
        expectOk h (← txB.put (bytesOf "other") twoMb) "memory: B put 2mb"
        check h (← pathExists (spillPath base 2))
          "memory: B spilled under pressure"
        let got ← getBytes h txB (bytesOf "other")
        check h (got == some twoMb) "memory: B reads its value"
        expectOk h (← txB.commit) "memory: B commit"
        check h (!(← pathExists (spillPath base 2)))
          "memory: B spill unlinked"
      expectOk h (← txA.commit) "memory: A commit"
    let got ← committedGet h db (bytesOf "shared")
    check h (got == some twoMb) "memory: shared is 2mb"
    let got ← committedGet h db (bytesOf "other")
    check h (got == some twoMb) "memory: other is 2mb"
    checkDbShutdown h db
  cleanup base

/-- Abort of a spilled transaction (07 section 7.4) and the
update-of-spilled-entry path. -/
private def abortDiscardsSpilled (h : Harness) : IO Unit := do
  let base ← scratchPath "abort"
  cleanup base
  let options ← optionsWithLimit h base 1000000
  match ← createDb h base options with
  | none => return
  | some db =>
    let big := pattern 2000000 17
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put (bytesOf "doomed") big) "memory: put doomed"
      check h (← pathExists (spillPath base 1))
        "memory: doomed spill exists"
      expectOk h (← tx.rollback) "memory: doomed rollback"
      check h (!(← pathExists (spillPath base 1)))
        "memory: doomed spill unlinked"
    let got ← committedGet h db (bytesOf "doomed")
    check h (got == none) "memory: doomed absent"
    -- Update a spilled entry, then delete it, in one
    -- transaction; commit leaves the key absent.
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put (bytesOf "temp") big) "memory: put temp"
      let big2 := pattern 2000000 19
      expectOk h (← tx.put (bytesOf "temp") big2) "memory: put temp 2"
      let got ← getBytes h tx (bytesOf "temp")
      check h (got == some big2) "memory: temp reads big2"
      expectOk h (← tx.delete_ (bytesOf "temp")) "memory: delete temp"
      expectOk h (← tx.commit) "memory: temp commit"
    let got ← committedGet h db (bytesOf "temp")
    check h (got == none) "memory: temp absent"
    checkDbShutdown h db
  cleanup base

/-- Open-time cleanup (07 section 8): a header-valid leftover
is unlinked by the next open; a foreign file with a
spill-like name but a bad header is left alone. -/
private def openTimeCleanup (h : Harness) : IO Unit := do
  let base ← scratchPath "cleanup"
  cleanup base
  let options ← optionsWithLimit h base 1000000
  match ← createDb h base options with
  | none => return
  | some db => checkDbShutdown h db
  -- A leftover written by the library's own spill component
  -- (as a crash would leave it: the creating object is gone,
  -- the file remains).
  match ← SpillFile.create base 4242 with
  | .error _ => check h false "memory: leftover create"
  | .ok sf =>
    check h true "memory: leftover create"
    match ← sf.appendPut (bytesOf "leftover-key") (pattern 100 23) with
    | .ok _ => check h true "memory: leftover append"
    | .error _ => check h false "memory: leftover append"
  check h (← pathExists (spillPath base 4242))
    "memory: leftover present"
  -- A foreign file: right name shape, wrong magic.
  let foreign := spillPath base 777
  writeTextFile h foreign "NOT A SPILL FILE AT ALL........"
  check h (← pathExists foreign) "memory: foreign present"
  -- Reopen WITHOUT the test cleanup: the open itself is
  -- what must remove the leftover (07 section 8).
  match ← Db.openWithOptions base {} with
  | .error _ => check h false "memory: cleanup reopen"
  | .ok db =>
    check h true "memory: cleanup reopen"
    check h (!(← pathExists (spillPath base 4242)))
      "memory: leftover removed by open"
    check h (← pathExists foreign) "memory: foreign untouched"
    checkDbShutdown h db
  cleanup base

/-- Limit 0 disables the mechanism (07 section 9.1): no
spill files ever, staging behaves as the pre-enhancement
library. -/
private def limitDisabled (h : Harness) : IO Unit := do
  let base ← scratchPath "disabled"
  cleanup base
  let options ← optionsWithLimit h base 0
  match ← createDb h base options with
  | none => return
  | some db =>
    let big := pattern 2000000 29
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put (bytesOf "big") big) "memory: disabled put"
      check h (!(← pathExists (spillPath base 1)))
        "memory: no spill when disabled"
      let got ← getBytes h tx (bytesOf "big")
      check h (got == some big) "memory: disabled reads big"
      expectOk h (← tx.commit) "memory: disabled commit"
    let got ← committedGet h db (bytesOf "big")
    check h (got == some big) "memory: disabled committed big"
    checkDbShutdown h db
  cleanup base

/-- Keys at or above the spill granularity (07 sections
5-6): the key itself spill-stages as a key-only record, and
the staged-key operations stream it from the spill file. -/
private def hugeKeySpillStaging (h : Harness) : IO Unit := do
  let base ← scratchPath "hugekey"
  cleanup base
  match ← createDb h base {} with
  | none => return
  | some db =>
    let keyA := filled 1048589 'a'.toNat.toUInt8
    let keyB := filled 1048589 'b'.toNat.toUInt8  -- same length as a
    let keyC := filled 1049113 'c'.toNat.toUInt8  -- different length
    let va := bytesOf "va"
    let va2 := bytesOf "vA"
    let vb := bytesOf "vb"
    let vc := bytesOf "vc"
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put keyA va) "memory: put key_a"
      expectOk h (← tx.put keyB vb) "memory: put key_b"
      expectOk h (← tx.put keyC vc) "memory: put key_c"
      -- All three keys spill-staged (key-only records).
      check h (← pathExists (spillPath base 1))
        "memory: keys spill-staged"
      -- Own reads stream the staged keys from the spill
      -- file.
      let got ← getBytes h tx keyA
      check h (got == some va) "memory: reads key_a"
      let got ← getBytes h tx keyB
      check h (got == some vb) "memory: reads key_b"
      -- A bounded scan orders the spilled keys against its
      -- bounds by streaming comparison: only key_a falls in
      -- ["a", "b").
      match ← tx.scanRange (bytesOf "a") (bytesOf "b") with
      | .error _ => check h false "memory: ranged scan"
      | .ok ranged =>
        checkEq h ranged.size 1 "memory: ranged scan one"
        if ranged.size == 1 then
          checkEq h ranged[0]!.key.size keyA.size
            "memory: ranged key is key_a"
          checkBytes h ranged[0]!.value va "memory: ranged value va"
      -- A second put to key_a: the scan overlay compares
      -- the staged entries pairwise (both keys spilled,
      -- equal and unequal), and the newest entry wins.
      expectOk h (← tx.put keyA va2) "memory: put key_a again"
      let got ← getBytes h tx keyA
      check h (got == some va2) "memory: reads va2"
      match ← tx.scanRange ByteArray.empty ByteArray.empty with
      | .error _ => check h false "memory: full scan"
      | .ok all =>
        checkEq h all.size 3 "memory: full scan three"
        for entry in all do
          if entry.key.size == keyA.size &&
              entry.key[0]! == 'a'.toNat.toUInt8 then
            checkBytes h entry.value va2 "memory: scan entry is va2"
      expectOk h (← tx.commit) "memory: hugekey commit"
    check h (!(← pathExists (spillPath base 1)))
      "memory: hugekey spill unlinked"
    let got ← committedGet h db keyA
    check h (got == some va2) "memory: committed va2"
    let got ← committedGet h db keyB
    check h (got == some vb) "memory: committed vb"
    let got ← committedGet h db keyC
    check h (got == some vc) "memory: committed vc"
    checkDbShutdown h db
  cleanup base

/-- A delete_ of an oversized key spill-stages its key-only
record too (07 section 5.2): the staged delete is found by
streaming comparison, and the key is gone after commit. -/
private def hugeKeyDeleteSpill (h : Harness) : IO Unit := do
  let base ← scratchPath "hugedel"
  cleanup base
  match ← createDb h base {} with
  | none => return
  | some db =>
    let keyD := filled 1048600 'd'.toNat.toUInt8
    let vd := bytesOf "vd"
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put keyD vd) "memory: put key_d"
      expectOk h (← tx.commit) "memory: commit key_d"
    let got ← committedGet h db keyD
    check h (got == some vd) "memory: key_d committed"
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.delete_ keyD) "memory: delete key_d"
      -- TxIds so far: 1 = the seed put, 2 = the
      -- verification read above, 3 = this delete.
      check h (← pathExists (spillPath base 3))
        "memory: delete spill-staged"
      let got ← getBytes h tx keyD
      check h (got == none) "memory: deleted key_d hidden"
      expectOk h (← tx.commit) "memory: delete commit"
    let got ← committedGet h db keyD
    check h (got == none) "memory: key_d gone"
    checkDbShutdown h db
  cleanup base

/-- Key and value both at the granularity, under a limit
too small to admit the value: one Put-payload record serves
both references (07 section 6.3), and commit's deferred
application reads both back whole. -/
private def keyAndValueBothSpill (h : Harness) : IO Unit := do
  let base ← scratchPath "bothspill"
  cleanup base
  let options ← optionsWithLimit h base 1024
  match ← createDb h base options with
  | none => return
  | some db =>
    let keyE := filled 1048590 'e'.toNat.toUInt8
    let big := pattern 1048576 77
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put keyE big) "memory: put both-spill"
      check h (← pathExists (spillPath base 1))
        "memory: both-spill file exists"
      let got ← getBytes h tx keyE
      check h (got == some big) "memory: both-spill reads big"
      expectOk h (← tx.commit) "memory: both-spill commit"
    let got ← committedGet h db keyE
    check h (got == some big) "memory: both-spill committed"
    checkDbShutdown h db
  cleanup base

/-- A spill record damaged under the transaction (07
section 6.3's sanity check): the next staged read reports
an I/O failure — never database corruption — and the
transaction rolls back, unlinking the file. -/
private def corruptSpillRecordHeader (h : Harness) :
    IO Unit := do
  let base ← scratchPath "corruptspill"
  cleanup base
  match ← createDb h base {} with
  | none => return
  | some db =>
    let keyF := filled 1048591 'f'.toNat.toUInt8
    let vf := bytesOf "vf"
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put keyF vf) "memory: put key_f"
      let spill := spillPath base 1
      check h (← pathExists spill) "memory: corrupt spill exists"
      -- The first record starts right after the 24-byte
      -- file header; its first field is the key length.
      -- Flip its low byte: the reference no longer
      -- describes the record it lands on.
      match ← File.open spill (oRdWr) with
      | .error _ => check h false "memory: open spill for flip"
      | .ok f =>
        check h true "memory: open spill for flip"
        match ← f.readAt 24 1 with
        | .error _ => check h false "memory: read spill byte"
        | .ok bytes =>
          check h true "memory: read spill byte"
          if bytes.size == 1 then
            let flipped : ByteArray := ⟨#[bytes[0]! ^^^ 0xFF]⟩
            expectOk h (← f.writeAt 24 flipped) "memory: flip spill byte"
        f.close
      expectErr h (← tx.get keyF) .io "memory: damaged read is Io"
      -- The I/O error already terminated the transaction
      -- (07 section 9.2): a rollback now reports
      -- TxNotActive, and the terminal transition unlinked
      -- the spill file.
      expectErr h (← tx.rollback) .txNotActive
        "memory: rollback after Io is TxNotActive"
      check h (!(← pathExists spill)) "memory: corrupt spill unlinked"
    checkDbShutdown h db
  cleanup base

def run (h : Harness) : IO Unit := do
  budgetTrackerAndCounter h
  singleSpillRoundTrip h
  contagionAndOrder h
  crossTransactionPressure h
  abortDiscardsSpilled h
  openTimeCleanup h
  limitDisabled h
  hugeKeySpillStaging h
  hugeKeyDeleteSpill h
  keyAndValueBothSpill h
  corruptSpillRecordHeader h

end Test.MemoryTest
