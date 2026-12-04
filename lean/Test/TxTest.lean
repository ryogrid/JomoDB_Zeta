/-
Port of `tests/tx_test.cpp`: the public transaction API —
the operation protocol, MVCC snapshot visibility between
interleaved transactions on one thread (design-mvcc/01),
waiting-lock write conflicts, write skew, forced aborts,
runtime rollback, and the TxNotActive / validation-error
contract. Check-for-check correspondence with the C++ file.

Adaptations:
- Transaction handles are assembled from `Tx.BeginParts`
  with `Tx.ofParts db.txDb parts` (the handle is `Type 1`;
  see the port's Tx module), where the C++ moves `Tx` values.
- The C++ destructor-rollback scenario ends the transaction
  through `Tx.destroy`, the port's destructor counterpart.
- Config files are written through the port's `File` layer;
  the WAL-size probes use the harness's `fileSizeOrZero`.
- The WAL-poison scenario uses the shim's
  `capFileSize`/`restoreFileSize` (RLIMIT_FSIZE with SIGXFSZ
  ignored), the same mechanism as the C++ test's
  getrlimit/setrlimit + signal dance.
-/
import JomoDB.Api
import JomoDB.Config
import JomoDB.File
import JomoDB.Page
import JomoDB.Db
import JomoDB.Open
import Test.Harness

namespace Test.TxTest

open JomoDB

private def scratchPath (name : String) : IO String :=
  Test.scratchPath "tx" name

private def cleanup (base : String) : IO Unit := removeDbFiles base

/-- Asserts a `Result` failed with exactly this error (the
C++ `CHECK_ERR`). -/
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

private def expectOk (h : Harness) (r : Except ErrorState α)
    (msg : String) : IO Unit :=
  check h r.isOk msg

private def writeTextFile (h : Harness) (path text : String) :
    IO Unit := do
  match ← File.open path (oRdWr ||| oCreat ||| oTrunc) with
  | .error _ => check h false s!"tx: write {path}"
  | .ok f =>
    check h true s!"tx: write {path}"
    match ← f.writeAt 0 (bytesOf text) with
    | .ok () => check h true "tx: written"
    | .error _ => check h false "tx: written"
    f.close

/-- Begins a transaction (checks success); the caller
assembles the handle with `Tx.ofParts db.txDb parts`. -/
private def beginParts (h : Harness) (db : Db) :
    IO (Option Tx.BeginParts) := do
  match ← db.begin with
  | .ok parts => check h true "tx: begin"; return some parts
  | .error _ => check h false "tx: begin"; return none

/-- `get` as an optional value: none = NotFound; any other
error is checked here (the C++ `get_opt`). -/
private def getOpt (h : Harness) (tx : Tx) (key : ByteArray) :
    IO (Option ByteArray) := do
  match ← tx.get key with
  | .ok v => return some v
  | .error e =>
    checkEq h e.error Error.notFound "tx: get error is NotFound"
    return none

private def checkGet (h : Harness) (tx : Tx) (key : ByteArray)
    (expected : Option String) (msg : String) : IO Unit := do
  let got ← getOpt h tx key
  check h (got == expected.map bytesOf) msg

private def openFresh (h : Harness) (name : String)
    (options : Options := Options.defaults) : IO (Option Db) := do
  let base ← scratchPath name
  cleanup base
  match ← Db.openWithOptions base options with
  | .ok db => check h true "tx: open fresh"; return some db
  | .error _ => check h false "tx: open fresh"; return none

/-- Opens a fresh Db whose lock-wait timeout is short
(100 ms), so a single-threaded write-write conflict resolves
by timeout instead of waiting out the 5 s default. -/
private def openFreshShortLockTimeout (h : Harness)
    (name : String) : IO (Option Db) := do
  let base ← scratchPath name
  cleanup base
  let conf := base ++ "-test.conf"
  writeTextFile h conf "tx.lock_wait_timeout_ms = 100\n"
  match ← Db.openWithOptions base { config_path := conf } with
  | .ok db => check h true "tx: open short-timeout"; return some db
  | .error _ => check h false "tx: open short-timeout"; return none

/-- Opens a fresh Db with the given config file contents. -/
private def openFreshWithConfig (h : Harness) (name : String)
    (contents : String) : IO (Option Db) := do
  let base ← scratchPath name
  cleanup base
  let conf := base ++ "-test.conf"
  writeTextFile h conf contents
  match ← Db.openWithOptions base { config_path := conf } with
  | .ok db => check h true "tx: open with config"; return some db
  | .error _ => check h false "tx: open with config"; return none

private def commitKv (h : Harness) (db : Db) (key value : String) :
    IO Unit := do
  match ← beginParts h db with
  | none => return
  | some parts =>
    let tx := Tx.ofParts db.txDb parts
    expectOk h (← tx.put (bytesOf key) (bytesOf value)) "tx: put kv"
    expectOk h (← tx.commit) "tx: commit kv"

private def committedGet (h : Harness) (db : Db) (key : String) :
    IO (Option String) := do
  match ← beginParts h db with
  | none => return none
  | some parts =>
    let tx := Tx.ofParts db.txDb parts
    let out ← getOpt h tx (bytesOf key)
    expectOk h (← tx.commit) "tx: commit get"
    return out.map stringOf

private def checkCommitted (h : Harness) (db : Db) (key : String)
    (expected : Option String) (msg : String) : IO Unit := do
  let got ← committedGet h db key
  check h (got == expected) msg

private def checkDbShutdown (h : Harness) (db : Db) : IO Unit := do
  expectOk h (← db.shutdown) "tx: shutdown"

private def walFileSize (base : String) : IO UInt64 :=
  fileSizeOrZero (base ++ ".wal.0000000001")

private def basicCommitAndReopen (h : Harness) : IO Unit := do
  let base ← scratchPath "basic"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "tx-basic: open"
  | .ok db =>
    check h true "tx-basic: open"
    commitKv h db "apple" "red"
    commitKv h db "banana" "yellow"
    checkCommitted h db "apple" (some "red") "tx-basic: apple"
    checkCommitted h db "missing" none "tx-basic: missing"
    checkDbShutdown h db
  match ← Db.open base with
  | .error _ => check h false "tx-basic: reopen"
  | .ok db =>
    check h true "tx-basic: reopen"
    checkCommitted h db "apple" (some "red") "tx-basic: apple 2"
    checkCommitted h db "banana" (some "yellow") "tx-basic: banana 2"
    checkDbShutdown h db
  cleanup base

private def ownWritesVisibleAndEmptyValue (h : Harness) :
    IO Unit := do
  match ← openFresh h "ownwrites" with
  | none => return
  | some db =>
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put (bytesOf "k") (bytesOf "v1")) "tx-own: put v1"
      checkGet h tx (bytesOf "k") (some "v1") "tx-own: reads v1"
      expectOk h (← tx.put (bytesOf "k") (bytesOf "v2")) "tx-own: put v2"
      checkGet h tx (bytesOf "k") (some "v2") "tx-own: reads v2"
      -- An empty value is a real value, distinct from NotFound.
      expectOk h (← tx.put (bytesOf "empty") ByteArray.empty)
        "tx-own: put empty"
      match ← tx.get (bytesOf "empty") with
      | .ok v => check h v.isEmpty "tx-own: empty is a value"
      | .error _ => check h false "tx-own: empty is a value"
      expectOk h (← tx.commit) "tx-own: commit"
    checkDbShutdown h db

private def interleavedVisibility (h : Harness) : IO Unit := do
  match ← openFreshShortLockTimeout h "visibility" with
  | none => return
  | some db =>
    commitKv h db "shared" "base"
    -- No dirty reads, and repeatable reads (01 sections
    -- 5.1-5.2).
    match ← beginParts h db with
    | none => return
    | some wp =>
      let w := Tx.ofParts db.txDb wp
      match ← beginParts h db with
      | none => return
      | some rp =>
        let r := Tx.ofParts db.txDb rp
        expectOk h (← w.put (bytesOf "shared") (bytesOf "w"))
          "tx-vis: writer put"
        checkGet h r (bytesOf "shared") (some "base")
          "tx-vis: no dirty read"
        expectOk h (← w.commit) "tx-vis: writer commit"
        checkGet h r (bytesOf "shared") (some "base")
          "tx-vis: repeatable read"
        expectOk h (← r.commit) "tx-vis: reader commit"
    checkCommitted h db "shared" (some "w") "tx-vis: w stands"
    -- A reader never blocks or aborts a writer: reads take no
    -- locks (01 section 6).
    match ← beginParts h db with
    | none => return
    | some rp =>
      let r := Tx.ofParts db.txDb rp
      match ← beginParts h db with
      | none => return
      | some wp =>
        let w := Tx.ofParts db.txDb wp
        checkGet h r (bytesOf "shared") (some "w") "tx-vis: reader sees w"
        expectOk h (← w.put (bytesOf "shared") (bytesOf "x"))
          "tx-vis: writer put x"
        expectOk h (← w.commit) "tx-vis: writer commit x"
        expectOk h (← r.commit) "tx-vis: reader commit 2"
    -- Two readers coexist.
    match ← beginParts h db with
    | none => return
    | some p1 =>
      let r1 := Tx.ofParts db.txDb p1
      match ← beginParts h db with
      | none => return
      | some p2 =>
        let r2 := Tx.ofParts db.txDb p2
        checkGet h r1 (bytesOf "shared") (some "x") "tx-vis: r1 sees x"
        checkGet h r2 (bytesOf "shared") (some "x") "tx-vis: r2 sees x"
        expectOk h (← r1.commit) "tx-vis: r1 commit"
        expectOk h (← r2.commit) "tx-vis: r2 commit"
    -- Read-then-write in one transaction: the read took no
    -- lock.
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      checkGet h tx (bytesOf "shared") (some "x") "tx-vis: rw reads x"
      expectOk h (← tx.put (bytesOf "shared") (bytesOf "up"))
        "tx-vis: rw put"
      expectOk h (← tx.commit) "tx-vis: rw commit"
    -- ...and the same with a second reader present.
    match ← beginParts h db with
    | none => return
    | some p1 =>
      let r1 := Tx.ofParts db.txDb p1
      match ← beginParts h db with
      | none => return
      | some p2 =>
        let r2 := Tx.ofParts db.txDb p2
        checkGet h r1 (bytesOf "shared") (some "up") "tx-vis: r1 sees up"
        checkGet h r2 (bytesOf "shared") (some "up") "tx-vis: r2 sees up"
        expectOk h (← r1.put (bytesOf "shared") (bytesOf "rw"))
          "tx-vis: r1 put rw"
        expectOk h (← r1.commit) "tx-vis: r1 commit rw"
        expectOk h (← r2.commit) "tx-vis: r2 commit 2"
    -- Disjoint keys never conflict.
    match ← beginParts h db with
    | none => return
    | some pa =>
      let a := Tx.ofParts db.txDb pa
      match ← beginParts h db with
      | none => return
      | some pb =>
        let b := Tx.ofParts db.txDb pb
        expectOk h (← a.put (bytesOf "ka") (bytesOf "1")) "tx-vis: a put"
        expectOk h (← b.put (bytesOf "kb") (bytesOf "2")) "tx-vis: b put"
        expectOk h (← a.commit) "tx-vis: a commit"
        expectOk h (← b.commit) "tx-vis: b commit"
    -- Two writers on one key DO conflict — strict 2PL for
    -- writes. The second writer waits; with this Db's short
    -- configured timeout it aborts with TxAborted, and the
    -- first writer's value stands.
    match ← beginParts h db with
    | none => return
    | some p1 =>
      let w1 := Tx.ofParts db.txDb p1
      match ← beginParts h db with
      | none => return
      | some p2 =>
        let w2 := Tx.ofParts db.txDb p2
        expectOk h (← w1.put (bytesOf "shared") (bytesOf "first"))
          "tx-vis: w1 put"
        expectErr h (← w2.put (bytesOf "shared") (bytesOf "second"))
          .txAborted "tx-vis: w2 aborted"
        expectOk h (← w1.commit) "tx-vis: w1 commit"
    checkCommitted h db "shared" (some "first") "tx-vis: first stands"
    checkDbShutdown h db

private def forcedAbortRollsBackEarlierWrites (h : Harness) :
    IO Unit := do
  match ← openFreshShortLockTimeout h "forcedabort" with
  | none => return
  | some db =>
    commitKv h db "held" "by-other"
    -- tx_other holds an X lock on "held" (uncommitted write).
    match ← beginParts h db with
    | none => return
    | some op =>
      let other := Tx.ofParts db.txDb op
      expectOk h (← other.put (bytesOf "held") (bytesOf "other"))
        "tx-forced: other put"
      match ← beginParts h db with
      | none => return
      | some tp =>
        let tx := Tx.ofParts db.txDb tp
        expectOk h (← tx.put (bytesOf "fresh") (bytesOf "mine"))
          "tx-forced: tx put fresh"
        -- The conflicting operation aborts the whole
        -- transaction...
        expectErr h (← tx.put (bytesOf "held") (bytesOf "mine"))
          .txAborted "tx-forced: conflict aborts"
      -- ...including its earlier, successful write.
      checkCommitted h db "fresh" none "tx-forced: fresh rolled back"
      expectOk h (← other.rollback) "tx-forced: other rollback"
    checkCommitted h db "held" (some "by-other") "tx-forced: held stands"
    checkDbShutdown h db

/-- FCW on the deferred path (01 sections 5.2 and 6,
OD-F1): a put staged to the spill file applies only at
commit, so the conflict check runs then. The small
configured memory limit makes a spill-granularity value
stage deterministically (the fuzz campaign's trick). The
put itself succeeds; commit() returns TxAborted, and the
transaction's earlier immediate write is undone with the
rest. -/
private def fcwDeferredConflictAbortsCommit (h : Harness) :
    IO Unit := do
  match ← openFreshWithConfig h "fcwdeferred"
      "memory.transaction_limit_bytes = 4096\n" with
  | none => return
  | some db =>
    commitKv h db "k" "v0"
    match ← beginParts h db with
    | none => return
    | some tp =>
      let t := Tx.ofParts db.txDb tp
      commitKv h db "k" "u"  -- head committed after S(t)
      expectOk h (← t.put (bytesOf "other") (bytesOf "mine"))
        "tx-fcw: put other"
      expectOk h (← t.put (bytesOf "k")
        (filled 1100000 'x'.toUInt8)) "tx-fcw: put staged"
      expectErr h (← t.commit) .txAborted "tx-fcw: commit aborts"
      t.destroy
    checkCommitted h db "k" (some "u") "tx-fcw: k stands"
    checkCommitted h db "other" none "tx-fcw: other undone"
    checkDbShutdown h db

private def rollbackCorrectness (h : Harness) : IO Unit := do
  match ← openFresh h "rollback" with
  | none => return
  | some db =>
    commitKv h db "k" "v0"
    commitKv h db "gone" "here"
    -- Multiple writes to the same key in one transaction: the
    -- earliest before-image wins (v0, not v1 or v2).
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put (bytesOf "k") (bytesOf "v1")) "tx-rb: put v1"
      expectOk h (← tx.put (bytesOf "k") (bytesOf "v2")) "tx-rb: put v2"
      expectOk h (← tx.delete_ (bytesOf "k")) "tx-rb: delete k"
      expectOk h (← tx.put (bytesOf "k") (bytesOf "v3")) "tx-rb: put v3"
      expectOk h (← tx.rollback) "tx-rb: rollback"
    checkCommitted h db "k" (some "v0") "tx-rb: k is v0"
    -- Insert-then-rollback: the key is gone.
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put (bytesOf "new") (bytesOf "n")) "tx-rb: put new"
      expectOk h (← tx.rollback) "tx-rb: rollback new"
    checkCommitted h db "new" none "tx-rb: new gone"
    -- Delete-then-rollback: the key is back with its old value.
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.delete_ (bytesOf "gone")) "tx-rb: delete gone"
      checkGet h tx (bytesOf "gone") none "tx-rb: gone hidden"
      expectOk h (← tx.rollback) "tx-rb: rollback gone"
    checkCommitted h db "gone" (some "here") "tx-rb: gone back"
    -- Mixed inserts, overwrites and deletes across keys.
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put (bytesOf "k") (bytesOf "changed"))
        "tx-rb: put changed"
      expectOk h (← tx.delete_ (bytesOf "gone")) "tx-rb: delete gone 2"
      expectOk h (← tx.put (bytesOf "extra") (bytesOf "e"))
        "tx-rb: put extra"
      expectOk h (← tx.rollback) "tx-rb: rollback mixed"
    checkCommitted h db "k" (some "v0") "tx-rb: k still v0"
    checkCommitted h db "gone" (some "here") "tx-rb: gone still here"
    checkCommitted h db "extra" none "tx-rb: extra gone"
    checkDbShutdown h db

private def finishedTxIsInert (h : Harness) : IO Unit := do
  match ← openFresh h "inert" with
  | none => return
  | some db =>
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put (bytesOf "a") (bytesOf "1")) "tx-inert: put"
      expectOk h (← tx.commit) "tx-inert: commit"
      expectErr h (← tx.put (bytesOf "a") (bytesOf "2"))
        .txNotActive "tx-inert: put after commit"
      expectErr h (← tx.get (bytesOf "a"))
        .txNotActive "tx-inert: get after commit"
      expectErr h (← tx.delete_ (bytesOf "a"))
        .txNotActive "tx-inert: delete after commit"
      expectErr h (← tx.scanRange ByteArray.empty ByteArray.empty)
        .txNotActive "tx-inert: scan after commit"
      expectErr h (← tx.commit) .txNotActive "tx-inert: commit twice"
      expectErr h (← tx.rollback) .txNotActive
        "tx-inert: rollback after commit"
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx2 := Tx.ofParts db.txDb parts
      expectOk h (← tx2.rollback) "tx-inert: rollback"
      expectErr h (← tx2.rollback) .txNotActive "tx-inert: rollback twice"
      expectErr h (← tx2.commit) .txNotActive
        "tx-inert: commit after rollback"
    checkDbShutdown h db

private def destructorRollsBack (h : Harness) : IO Unit := do
  match ← openFresh h "dtor" with
  | none => return
  | some db =>
    commitKv h db "stable" "s"
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put (bytesOf "stable") (bytesOf "changed"))
        "tx-dtor: put stable"
      expectOk h (← tx.put (bytesOf "temp") (bytesOf "t"))
        "tx-dtor: put temp"
      -- No commit: destroying the Tx rolls it back (the C++
      -- scope end).
      tx.destroy
    checkCommitted h db "stable" (some "s") "tx-dtor: stable stands"
    checkCommitted h db "temp" none "tx-dtor: temp gone"
    checkDbShutdown h db

private def notfoundLeavesTxActive (h : Harness) : IO Unit := do
  match ← openFresh h "notfound" with
  | none => return
  | some db =>
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectErr h (← tx.get (bytesOf "nope")) .notFound
        "tx-nf: get missing"
      expectErr h (← tx.delete_ (bytesOf "nope")) .notFound
        "tx-nf: delete missing"
      -- The transaction is still alive and can do real work.
      expectOk h (← tx.put (bytesOf "nope") (bytesOf "now"))
        "tx-nf: put after"
      expectOk h (← tx.commit) "tx-nf: commit"
    checkCommitted h db "nope" (some "now") "tx-nf: now stands"
    checkDbShutdown h db

private def validationLeavesTxActive (h : Harness) : IO Unit := do
  match ← openFresh h "validation" with
  | none => return
  | some db =>
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectErr h (← tx.put ByteArray.empty (bytesOf "v"))
        .invalidArgument "tx-val: put empty key"
      expectErr h (← tx.get ByteArray.empty)
        .invalidArgument "tx-val: get empty key"
      -- Still active after all of that.
      expectOk h (← tx.put (bytesOf "k") (bytesOf "fine"))
        "tx-val: put fine"
      expectOk h (← tx.commit) "tx-val: commit"
    checkCommitted h db "k" (some "fine") "tx-val: fine stands"
    -- What used to be format limits are ordinary data now
    -- (design-mvcc/06): a 1,025-byte key stores through a key
    -- chain, a value past the old absolute in-page maximum
    -- through a value chain, and a key that is not valid UTF-8
    -- is an ordinary byte string. Only the CONFIGURED limits
    -- reject.
    let bigKey := filled 1025 'k'.toNat.toUInt8
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put bigKey (bytesOf "v")) "tx-val: big key put"
      expectOk h (← tx.commit) "tx-val: big key commit"
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.get bigKey with
      | .ok v => checkBytes h v (bytesOf "v") "tx-val: big key value"
      | .error _ => check h false "tx-val: big key value"
      expectOk h (← tx.commit) "tx-val: big key get commit"
    let bigVal := filled (kAbsoluteMaxValueSize + 1) 'v'.toNat.toUInt8
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put (bytesOf "bigval") bigVal) "tx-val: big val put"
      expectOk h (← tx.commit) "tx-val: big val commit"
    let badUtf8 : ByteArray := ⟨#[0x80]⟩
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put badUtf8 (bytesOf "v")) "tx-val: bad utf8 put"
      expectOk h (← tx.commit) "tx-val: bad utf8 commit"
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.get badUtf8 with
      | .ok v => checkBytes h v (bytesOf "v") "tx-val: bad utf8 value"
      | .error _ => check h false "tx-val: bad utf8 value"
      expectOk h (← tx.commit) "tx-val: bad utf8 get commit"
    checkDbShutdown h db

private def scanRangeSemantics (h : Harness) : IO Unit := do
  match ← openFresh h "scan" with
  | none => return
  | some db =>
    for key in ["a1", "a2", "b1", "b2", "c1"] do
      commitKv h db key ("v-" ++ key)
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.scanRange ByteArray.empty ByteArray.empty with
      | .ok all => checkEq h all.size 5 "tx-scan: all five"
      | .error _ => check h false "tx-scan: all five"
      match ← tx.scanRange (bytesOf "a2") (bytesOf "c1") with
      | .ok range =>
        checkEq h range.size 3 "tx-scan: range three"
        if range.size == 3 then
          checkBytes h range[0]!.key (bytesOf "a2") "tx-scan: first a2"
          checkBytes h range[1]!.key (bytesOf "b1") "tx-scan: second b1"
          checkBytes h range[2]!.key (bytesOf "b2") "tx-scan: third b2"
          checkBytes h range[0]!.value (bytesOf "v-a2")
            "tx-scan: value a2"
      | .error _ => check h false "tx-scan: range three"
      -- start >= end (both non-empty) is an empty success.
      match ← tx.scanRange (bytesOf "b2") (bytesOf "b1") with
      | .ok empty => check h empty.isEmpty "tx-scan: empty range"
      | .error _ => check h false "tx-scan: empty range"
      -- The scan sees the transaction's own writes.
      expectOk h (← tx.put (bytesOf "b15") (bytesOf "own"))
        "tx-scan: own put"
      match ← tx.scanRange (bytesOf "b1") (bytesOf "b2") with
      | .ok withOwn => checkEq h withOwn.size 2 "tx-scan: with own"
      | .error _ => check h false "tx-scan: with own"
      expectOk h (← tx.commit) "tx-scan: commit"
    -- Scans take no locks: a writer can write a key the reader
    -- just scanned, and the reader's repeat scan still returns
    -- its snapshot content.
    match ← beginParts h db with
    | none => return
    | some rp =>
      let reader := Tx.ofParts db.txDb rp
      match ← beginParts h db with
      | none => return
      | some wp =>
        let writer := Tx.ofParts db.txDb wp
        match ← reader.scanRange (bytesOf "a1") (bytesOf "a2") with
        | .ok scanned => checkEq h scanned.size 1 "tx-scan: scanned one"
        | .error _ => check h false "tx-scan: scanned one"
        expectOk h (← writer.put (bytesOf "a1") (bytesOf "new"))
          "tx-scan: writer put"
        expectOk h (← writer.commit) "tx-scan: writer commit"
        match ← reader.scanRange (bytesOf "a1") (bytesOf "a2") with
        | .ok rescanned =>
          checkEq h rescanned.size 1 "tx-scan: rescanned one"
          if rescanned.size == 1 then
            checkBytes h rescanned[0]!.value (bytesOf "v-a1")
              "tx-scan: snapshot value"
        | .error _ => check h false "tx-scan: rescanned one"
        expectOk h (← reader.commit) "tx-scan: reader commit"
    -- A scanner facing another transaction's uncommitted write
    -- sees the committed value, not the dirty one.
    match ← beginParts h db with
    | none => return
    | some hp =>
      let holder := Tx.ofParts db.txDb hp
      expectOk h (← holder.put (bytesOf "b1") (bytesOf "held"))
        "tx-scan: holder put"
      match ← beginParts h db with
      | none => return
      | some sp =>
        let scanner := Tx.ofParts db.txDb sp
        match ← scanner.scanRange (bytesOf "b1") (bytesOf "b15") with
        | .ok seen =>
          checkEq h seen.size 1 "tx-scan: seen one"
          if seen.size == 1 then
            checkBytes h seen[0]!.value (bytesOf "v-b1")
              "tx-scan: committed not dirty"
        | .error _ => check h false "tx-scan: seen one"
        expectOk h (← scanner.commit) "tx-scan: scanner commit"
      expectOk h (← holder.rollback) "tx-scan: holder rollback"
    checkDbShutdown h db

/-- The configured size limits (design-mvcc/06 section 1.1):
a key above storage.max_key_bytes is Error::KeyTooLarge and a
value above storage.max_value_bytes is Error::ValueTooLarge —
and the transaction stays active. -/
private def configSizeLimits (h : Harness) : IO Unit := do
  match ← openFreshWithConfig h "cfglimits"
      "storage.max_key_bytes = 64\nstorage.max_value_bytes = 64\n" with
  | none => return
  | some db =>
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      let key64 := filled 64 'k'.toNat.toUInt8
      let key65 := filled 65 'k'.toNat.toUInt8
      let val64 := filled 64 'v'.toNat.toUInt8
      let val65 := filled 65 'v'.toNat.toUInt8
      expectErr h (← tx.put key65 (bytesOf "v")) .keyTooLarge
        "tx-cfg: key too large"
      expectErr h (← tx.put (bytesOf "k") val65) .valueTooLarge
        "tx-cfg: value too large"
      expectErr h (← tx.delete_ key65) .keyTooLarge
        "tx-cfg: delete key too large"
      -- At the limit is fine, and the transaction is still
      -- active.
      expectOk h (← tx.put key64 val64) "tx-cfg: at the limit"
      expectOk h (← tx.commit) "tx-cfg: commit"
    checkDbShutdown h db

/-- The visibility matrix of design-mvcc/01 section 5: own
writes, deleted-after-snapshot reads, and snapshot scans. -/
private def visibilityMatrix (h : Harness) : IO Unit := do
  match ← openFresh h "matrix" with
  | none => return
  | some db =>
    commitKv h db "victim" "alive"
    commitKv h db "stable" "s0"
    -- A key deleted (and the delete committed) after the
    -- reader's snapshot still reads its snapshot value; a
    -- fresh transaction sees it gone.
    match ← beginParts h db with
    | none => return
    | some rp =>
      let reader := Tx.ofParts db.txDb rp
      match ← beginParts h db with
      | none => return
      | some dp =>
        let deleter := Tx.ofParts db.txDb dp
        expectOk h (← deleter.delete_ (bytesOf "victim"))
          "tx-matrix: delete victim"
        expectOk h (← deleter.commit) "tx-matrix: deleter commit"
        checkGet h reader (bytesOf "victim") (some "alive")
          "tx-matrix: snapshot still reads"
        expectOk h (← reader.commit) "tx-matrix: reader commit"
    checkCommitted h db "victim" none "tx-matrix: victim gone"
    -- Own writes: put reads back, delete hides, put after own
    -- delete reads back the new value.
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put (bytesOf "stable") (bytesOf "mine"))
        "tx-matrix: put mine"
      checkGet h tx (bytesOf "stable") (some "mine")
        "tx-matrix: reads mine"
      expectOk h (← tx.delete_ (bytesOf "stable"))
        "tx-matrix: delete stable"
      checkGet h tx (bytesOf "stable") none "tx-matrix: own delete hides"
      expectOk h (← tx.put (bytesOf "stable") (bytesOf "back"))
        "tx-matrix: put back"
      checkGet h tx (bytesOf "stable") (some "back")
        "tx-matrix: reads back"
      expectOk h (← tx.commit) "tx-matrix: commit"
    checkCommitted h db "stable" (some "back") "tx-matrix: back stands"
    -- Snapshot scan: a key inserted and committed after Begin
    -- does not appear (no phantom), a key deleted after Begin
    -- still appears, and two scans in one transaction agree.
    commitKv h db "gone" "g0"
    match ← beginParts h db with
    | none => return
    | some rp =>
      let reader := Tx.ofParts db.txDb rp
      match ← beginParts h db with
      | none => return
      | some wp =>
        let writer := Tx.ofParts db.txDb wp
        expectOk h (← writer.put (bytesOf "newkey") (bytesOf "n"))
          "tx-matrix: writer put"
        expectOk h (← writer.delete_ (bytesOf "gone"))
          "tx-matrix: writer delete"
        expectOk h (← writer.commit) "tx-matrix: writer commit"
      match ← reader.scanRange ByteArray.empty ByteArray.empty with
      | .error _ => check h false "tx-matrix: first scan"
      | .ok first =>
        match ← reader.scanRange ByteArray.empty ByteArray.empty with
        | .error _ => check h false "tx-matrix: second scan"
        | .ok second =>
          checkEq h first.size second.size "tx-matrix: scans agree"
          let mut sawNew := false
          let mut sawGone := false
          for e in first do
            if e.key == bytesOf "newkey" then sawNew := true
            if e.key == bytesOf "gone" then
              sawGone := true
              checkBytes h e.value (bytesOf "g0")
                "tx-matrix: gone value in scan"
          check h (!sawNew) "tx-matrix: no phantom"
          check h sawGone "tx-matrix: deleted still appears"
      expectOk h (← reader.commit) "tx-matrix: scan reader commit"
    -- Version chain growth, behaviourally: a reader pinned
    -- before a batch of committed overwrites keeps reading
    -- the original value; a fresh reader sees the newest.
    match ← beginParts h db with
    | none => return
    | some rp =>
      let reader := Tx.ofParts db.txDb rp
      for i in [1:6] do
        commitKv h db "stable" ("s" ++ toString i)
        checkGet h reader (bytesOf "stable") (some "back")
          "tx-matrix: pinned reader"
      expectOk h (← reader.commit) "tx-matrix: pinned commit"
    checkCommitted h db "stable" (some "s5") "tx-matrix: newest is s5"
    checkDbShutdown h db

/-- Write skew (design-mvcc/01 section 2): snapshot isolation
permits it, and this scenario DEMONSTRATES it as documented
behaviour. Two accounts hold 100 each; both transactions read
the same snapshot (total 200), each zeroes a DIFFERENT
account, their write sets are disjoint, so both commit — and
the invariant is broken. -/
private def writeSkew (h : Harness) : IO Unit := do
  match ← openFresh h "skew" with
  | none => return
  | some db =>
    commitKv h db "acct-a" "100"
    commitKv h db "acct-b" "100"
    match ← beginParts h db with
    | none => return
    | some p1 =>
      let t1 := Tx.ofParts db.txDb p1
      match ← beginParts h db with
      | none => return
      | some p2 =>
        let t2 := Tx.ofParts db.txDb p2
        let total := fun (tx : Tx) => do
          let a ← getOpt h tx (bytesOf "acct-a")
          let b ← getOpt h tx (bytesOf "acct-b")
          check h (a.isSome && b.isSome) "tx-skew: both accounts read"
          let av := (a.map stringOf).getD "0"
          let bv := (b.map stringOf).getD "0"
          return av.toNat! + bv.toNat!
        checkEq h (← total t1) 200 "tx-skew: t1 total"
        checkEq h (← total t2) 200 "tx-skew: t2 total"
        expectOk h (← t1.put (bytesOf "acct-a") (bytesOf "0"))
          "tx-skew: t1 zeroes a"
        expectOk h (← t2.put (bytesOf "acct-b") (bytesOf "0"))
          "tx-skew: t2 zeroes b"
        -- Both commits succeed: snapshot isolation does not
        -- prevent write skew.
        expectOk h (← t1.commit) "tx-skew: t1 commit"
        expectOk h (← t2.commit) "tx-skew: t2 commit"
    checkCommitted h db "acct-a" (some "0") "tx-skew: a zeroed"
    checkCommitted h db "acct-b" (some "0") "tx-skew: b zeroed"
    checkDbShutdown h db

/-- Abort consistency over formed version chains. -/
private def abortConsistency (h : Harness) : IO Unit := do
  match ← openFresh h "abortchains" with
  | none => return
  | some db =>
    commitKv h db "k" "v0"
    commitKv h db "k" "v1"
    commitKv h db "k" "v2"
    commitKv h db "other" "o0"
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put (bytesOf "k") (bytesOf "bad")) "tx-abort: put k"
      expectOk h (← tx.delete_ (bytesOf "other")) "tx-abort: delete other"
      expectOk h (← tx.put (bytesOf "other") (bytesOf "bad2"))
        "tx-abort: put other"
      expectOk h (← tx.put (bytesOf "fresh") (bytesOf "bad3"))
        "tx-abort: put fresh"
      expectOk h (← tx.rollback) "tx-abort: rollback"
    checkCommitted h db "k" (some "v2") "tx-abort: k is v2"
    checkCommitted h db "other" (some "o0") "tx-abort: other is o0"
    checkCommitted h db "fresh" none "tx-abort: fresh gone"
    checkDbShutdown h db

private def readOnlyCommitWritesNoWal (h : Harness) : IO Unit := do
  let base ← scratchPath "readonly"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "tx-ro: open"
  | .ok db =>
    check h true "tx-ro: open"
    commitKv h db "k" "v"
    let before ← walFileSize base
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      checkGet h tx (bytesOf "k") (some "v") "tx-ro: reads v"
      expectOk h (← tx.commit) "tx-ro: commit"
    checkEq h (← walFileSize base) before
      "tx-ro: read-only tx writes no WAL"
    checkDbShutdown h db
  cleanup base

private def closedDbAnswers (h : Harness) : IO Unit := do
  let base ← scratchPath "closed"
  match ← openFresh h "closed" with
  | none => return
  | some db =>
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put (bytesOf "k") (bytesOf "v")) "tx-closed: put"
      -- shutdown() aborts the still-active transaction.
      checkDbShutdown h db
      expectErr h (← tx.get (bytesOf "k")) .dbClosed
        "tx-closed: get after shutdown"
      expectErr h (← tx.commit) .dbClosed
        "tx-closed: commit after shutdown"
      expectErr h (← db.begin) .dbClosed "tx-closed: begin after shutdown"
      checkDbShutdown h db  -- idempotent
  -- The uncommitted write did not survive.
  match ← Db.open base with
  | .error _ => check h false "tx-closed: reopen"
  | .ok db =>
    check h true "tx-closed: reopen"
    checkCommitted h db "k" none "tx-closed: write gone"
    checkDbShutdown h db
  cleanup base

/-- A WAL I/O failure during commit poisons the Db (07
section 2): the failed transaction is aborted without runtime
rollback, its applied values must never be observed
in-process, and no new work may start. The fault is
deterministic: the process file-size limit is capped at the
current WAL size, which makes the commit flush's write fail
with EFBIG and latch the log manager's sticky error. -/
private def walFailurePoisonsDb (h : Harness) : IO Unit := do
  let base ← scratchPath "poison"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "tx-poison: create"
  | .ok db =>
    check h true "tx-poison: create"
    commitKv h db "base" "1"
    checkDbShutdown h db
  match ← Db.open base with
  | .error _ => check h false "tx-poison: reopen"
  | .ok db =>
    check h true "tx-poison: reopen"
    let walBytes ← fileSizeOrZero (base ++ ".wal.0000000001")
    check h (walBytes > 0) "tx-poison: wal nonempty"
    -- A bystander transaction, alive and working before the
    -- fault.
    match ← beginParts h db with
    | none => return
    | some bp =>
      let bystander := Tx.ofParts db.txDb bp
      checkGet h bystander (bytesOf "base") (some "1")
        "tx-poison: bystander reads"
      match ← beginParts h db with
      | none => return
      | some tp =>
        let tx := Tx.ofParts db.txDb tp
        -- Buffered WAL append only: no file write happens yet.
        expectOk h (← tx.put (bytesOf "phantom") (bytesOf "evil"))
          "tx-poison: put phantom"
        expectOk h (← capFileSize walBytes) "tx-poison: cap fsize"
        let committed ← tx.commit
        expectOk h (← restoreFileSize) "tx-poison: restore fsize"
        expectErr h committed .io "tx-poison: commit fails with Io"
      -- No new transactions on a poisoned Db.
      expectErr h (← db.begin) .io "tx-poison: begin refused"
      -- The still-active bystander can neither read the
      -- phantom (or anything else) nor write or commit.
      expectErr h (← bystander.get (bytesOf "phantom")) .io
        "tx-poison: bystander get phantom"
      expectErr h (← bystander.get (bytesOf "base")) .io
        "tx-poison: bystander get base"
      expectErr h (← bystander.put (bytesOf "x") (bytesOf "y")) .io
        "tx-poison: bystander put"
      expectErr h (← bystander.commit) .io
        "tx-poison: bystander commit"
      -- Shutdown still runs its protocol and honestly reports
      -- the WAL failure; not checked here (pinned in
      -- shutdown_test).
      let _ ← db.shutdown
  cleanup base

/-- Larger-scale sanity through the public API: many keys,
splits, a small buffer pool, then verify and reopen. -/
private def manyKeysWithSmallPool (h : Harness) : IO Unit := do
  match ← openFresh h "many" { frame_count := 8 } with
  | none => return
  | some db =>
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      for i in [0:600] do
        let key := "key" ++ (String.ofList
          (List.replicate (4 - (toString i).length) '0') ++ toString i)
        expectOk h (← tx.put (bytesOf key)
          (bytesOf ("val" ++ toString i))) "tx-many: put"
      expectOk h (← tx.commit) "tx-many: commit"
    match ← beginParts h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      match ← tx.scanRange ByteArray.empty ByteArray.empty with
      | .ok all => checkEq h all.size 600 "tx-many: 600 entries"
      | .error _ => check h false "tx-many: 600 entries"
      expectOk h (← tx.commit) "tx-many: commit scan"
    checkDbShutdown h db
  -- Reopen (recovery runs over the WAL) and spot-check.
  let base ← scratchPath "many"
  match ← Db.open base with
  | .error _ => check h false "tx-many: reopen"
  | .ok db =>
    check h true "tx-many: reopen"
    checkCommitted h db "key0000" (some "val0") "tx-many: key0000"
    checkCommitted h db "key0599" (some "val599") "tx-many: key0599"
    checkDbShutdown h db
  cleanup base

def run (h : Harness) : IO Unit := do
  basicCommitAndReopen h
  ownWritesVisibleAndEmptyValue h
  interleavedVisibility h
  visibilityMatrix h
  writeSkew h
  abortConsistency h
  configSizeLimits h
  forcedAbortRollsBackEarlierWrites h
  fcwDeferredConflictAbortsCommit h
  rollbackCorrectness h
  finishedTxIsInert h
  destructorRollsBack h
  notfoundLeavesTxActive h
  validationLeavesTxActive h
  scanRangeSemantics h
  readOnlyCommitWritesNoWal h
  closedDbAnswers h
  walFailurePoisonsDb h
  manyKeysWithSmallPool h

end Test.TxTest
