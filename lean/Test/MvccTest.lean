/-
Port of `tests/mvcc_test.cpp`: MVCC internals
(design-mvcc/01) — version chains inspected on disk through a
DbInner reopened after shutdown, and the in-memory status
table plus the oldest-live-snapshot registry exercised
directly on a DbInner with synthetic transaction IDs.
Check-for-check correspondence with the C++ file.

Adaptations:
- Handles are assembled from `Tx.BeginParts` with
  `Tx.ofParts db.txDb parts`; chain inspection uses the
  port's `Tree.visitChain`, whose visitor receives the whole
  chain (newest first), as in the C++.
- The C++ `inspect` helper's `DbInner::open_existing(base,
  Options{})` maps to `DbInner.openExistingWithOptions`, and
  its closing `inner->shutdown()` to `DbInner.shutdown`.
- The synthetic-registry scenario builds the port's
  `TxState` in an `IO.Ref` and registers it through
  `DbInner.tryRegisterTx` / `unregisterTx`, the port's form
  of the C++ `TxState` + `try_register_tx` pair.
-/
import JomoDB.Api
import JomoDB.Config
import JomoDB.Page
import JomoDB.Tree
import JomoDB.OverflowChain
import JomoDB.Db
import JomoDB.Open
import Test.Harness

namespace Test.MvccTest

open JomoDB

private def scratchPath (name : String) : IO String :=
  Test.scratchPath "mvcc" name

private def cleanup (base : String) : IO Unit := removeDbFiles base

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

/-- The version chain of `key` in an opened DbInner, newest
first (empty = no chain). -/
private def chainOf (h : Harness) (inner : DbInner)
    (key : ByteArray) : IO (Array Tree.VersionInfo) := do
  let tree := Tree.new inner.treeDb
  let out ← IO.mkRef #[]
  match ← tree.visitChain key fun chain => out.set chain with
  | .ok () => check h true "mvcc: visit chain"
  | .error _ => check h false "mvcc: visit chain"
  return ← out.get

/-- Runs `fn` against a DbInner opened on an existing (shut
down) database file, for chain inspection. -/
private def inspect (h : Harness) (base : String)
    (fn : DbInner → IO Unit) : IO Unit := do
  match ← DbInner.openExistingWithOptions base {} with
  | .error _ => check h false "mvcc: inspect open"
  | .ok inner =>
    check h true "mvcc: inspect open"
    fn inner
    expectOk h (← inner.shutdown) "mvcc: inspect shutdown"

private def commitPut (h : Harness) (db : Db) (key value : String) :
    IO Unit := do
  match ← db.begin with
  | .error _ => check h false "mvcc: begin put"
  | .ok parts =>
    let tx := Tx.ofParts db.txDb parts
    expectOk h (← tx.put (bytesOf key) (bytesOf value)) "mvcc: put"
    expectOk h (← tx.commit) "mvcc: commit put"

private def beginTx (h : Harness) (db : Db) :
    IO (Option Tx.BeginParts) := do
  match ← db.begin with
  | .ok parts => check h true "mvcc: begin"; return some parts
  | .error _ => check h false "mvcc: begin"; return none

/-- Chain growth: each committed overwrite adds exactly one
version; an overwrite of the transaction's OWN live version
rewrites it in place and the chain does not grow; a delete
marks the head and adds nothing; a put after a committed
delete adds one. -/
private def chainGrowth (h : Harness) : IO Unit := do
  let base ← scratchPath "growth"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "mvcc: growth open"
  | .ok db =>
    check h true "mvcc: growth open"
    commitPut h db "k" "v0"
    commitPut h db "k" "v1"
    commitPut h db "k" "v2"
    -- Own-version overwrite in place: two puts in one
    -- transaction leave a single new version holding the
    -- last value.
    match ← beginTx h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put (bytesOf "k") (bytesOf "w1")) "mvcc: put w1"
      expectOk h (← tx.put (bytesOf "k") (bytesOf "w2")) "mvcc: put w2"
      expectOk h (← tx.commit) "mvcc: commit w"
    -- Delete marks the head.
    match ← beginTx h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.delete_ (bytesOf "k")) "mvcc: delete k"
      expectOk h (← tx.commit) "mvcc: commit delete"
    -- Put after the committed delete inserts a new head.
    commitPut h db "k" "v3"
    expectOk h (← db.shutdown) "mvcc: growth shutdown"
  inspect h base fun inner => do
    let chain ← chainOf h inner (bytesOf "k")
    -- v0, v1, v2, the in-place-overwritten w2, v3: five
    -- versions, newest first. Only the newest (v3) holds its
    -- value in its cell: every older version was converted
    -- to a value chain when a newer version was inserted
    -- over it (design-mvcc/06 section 3.4), so the older
    -- values are read through their chains.
    let oc : OverflowChains := { db := inner.chainDb }
    let valueOf := fun (info : Tree.VersionInfo) => do
      if info.valueChainHead == 0 then
        return stringOf info.value
      else
        match ← oc.readChain info.valueChainHead info.valueLength
            kChainKindValue with
        | .ok bytes => return stringOf bytes
        | .error _ =>
          check h false "mvcc: read value chain"
          return ""
    checkEq h chain.size 5 "mvcc: chain has 5 versions"
    if chain.size == 5 then
      checkEq h (← valueOf chain[0]!) "v3" "mvcc: chain[0] is v3"
      checkEq h (← valueOf chain[1]!) "w2" "mvcc: chain[1] is w2"
      checkEq h (← valueOf chain[2]!) "v2" "mvcc: chain[2] is v2"
      checkEq h (← valueOf chain[3]!) "v1" "mvcc: chain[3] is v1"
      checkEq h (← valueOf chain[4]!) "v0" "mvcc: chain[4] is v0"
      check h (chain[0]!.valueChainHead == 0) "mvcc: head value in cell"
      check h (chain[1]!.valueChainHead != 0 &&
        chain[2]!.valueChainHead != 0 &&
        chain[3]!.valueChainHead != 0 &&
        chain[4]!.valueChainHead != 0) "mvcc: older values chained"
      check h (chain[0]!.deleter == 0) "mvcc: head undeleted"
      check h (chain[1]!.deleter != 0) "mvcc: delete mark on w2"
      check h (chain[2]!.deleter == 0 && chain[3]!.deleter == 0 &&
        chain[4]!.deleter == 0) "mvcc: older undeleted"
      -- Every version names a distinct creator.
      for i in [0:chain.size] do
        for j in [i + 1:chain.size] do
          check h (chain[i]!.creator != chain[j]!.creator)
            "mvcc: distinct creators"
  cleanup base

/-- Abort: the aborted transaction's created versions are
physically removed and its deleter marks cleared — the chain
after the rollback is exactly the pre-transaction chain. -/
private def abortRemovesVersions (h : Harness) : IO Unit := do
  let base ← scratchPath "abort"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "mvcc: abort open"
  | .ok db =>
    check h true "mvcc: abort open"
    commitPut h db "k" "v0"
    commitPut h db "k" "v1"
    expectOk h (← db.shutdown) "mvcc: abort shutdown"
  let before ← IO.mkRef #[]
  inspect h base fun inner => do
    before.set (← chainOf h inner (bytesOf "k"))
  let before ← before.get
  checkEq h before.size 2 "mvcc: before chain has 2"
  match ← Db.open base with
  | .error _ => check h false "mvcc: abort reopen"
  | .ok db =>
    check h true "mvcc: abort reopen"
    match ← beginTx h db with
    | none => return
    | some parts =>
      let tx := Tx.ofParts db.txDb parts
      expectOk h (← tx.put (bytesOf "k") (bytesOf "bad")) "mvcc: put bad"
      expectOk h (← tx.put (bytesOf "fresh") (bytesOf "bad"))
        "mvcc: put fresh"
      -- The transaction's own head, marked: also undone.
      expectOk h (← tx.delete_ (bytesOf "k")) "mvcc: delete k"
      expectOk h (← tx.rollback) "mvcc: rollback"
    expectOk h (← db.shutdown) "mvcc: abort shutdown 2"
  inspect h base fun inner => do
    let after ← chainOf h inner (bytesOf "k")
    checkEq h after.size before.size "mvcc: chain size restored"
    if after.size == before.size then
      for i in [0:after.size] do
        check h (after[i]!.creator == before[i]!.creator)
          "mvcc: creator restored"
        check h (after[i]!.deleter == before[i]!.deleter)
          "mvcc: deleter restored"
        checkBytes h after[i]!.value before[i]!.value
          "mvcc: value restored"
    let fresh ← chainOf h inner (bytesOf "fresh")
    check h fresh.isEmpty "mvcc: fresh chain empty"
  cleanup base

/-- The status table (01 section 4.3), driven directly:
unknown IDs read as unknown; Begin registers active and
returns the current sequence; publication allocates sequences
in order from 1; abort publishes aborted. -/
private def statusTableOutcomes (h : Harness) : IO Unit := do
  let base ← scratchPath "status"
  cleanup base
  match ← DbInner.createWithOptions base {} with
  | .error _ => check h false "mvcc: status create"
  | .ok db =>
    check h true "mvcc: status create"
    let s ← db.statusOf 424242
    check h (s.kind == .unknown) "mvcc: unknown id"
    checkEq h (← db.commitSequence) 0 "mvcc: sequence 0"
    checkEq h (← db.beginSnapshot 101) 0 "mvcc: snapshot 101 is 0"
    let s ← db.statusOf 101
    check h (s.kind == .active) "mvcc: 101 active"
    checkEq h (← db.beginSnapshot 102) 0 "mvcc: snapshot 102 is 0"
    checkEq h (← db.publishCommitted 101) 1 "mvcc: 101 publishes 1"
    let s1 ← db.statusOf 101
    check h (s1.kind == .committed && s1.commitSequence == 1)
      "mvcc: 101 committed at 1"
    -- A snapshot taken now starts from sequence 1.
    checkEq h (← db.beginSnapshot 103) 1 "mvcc: snapshot 103 is 1"
    checkEq h (← db.publishCommitted 102) 2 "mvcc: 102 publishes 2"
    checkEq h (← db.commitSequence) 2 "mvcc: sequence 2"
    db.publishAborted 103
    let s ← db.statusOf 103
    check h (s.kind == .aborted) "mvcc: 103 aborted"
    db.retireTxStatus 103
    let s ← db.statusOf 103
    check h (s.kind == .unknown) "mvcc: 103 retired"
    expectOk h (← db.shutdown) "mvcc: status shutdown"
  cleanup base

/-- The oldest-live-snapshot registry (01 section 7): while a
transaction is registered active, the horizon is its
snapshot; once it unregisters, the horizon is the current
commit sequence. -/
private def oldestSnapshotRegistry (h : Harness) : IO Unit := do
  let base ← scratchPath "horizon"
  cleanup base
  match ← DbInner.createWithOptions base {} with
  | .error _ => check h false "mvcc: horizon create"
  | .ok db =>
    check h true "mvcc: horizon create"
    let _ ← db.beginSnapshot 201
    checkEq h (← db.publishCommitted 201) 1 "mvcc: 201 publishes 1"
    checkEq h (← db.oldestActiveSnapshot) 1 "mvcc: horizon 1 (none active)"
    -- A live transaction whose snapshot is 1, registered the
    -- way Db.begin registers it.
    let snapshot ← db.beginSnapshot 202
    checkEq h snapshot 1 "mvcc: reader snapshot 1"
    let reader ← IO.mkRef ({ id := 202, snapshot := snapshot } : TxState)
    check h (← db.tryRegisterTx 202 reader) "mvcc: register reader"
    let _ ← db.beginSnapshot 203
    checkEq h (← db.publishCommitted 203) 2 "mvcc: 203 publishes 2"
    let _ ← db.beginSnapshot 204
    checkEq h (← db.publishCommitted 204) 3 "mvcc: 204 publishes 3"
    checkEq h (← db.commitSequence) 3 "mvcc: sequence 3"
    checkEq h (← db.oldestActiveSnapshot) 1 "mvcc: horizon pinned at 1"
    db.unregisterTx 202 reader
    checkEq h (← db.oldestActiveSnapshot) 3 "mvcc: horizon released to 3"
    expectOk h (← db.shutdown) "mvcc: horizon shutdown"
  cleanup base

/-- No chain bound remains (design-mvcc/01 section 3.4): one
hot key updated thousands of times commits every update —
the oldest versions spill into overflow batches instead of
failing the put — and reads stay correct on both sides of
the spill boundary. -/
private def hotKeyUpdatesUnbounded (h : Harness) : IO Unit := do
  let base ← scratchPath "hotkey"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "mvcc: hotkey open"
  | .ok db =>
    check h true "mvcc: hotkey open"
    let valueOf := fun (i : Nat) =>
      let s := "v" ++ toString i
      s ++ String.ofList (List.replicate (8 - s.length) '.')
    let putCommitted := fun (i : Nat) => do
      match ← beginTx h db with
      | none => return
      | some parts =>
        let tx := Tx.ofParts db.txDb parts
        expectOk h (← tx.put (bytesOf "hot") (bytesOf (valueOf i)))
          "mvcc: hot put"
        expectOk h (← tx.commit) "mvcc: hot commit"
    for i in [0:100] do
      putCommitted i
    -- Pin a snapshot at version 99's commit, then keep
    -- writing far past the spill budget.
    match ← beginTx h db with
    | none => return
    | some pinnedParts =>
      let pinned := Tx.ofParts db.txDb pinnedParts
      for i in [100:3000] do
        putCommitted i
      -- The pinned snapshot still reads version 99 — long
      -- since spilled into a batch — and the newest read
      -- sees 2999.
      match ← pinned.get (bytesOf "hot") with
      | .ok v =>
        checkEq h (stringOf v) (valueOf 99) "mvcc: pinned reads v99"
      | .error _ => check h false "mvcc: pinned reads v99"
      expectOk h (← pinned.commit) "mvcc: pinned commit"
    match ← beginTx h db with
    | none => return
    | some parts =>
      let reader := Tx.ofParts db.txDb parts
      match ← reader.get (bytesOf "hot") with
      | .ok v =>
        checkEq h (stringOf v) (valueOf 2999) "mvcc: newest is v2999"
      | .error _ => check h false "mvcc: newest is v2999"
      expectOk h (← reader.commit) "mvcc: reader commit"
    expectOk h (← db.shutdown) "mvcc: hotkey shutdown"
  cleanup base

/-- Interposed delete (01 sections 2 and 5.1): a transaction
whose snapshot predates the current head deletes the key —
the delete is applied to the newest version standing, whose
creator committed after the deleter's snapshot. The deleter's
own reads must still see the key as absent. -/
private def interposedDeleteHidesKey (h : Harness) : IO Unit := do
  let base ← scratchPath "interposed"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "mvcc: interposed open"
  | .ok db =>
    check h true "mvcc: interposed open"
    commitPut h db "K" "v0"
    match ← beginTx h db with
    | none => return
    | some rp =>
      let reader := Tx.ofParts db.txDb rp
      commitPut h db "K" "v1"  -- new head, after snapshot
      expectOk h (← reader.delete_ (bytesOf "K")) "mvcc: interposed delete"
      expectErr h (← reader.get (bytesOf "K")) .notFound
        "mvcc: deleter get is NotFound"
      match ← reader.scanRange ByteArray.empty ByteArray.empty with
      | .error _ => check h false "mvcc: deleter scan"
      | .ok entries =>
        check h (entries.all fun e => e.key != bytesOf "K")
          "mvcc: deleter scan hides K"
      expectOk h (← reader.commit) "mvcc: deleter commit"
    -- And the delete itself stands for later transactions.
    match ← beginTx h db with
    | none => return
    | some fp =>
      let fresh := Tx.ofParts db.txDb fp
      expectErr h (← fresh.get (bytesOf "K")) .notFound
        "mvcc: fresh get is NotFound"
      expectOk h (← fresh.commit) "mvcc: fresh commit"
    expectOk h (← db.shutdown) "mvcc: interposed shutdown"
  cleanup base

def run (h : Harness) : IO Unit := do
  chainGrowth h
  abortRemovesVersions h
  statusTableOutcomes h
  oldestSnapshotRegistry h
  hotKeyUpdatesUnbounded h
  interposedDeleteHidesKey h

end Test.MvccTest
