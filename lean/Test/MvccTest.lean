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
- The interposed-delete scenario and the `fcw_*` scenarios
  are the C++ suite's post-FCW form (the FCW adoption,
  design-mvcc/09): interposition now aborts the writer
  instead of standing.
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

/-- Gets `key` on `tx` and checks the value's string form. -/
private def expectGet (h : Harness) (tx : Tx) (key expected : String) :
    IO Unit := do
  match ← tx.get (bytesOf key) with
  | .ok v => checkEq h (stringOf v) expected s!"mvcc: get {key}"
  | .error _ => check h false s!"mvcc: get {key}"

/-- Interposed delete, under first-committer-wins (01
section 6, OD-5 as decided 2026-12-04): a transaction whose
snapshot predates the current head tries to delete the key.
Before FCW the delete was applied to the newest version
standing, whose creator committed after the deleter's
snapshot, and the deleter's own reads then had to see the
key as absent — the walk's deleter-reject (deleter ==
reader) stopping at that head rather than falling back to
the version the snapshot can see (the regression found by
fuzz_ops_test seed 3). That walk case is no longer
reachable through the public API: the mark can no longer
be placed, because the delete itself now aborts the
deleter with TxAborted, the transaction ends, and the
interposed version stands untouched. -/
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
      -- The snapshot read still works before the write.
      expectGet h reader "K" "v0"
      commitPut h db "K" "v1"  -- new head, after snapshot
      expectErr h (← reader.delete_ (bytesOf "K")) .txAborted
        "mvcc: interposed delete aborts"
      -- The abort is whole-transaction: the handle is
      -- ended, so commit reports it no longer active.
      expectErr h (← reader.commit) .txNotActive
        "mvcc: aborted handle commit"
    -- The delete did not stand: a fresh transaction reads v1.
    match ← beginTx h db with
    | none => return
    | some fp =>
      let fresh := Tx.ofParts db.txDb fp
      expectGet h fresh "K" "v1"
      expectOk h (← fresh.commit) "mvcc: fresh commit"
    expectOk h (← db.shutdown) "mvcc: interposed shutdown"
  cleanup base

/-- FCW, the section 2 example inverted (01 sections 2 and
6): T reads acct = 10; U overwrites acct = 100 and commits;
T's put of acct — which the pre-FCW rules allowed, silently
superseding a version T's snapshot never saw — now aborts T
with TxAborted, and the abort takes T's earlier successful
write to a disjoint key with it (whole-transaction abort,
OD-F6). -/
private def fcwInterposedPutAborts (h : Harness) : IO Unit := do
  let base ← scratchPath "fcwput"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "mvcc: fcwput open"
  | .ok db =>
    check h true "mvcc: fcwput open"
    commitPut h db "acct" "10"
    match ← beginTx h db with
    | none => return
    | some tp =>
      let t := Tx.ofParts db.txDb tp
      expectGet h t "acct" "10"
      commitPut h db "acct" "100"
      -- A disjoint write first: it succeeds on its own...
      expectOk h (← t.put (bytesOf "other") (bytesOf "x"))
        "mvcc: fcwput disjoint put"
      -- ...but the conflicting put aborts the whole
      -- transaction, so it does not stand either.
      expectErr h (← t.put (bytesOf "acct") (bytesOf "200")) .txAborted
        "mvcc: fcwput conflicting put aborts"
      expectErr h (← t.commit) .txNotActive "mvcc: fcwput commit"
    match ← beginTx h db with
    | none => return
    | some fp =>
      let fresh := Tx.ofParts db.txDb fp
      expectGet h fresh "acct" "100"
      expectErr h (← fresh.get (bytesOf "other")) .notFound
        "mvcc: fcwput other rolled back"
      expectOk h (← fresh.commit) "mvcc: fcwput fresh commit"
    expectOk h (← db.shutdown) "mvcc: fcwput shutdown"
  cleanup base

/-- FCW, no false positives: a put over a head committed at
or before the writer's snapshot proceeds — both when the
head is a live version and when it carries a deleter mark
committed at or before the snapshot (the deleter arm
compares strictly greater, OD-F2 — the mark's csn here is
exactly the writer's snapshot, the boundary case). -/
private def fcwPreSnapshotHeadWritable (h : Harness) : IO Unit := do
  let base ← scratchPath "fcwcalm"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "mvcc: fcwcalm open"
  | .ok db =>
    check h true "mvcc: fcwcalm open"
    commitPut h db "k" "v0"
    commitPut h db "k" "v1"
    match ← beginTx h db with  -- snapshot covers v1
    | none => return
    | some tp =>
      let t := Tx.ofParts db.txDb tp
      expectOk h (← t.put (bytesOf "k") (bytesOf "v2")) "mvcc: fcwcalm put"
      expectOk h (← t.commit) "mvcc: fcwcalm commit"
    -- Tombstone committed before the writer begins.
    commitPut h db "a" "x"
    match ← beginTx h db with
    | none => return
    | some dp =>
      let del := Tx.ofParts db.txDb dp
      expectOk h (← del.delete_ (bytesOf "a")) "mvcc: fcwcalm delete"
      expectOk h (← del.commit) "mvcc: fcwcalm delete commit"
    match ← beginTx h db with  -- snapshot covers the mark
    | none => return
    | some tp =>
      let t2 := Tx.ofParts db.txDb tp
      expectOk h (← t2.put (bytesOf "a") (bytesOf "back"))
        "mvcc: fcwcalm resurrect-at-boundary"
      expectOk h (← t2.commit) "mvcc: fcwcalm t2 commit"
    match ← beginTx h db with
    | none => return
    | some fp =>
      let fresh := Tx.ofParts db.txDb fp
      expectGet h fresh "k" "v2"
      expectGet h fresh "a" "back"
      expectOk h (← fresh.commit) "mvcc: fcwcalm fresh commit"
    expectOk h (← db.shutdown) "mvcc: fcwcalm shutdown"
  cleanup base

/-- FCW, the deleter arm and the Delete ordering (01
section 6, OD-F2):
- a put over a tombstone whose deleter committed after the
  writer's snapshot aborts — no resurrection of a key
  deleted after the snapshot;
- a delete_ of a key whose head creator postdates the
  snapshot aborts with TxAborted rather than answering
  NotFound (the creator arm runs before the NotFound
  return);
- a delete_ of a key tombstoned after the snapshot whose
  creator predates it answers NotFound and the transaction
  lives on. -/
private def fcwDeleterArmAndDeleteOrdering (h : Harness) :
    IO Unit := do
  let base ← scratchPath "fcwdel"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "mvcc: fcwdel open"
  | .ok db =>
    check h true "mvcc: fcwdel open"
    -- Resurrection case.
    commitPut h db "k" "v0"
    match ← beginTx h db with
    | none => return
    | some tp =>
      let t := Tx.ofParts db.txDb tp
      match ← beginTx h db with
      | none => return
      | some dp =>
        let del := Tx.ofParts db.txDb dp
        expectOk h (← del.delete_ (bytesOf "k")) "mvcc: fcwdel delete"
        expectOk h (← del.commit) "mvcc: fcwdel delete commit"
      expectErr h (← t.put (bytesOf "k") (bytesOf "zombie")) .txAborted
        "mvcc: fcwdel resurrection aborts"
    -- Creator-arm ordering: the key was created after the
    -- deleter's snapshot, so its snapshot says "absent" —
    -- the answer is the abort, not NotFound.
    match ← beginTx h db with
    | none => return
    | some tp =>
      let t2 := Tx.ofParts db.txDb tp
      commitPut h db "new" "v"
      expectErr h (← t2.delete_ (bytesOf "new")) .txAborted
        "mvcc: fcwdel delete of post-snapshot head aborts"
    -- NotFound case: creator at or before the snapshot,
    -- deleter after it — the key is absent for this
    -- transaction already, and delete_ says so without
    -- aborting.
    commitPut h db "m" "v0"
    match ← beginTx h db with
    | none => return
    | some tp =>
      let t3 := Tx.ofParts db.txDb tp
      match ← beginTx h db with
      | none => return
      | some dp =>
        let del3 := Tx.ofParts db.txDb dp
        expectOk h (← del3.delete_ (bytesOf "m")) "mvcc: fcwdel delete m"
        expectOk h (← del3.commit) "mvcc: fcwdel delete m commit"
      expectErr h (← t3.delete_ (bytesOf "m")) .notFound
        "mvcc: fcwdel delete of tombstone is NotFound"
      expectOk h (← t3.commit) "mvcc: fcwdel t3 still alive"
    expectOk h (← db.shutdown) "mvcc: fcwdel shutdown"
  cleanup base

/-- FCW, own writes never trip the check: overwriting the
transaction's own head, deleting its own version, and
putting again after its own delete all proceed — the
check's creator/deleter tests exclude the writer itself,
as does the lock it already holds. -/
private def fcwOwnWritesUnaffected (h : Harness) : IO Unit := do
  let base ← scratchPath "fcwown"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "mvcc: fcwown open"
  | .ok db =>
    check h true "mvcc: fcwown open"
    commitPut h db "k" "v0"
    match ← beginTx h db with
    | none => return
    | some tp =>
      let t := Tx.ofParts db.txDb tp
      expectOk h (← t.put (bytesOf "k") (bytesOf "mine1")) "mvcc: fcwown put 1"
      expectOk h (← t.put (bytesOf "k") (bytesOf "mine2")) "mvcc: fcwown put 2"
      expectOk h (← t.delete_ (bytesOf "k")) "mvcc: fcwown delete"
      expectOk h (← t.put (bytesOf "k") (bytesOf "back")) "mvcc: fcwown put back"
      expectGet h t "k" "back"
      expectOk h (← t.commit) "mvcc: fcwown commit"
    match ← beginTx h db with
    | none => return
    | some tp =>
      let t2 := Tx.ofParts db.txDb tp
      expectOk h (← t2.put (bytesOf "fresh") (bytesOf "x")) "mvcc: fcwown put fresh"
      expectOk h (← t2.delete_ (bytesOf "fresh")) "mvcc: fcwown delete fresh"
      expectOk h (← t2.commit) "mvcc: fcwown t2 commit"
    match ← beginTx h db with
    | none => return
    | some fp =>
      let fresh := Tx.ofParts db.txDb fp
      expectGet h fresh "k" "back"
      expectErr h (← fresh.get (bytesOf "fresh")) .notFound
        "mvcc: fcwown fresh absent"
      expectOk h (← fresh.commit) "mvcc: fcwown fresh commit"
    expectOk h (← db.shutdown) "mvcc: fcwown shutdown"
  cleanup base

/-- FCW across a restart: recovered versions carry unknown
status, which the check reads as committed at sequence 0,
so writing over a recovered head proceeds; conflicts among
transactions begun after the recovery still fire. -/
private def fcwRecoveredHeadWritable (h : Harness) : IO Unit := do
  let base ← scratchPath "fcwrestart"
  cleanup base
  match ← Db.open base with
  | .error _ => check h false "mvcc: fcwrestart open"
  | .ok db =>
    check h true "mvcc: fcwrestart open"
    commitPut h db "k" "v0"
    expectOk h (← db.shutdown) "mvcc: fcwrestart shutdown"
  match ← Db.open base with
  | .error _ => check h false "mvcc: fcwrestart reopen"
  | .ok db =>
    check h true "mvcc: fcwrestart reopen"
    match ← beginTx h db with
    | none => return
    | some tp =>
      let t := Tx.ofParts db.txDb tp
      expectOk h (← t.put (bytesOf "k") (bytesOf "v1"))
        "mvcc: fcwrestart put over recovered head"
      expectOk h (← t.commit) "mvcc: fcwrestart commit"
    match ← beginTx h db with
    | none => return
    | some tp =>
      let t2 := Tx.ofParts db.txDb tp
      commitPut h db "k" "v2"  -- after S(t2)
      expectErr h (← t2.put (bytesOf "k") (bytesOf "v3")) .txAborted
        "mvcc: fcwrestart post-recovery conflict aborts"
    match ← beginTx h db with
    | none => return
    | some fp =>
      let fresh := Tx.ofParts db.txDb fp
      expectGet h fresh "k" "v2"
      expectOk h (← fresh.commit) "mvcc: fcwrestart fresh commit"
    expectOk h (← db.shutdown) "mvcc: fcwrestart shutdown 2"
  cleanup base

def run (h : Harness) : IO Unit := do
  chainGrowth h
  abortRemovesVersions h
  statusTableOutcomes h
  oldestSnapshotRegistry h
  hotKeyUpdatesUnbounded h
  interposedDeleteHidesKey h
  fcwInterposedPutAborts h
  fcwPreSnapshotHeadWritable h
  fcwDeleterArmAndDeleteOrdering h
  fcwOwnWritesUnaffected h
  fcwRecoveredHeadWritable h

end Test.MvccTest
