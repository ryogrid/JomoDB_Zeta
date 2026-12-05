/-
  P1Statement — the serialization graph of an execution and
  Theorem P1, stated (PROOF-PLAN.md §3.3, TODO-PROOF.md S0.5).

  The graph is a function of the **execution** — the label
  list — not of the final state or the bare committed
  projection (feasibility F-6): version order per key is the
  chain order at each version's creation, which `applyWrite`
  records as it goes, and read observations live only in the
  labels. The graph is therefore computed by a *replay*: a
  structural fold over the labels, stepping with the model's
  own `nextState`, that accumulates a `Facts` record — commit
  csns, begin snapshots, version-creation events, deleter
  marks, and read events. All edge predicates are `Bool`
  functions of the facts, so Stage 0's exhaustive search
  (S0.4) computes graphs with them directly.

  ## How the replay mirrors the model

  - **Version identity.** Each `applyWrite` that creates a
    version assigns it the next event id. A per-key list of
    live event ids (newest first) is maintained in lockstep
    with the state's chains: a put pushes, a delete marks the
    head id, and any abort step removes the aborting
    transaction's events from every key and clears its marks
    — exactly `Model.eraseTxEffects` on (creator, deleter)
    pairs. ww edges are therefore read on post-removal chains,
    as §3.3 prescribes.
  - **Reads.** A `get`/`scan` step is evaluated against the
    *pre-state*: `walkChain` replays §3.2's walk over the id
    chain (same evaluation order as `Model.visibleVersion`:
    hoisted self-deleter test, creator test, deleter test)
    and returns the *anchor* version, where the value-valued
    walk returns only a value. Agreement of the anchor's
    value with `visibleVersion` is Stage 2/3 work (S2.3,
    S3.2); the step's own guard already forces the label's
    observation to equal `readKey`/`scanResult`.
  - **Staged overlay.** A read of a key the reader has staged
    observes the overlay, not the chain: it generates no wr
    edge and no rw anchor. (The reader holds that key's lock,
    so no other transaction's version is involved.)

  ## The rw antidependency (§3.3, semantics F5)

  For a read of key `k` by `Ti` with snapshot `S(Ti)`:

  - **Visible version.** The anchor is the observed version;
    the edge goes to the creator of the next version of `k`
    after the anchor — in creation order, skipping versions
    whose creators did not commit (they are erased or never
    enter the committed projection) — and to any transaction
    that set a deleter mark on the anchor version (such a
    mark necessarily does not apply at the reader's
    snapshot: the version stood for the reader).
  - **Tombstone-absent.** The walk stopped *absent* on a
    version whose deleter mark applies (or on the reader's
    own delete mark): §3.3 defines the edge against that
    deleted head version, so the anchor is that version and
    the next-version arm is the same as the visible case.
    The deleter arm is **not**: a mark that applies at the
    reader's snapshot is not an antidependency target — the
    absent observation is a *consequence* of that delete,
    not an antidependency against it (amendment below).
  - **Never-visible.** The walk exhausted the chain (no
    version visible — including the empty chain): the edge
    goes to the creator of the first version of `k`, in
    creation order, whose creator committed with
    `csn > S(Ti)`. Scan reads generate this case for every
    key of the range with no chain at scan time (predicate
    antidependency): the scan event records the range and
    the keys that had chains, and the derivation scans the
    creation events for the remaining in-range keys.

  ## Amendment (S0.4 falsification, Ryo's decision 2026-12-05)

  As first stated at S0.5, `rwRaw`'s deleter arm fired
  against the tombstone anchor unconditionally. The S0.4
  exhaustive search falsified that form: `T1` writes keys
  1, 2, delete-marks its own key-1 version, and commits
  (csn 1); `T2` (snapshot 1) scans — key 1 absent because
  `T1`'s mark applies, key 2 = `T1`'s version — and
  commits. The arm recorded an antidependency `T2 →rw T1`
  although `csn(T1) = 1 ≤ S(T2) = 1`, closing a
  dangerous-structure-free 2-cycle (pinned, and
  independently re-verified, as artefact 4 of
  `Proofs/Pinning.lean`). The (RW) commit-order fact of
  plan §6.1.5 fails for exactly this arm in exactly this
  case. Per Ryo's decision, the **definition** is amended
  and the theorem is not: the deleter arm is restricted to
  anchors the reader actually observed — `anchorVisible`,
  i.e. the mark does not apply at the reader's snapshot
  (in the walk's terms, `deleterApplies` was false when
  the walk returned the version as the reader's answer;
  any mark standing on such an anchor in the final facts
  is by a transaction that committed after the snapshot
  was taken). Plan §3.3 carries the same correction. The
  falsified S0.5 form is recorded in TODO-PROOF.md's
  falsified-originals section; artefact 4 is retained as a
  negative artefact under the amended graph.

  ## Statement carriage (no `sorry`)

  Theorem P1 is carried as `P1Statement : Prop`, a plain
  definition — no `sorry`, no axiom. Stage 3 proves
  `theorem p1 : P1Statement` against these definitions and
  adds its `#print axioms` line to `Proofs/AxiomAudit.lean`
  (the audit file's own schedule reserves Stage 3 for it).

  ## Deferred to Stage 3 (S3.1)

  The graph *layer*: path concatenation/decomposition over
  vertex lists, least-csn extraction, and the edge/commit-
  order facts of §6.1.5. The cycle predicate below is the
  minimal statement-level form the plan prescribes (§6.4:
  cycles as vertex lists with wrap-around adjacency); S3.1
  builds its lemmas against it, or replaces it by a proved-
  equivalent form. Classification exhibits are S3.4's.

  ## Choices where §3.3 left room

  - Vertices are the transactions that take a `commit` step
    in the execution; every edge predicate requires both
    endpoints to be vertices and distinct (no self-edges —
    the dangerous structure's `Ta = Tc` case is a 2-cycle of
    distinct-endpoint edges, per semantics F2).
  - A transaction still active at the end of the execution
    is not a vertex; its versions are skipped by the
    committed-creator filters, like an aborted creator's.
-/

import Proofs.Model

namespace P1

open Model

/-! ### Replay facts -/

/-- One read observation, recorded at a `get` step or at a
`scan` step (one event per chain-read key of the range).
`anchor` is the creation-event id of the version the §3.2
walk stopped at — the visible version, or the deleted head
in the tombstone/self-deleter absent cases — and `none`
when the walk exhausted the chain (never-visible case).
`anchorCreator` is the anchor's creator (0 if no anchor). -/
structure ReadEvent where
  reader : TxId
  key : Key
  snap : Nat
  anchor : Option Nat
  anchorVisible : Bool
  anchorCreator : TxId
  deriving DecidableEq

/-- One `scan` step, for the predicate-antidependency
derivation: the keys of `[lo, hi)` that had chains at scan
time (`contentKeys`) and the keys the reader had staged
(`stagedKeys`) are recorded; every other in-range key was
read absent, by definition of the chain walk. -/
structure ScanEvent where
  reader : TxId
  lo : Key
  hi : Key
  snap : Nat
  contentKeys : List Key
  stagedKeys : List Key
  deriving DecidableEq

/-- What the replay accumulates over an execution. -/
structure Facts where
  /-- Commit sequence numbers, by transaction. -/
  commits : List (TxId × Nat)
  /-- Begin snapshots `S(T)`, by transaction. -/
  snaps : List (TxId × Nat)
  /-- Version-creation events `(id, key, creator)`, in
  creation order (appended as the replay proceeds). -/
  creations : List (Nat × Key × TxId)
  /-- Deleter marks `id ↦ deleter`, as they stand at the end
  of the replay (marks by aborted transactions cleared). -/
  marks : List (Nat × TxId)
  /-- Read observations. -/
  reads : List ReadEvent
  /-- Scan observations (for absent-key derivation). -/
  scans : List ScanEvent
  /-- The next creation-event id. -/
  nextId : Nat

/-- The empty fact record. -/
def emptyFacts : Facts where
  commits := []
  snaps := []
  creations := []
  marks := []
  reads := []
  scans := []
  nextId := 0

/-- The creator of a creation event (0 if unknown id). -/
def creOf (f : Facts) (id : Nat) : TxId :=
  go f.creations
where
  go : List (Nat × Key × TxId) → TxId
    | [] => 0
    | (i, _, c) :: rest => if i = id then c else go rest

/-- The key of a creation event. -/
def keyOfId (f : Facts) (id : Nat) : Option Key :=
  go f.creations
where
  go : List (Nat × Key × TxId) → Option Key
    | [] => none
    | (i, k, _) :: rest => if i = id then some k else go rest

/-- The deleter mark standing on a version (0 = no mark). -/
def delOf (f : Facts) (id : Nat) : TxId :=
  (alookup f.marks id).getD 0

/-- The live event-id chain of `k` in the replay's mirror
state (empty if the key has none). -/
def chainIds (ids : List (Key × List Nat)) (k : Key) : List Nat :=
  (alookup ids k).getD []

/-! ### The version-valued visibility walk

`Model.visibleVersion`'s control flow over event ids:
returns the anchor version's id and whether it was returned
as *visible* (`true`) or stopped the walk *absent* — the
reader's own delete mark, or an applying deleter mark
(`false`). `none` means the walk exhausted the chain. -/

/-- The §3.2 walk over an event-id chain. -/
def walkChain (status : List (TxId × TxStatus)) (snap self : TxId)
    (f : Facts) : List Nat → Option (Nat × Bool)
  | [] => none
  | id :: rest =>
    let c := creOf f id
    let d := delOf f id
    if d != 0 && d == self then some (id, false)
    else if creatorVisible status snap self c then
      if d == 0 then some (id, true)
      else if deleterApplies status snap d then some (id, false)
      else some (id, true)
    else walkChain status snap self f rest

/-- The read event for reader `T` at key `k` in pre-state
`s` (no staged entry for `k` — the caller checks). -/
def mkRead (s : State) (ids : List (Key × List Nat)) (f : Facts)
    (T : TxId) (k : Key) : ReadEvent :=
  let snap := snapshotOf s T
  match walkChain s.status snap T f (chainIds ids k) with
  | some (id, vis) => ⟨T, k, snap, some id, vis, creOf f id⟩
  | none => ⟨T, k, snap, none, false, 0⟩

/-- The fact update of an abort step: the aborting
transaction's created versions leave every id chain and its
deleter marks are cleared — `Model.eraseTxEffects` on
(creator, deleter) pairs. -/
def eraseFacts (ids : List (Key × List Nat)) (f : Facts) (T : TxId) :
    List (Key × List Nat) × Facts :=
  (ids.map (fun p => (p.1, (p.2).filter (fun id => creOf f id != T))),
   { f with marks := (f.marks.filter
      (fun p => p.2 != T && creOf f p.1 != T)) })

/-- The fact update of one step, computed from its
pre-state. Called only for steps `nextState` enables. -/
def stepFacts (s : State) (ids : List (Key × List Nat)) (f : Facts) :
    Label → List (Key × List Nat) × Facts
  | .begin T =>
    (ids, { f with snaps := aset f.snaps T s.commitSeq })
  | .commit T =>
    (ids, { f with commits := aset f.commits T (s.commitSeq + 1) })
  | .get T k _ =>
    match alookup (infoOf s T).staged k with
    | some _ => (ids, f)
    | none => (ids, { f with reads := f.reads ++ [mkRead s ids f T k] })
  | .scan T lo hi _ =>
    let info := infoOf s T
    let inR := fun k => decide (lo ≤ k ∧ k < hi)
    let contentKeys := (akeys s.content).filter inR
    let stagedKeys := (akeys info.staged).filter inR
    let cand := (contentKeys ++ stagedKeys).eraseDups
    let evs := cand.filterMap (fun k =>
      match alookup info.staged k with
      | some _ => none
      | none => some (mkRead s ids f T k))
    let sev : ScanEvent :=
      ⟨T, lo, hi, snapshotOf s T, contentKeys, stagedKeys⟩
    (ids, { f with reads := f.reads ++ evs, scans := f.scans ++ [sev] })
  | .applyWrite T k =>
    match alookup (infoOf s T).staged k with
    | some (some _) =>
      let id := f.nextId
      (aset ids k (id :: chainIds ids k),
       { f with creations := f.creations ++ [(id, k, T)],
                nextId := id + 1 })
    | some none =>
      match chainIds ids k with
      | [] => (ids, f)
      | headId :: _ => (ids, { f with marks := aset f.marks headId T })
    | none => (ids, f)
  | .abort T => eraseFacts ids f T
  | .timeoutAbort T => eraseFacts ids f T
  | .deadlockAbort T => eraseFacts ids f T
  | _ => (ids, f)

/-- Replay an execution's labels from the initial state,
accumulating facts. Stops at the first step `nextState`
does not enable (the facts of a non-execution are simply
unused — Theorem P1 quantifies over executions). -/
def traceFacts : State → List (Key × List Nat) → Facts →
    List Label → Facts
  | _, _, f, [] => f
  | s, ids, f, l :: ls =>
    match nextState s l with
    | none => f
    | some s' =>
      let (ids', f') := stepFacts s ids f l
      traceFacts s' ids' f' ls

/-- The facts of an execution (its label list). -/
def factsOf (ls : List Label) : Facts :=
  traceFacts initialState [] emptyFacts ls

/-! ### Vertices, csns, snapshots -/

/-- The committed transactions of the execution (the
graph's vertices). -/
def committedList (f : Facts) : List TxId :=
  f.commits.map Prod.fst

/-- Is `T` a vertex of `G(E)`? -/
def isVertex (f : Facts) (T : TxId) : Bool :=
  decide (T ∈ committedList f)

/-- `csn(T)`: `T`'s commit sequence number (0 if `T` did
not commit — vertices always have one). -/
def csnOf (f : Facts) (T : TxId) : Nat :=
  (alookup f.commits T).getD 0

/-- `S(T)`: `T`'s begin snapshot (0 if `T` never began). -/
def snapOf (f : Facts) (T : TxId) : Nat :=
  (alookup f.snaps T).getD 0

/-! ### Edge derivations over the facts -/

/-- The creation events of `k`, in creation order. -/
def keyCreations (f : Facts) (k : Key) : List (Nat × TxId) :=
  (f.creations.filter (fun e => e.2.1 == k)).map (fun e => (e.1, e.2.2))

/-- Every key any version was created on. -/
def creationKeys (f : Facts) : List Key :=
  (f.creations.map (fun e => e.2.1)).eraseDups

/-- The first committed creator in a creation sequence. -/
def firstCommittedIn (f : Facts) : List (Nat × TxId) → Option TxId
  | [] => none
  | (_, c) :: rest =>
    if decide (c ∈ committedList f) then some c
    else firstCommittedIn f rest

/-- The creator of the next version after event `id` in a
creation sequence, skipping versions whose creators did
not commit (§3.3's post-removal reading). -/
def nextAfterIn (f : Facts) (target : Nat) :
    List (Nat × TxId) → Option TxId
  | [] => none
  | (eid, _) :: rest =>
    if eid = target then firstCommittedIn f rest
    else nextAfterIn f target rest

/-- The first creator in a creation sequence that committed
with `csn > snap` (the never-visible case's target). -/
def firstAfterCsnIn (f : Facts) (snap : Nat) :
    List (Nat × TxId) → Option TxId
  | [] => none
  | (_, c) :: rest =>
    if decide (c ∈ committedList f) && csnOf f c > snap then some c
    else firstAfterCsnIn f snap rest

/-- Does any adjacent pair of a creation sequence satisfy
`p` on the (older, newer) creators? -/
def anyAdjPair (p : TxId → TxId → Bool) :
    List (Nat × TxId) → Bool
  | [] => false
  | [_] => false
  | e1 :: e2 :: rest => p e1.2 e2.2 || anyAdjPair p (e2 :: rest)

/-- Raw ww fact (before the vertex/distinctness checks):
`b` created the version immediately after `a`'s in some
key's committed creation order, or set a deleter mark on
a version `a` created. -/
def wwRaw (f : Facts) (a b : TxId) : Bool :=
  (creationKeys f).any (fun k =>
    anyAdjPair (fun x y => x == a && y == b)
      ((keyCreations f k).filter
        (fun e => decide (e.2 ∈ committedList f))))
  || f.marks.any (fun p => p.2 == b && creOf f p.1 == a)

/-- Raw wr fact: `b` observed a visible version created
by `a`. -/
def wrRaw (f : Facts) (a b : TxId) : Bool :=
  f.reads.any (fun ev =>
    ev.reader == b && ev.anchorVisible && ev.anchorCreator == a)

/-- Raw rw fact: `a` read a key whose next committed
version (after the anchor, or after `a`'s snapshot cut in
the never-visible case) was created by `b`, or whose
anchor version `b` delete-marked with a mark that does
not apply at `a`'s snapshot — gated on `anchorVisible`:
on a tombstone anchor (mark applying, or `a`'s own mark)
the deleter arm does not fire, since the absent
observation is a consequence of that delete (S0.4
amendment, see the module header). -/
def rwRaw (f : Facts) (a b : TxId) : Bool :=
  f.reads.any (fun ev =>
    ev.reader == a &&
      match ev.anchor with
      | some id =>
        (nextAfterIn f id (keyCreations f ev.key) == some b)
        || (ev.anchorVisible && delOf f id != 0 && delOf f id == b)
      | none =>
        firstAfterCsnIn f ev.snap (keyCreations f ev.key) == some b)
  || f.scans.any (fun sev =>
    sev.reader == a && (creationKeys f).any (fun k =>
      decide (sev.lo ≤ k ∧ k < sev.hi)
      && !(sev.contentKeys.contains k)
      && !(sev.stagedKeys.contains k)
      && firstAfterCsnIn f sev.snap (keyCreations f k) == some b))

/-! ### The graph `G(E)` -/

/-- ww edge: `b`'s version (creation or deleter mark)
immediately succeeds `a`'s version of some key. -/
def edgeWW (ls : List Label) (a b : TxId) : Bool :=
  let f := factsOf ls
  isVertex f a && isVertex f b && (a != b) && wwRaw f a b

/-- wr edge: `b` read a version created by `a`. -/
def edgeWR (ls : List Label) (a b : TxId) : Bool :=
  let f := factsOf ls
  isVertex f a && isVertex f b && (a != b) && wrRaw f a b

/-- rw antidependency: `a` read a key and `b` created the
next version after the one `a` observed (or delete-marked
the version `a` observed with a mark not applying at
`a`'s snapshot, or created the first version past `a`'s
snapshot cut when `a` observed absent). -/
def edgeRW (ls : List Label) (a b : TxId) : Bool :=
  let f := factsOf ls
  isVertex f a && isVertex f b && (a != b) && rwRaw f a b

/-- Any edge of `G(E)`. -/
def edgeAny (ls : List Label) (a b : TxId) : Bool :=
  edgeWW ls a b || edgeWR ls a b || edgeRW ls a b

/-! ### Cycles and dangerous structures -/

/-- Wrap-around adjacency of a vertex list: every
consecutive pair, including last-to-first, is an edge.
(Statement-level minimum for S0.5; the graph layer of
S3.1 builds on it.) -/
def adjWrapOk (adj : TxId → TxId → Bool) (cyc : List TxId) : Bool :=
  match cyc with
  | h :: _ :: _ => go adj h cyc
  | _ => false
where
  go (adj : TxId → TxId → Bool) (first : TxId) :
      List TxId → Bool
    | [x] => adj x first
    | x :: y :: rest => adj x y && go adj first (y :: rest)
    | [] => false

/-- A cycle in `G(E)`: a vertex list of length ≥ 2, all of
whose members are vertices, with wrap-around adjacency by
any edge type. -/
def IsCycle (ls : List Label) (cyc : List TxId) : Prop :=
  2 ≤ cyc.length
  ∧ (∀ v ∈ cyc, isVertex (factsOf ls) v = true)
  ∧ adjWrapOk (edgeAny ls) cyc = true

/-- A dangerous structure (§3.3): `Ta →rw Tb` and
`Tb →rw Tc`, with `Tc` the first of the three to commit
(least csn). No `Tc ≠ Ta` side condition (semantics F2 —
the canonical write-skew 2-cycle is the `Ta = Tc` case). -/
def IsDangerousStructure (ls : List Label)
    (Ta Tb Tc : TxId) : Prop :=
  let f := factsOf ls
  isVertex f Ta = true ∧ isVertex f Tb = true
  ∧ isVertex f Tc = true
  ∧ edgeRW ls Ta Tb = true ∧ edgeRW ls Tb Tc = true
  ∧ csnOf f Tc ≤ csnOf f Ta ∧ csnOf f Tc ≤ csnOf f Tb

/-- The triple `Ta, Tb, Tc` occurs as consecutive vertices
of the cycle, cyclically: contiguously in `cyc` extended
by its first two vertices (any occurrence in the extension
starts inside `cyc`, since the extension adds only two). -/
def InCycleTriple (cyc : List TxId) (Ta Tb Tc : TxId) : Prop :=
  ∃ pre post, cyc ++ cyc.take 2 = pre ++ [Ta, Tb, Tc] ++ post

/-- The cycle contains a dangerous structure. -/
def HasDangerousStructure (ls : List Label)
    (cyc : List TxId) : Prop :=
  ∃ Ta Tb Tc, IsDangerousStructure ls Ta Tb Tc
    ∧ InCycleTriple cyc Ta Tb Tc

/-- **Theorem P1 (the commissioned form, plan §3.3).**
For every execution of the model, every cycle in `G(E)`
contains a dangerous structure. Stated here; the proof is
Stage 3's (see the module header for the carriage
pattern). -/
def P1Statement : Prop :=
  ∀ (ls : List Label) (s : State), Execution ls s →
    ∀ cyc : List TxId, IsCycle ls cyc →
      HasDangerousStructure ls cyc

/-! ### Anomaly classification (§3.3) -/

/-- The keys `T` wrote in the execution: keys of versions
it created, and keys of versions it delete-marked. -/
def writeSetOf (f : Facts) (T : TxId) : List Key :=
  ((f.creations.filter (fun e => e.2.2 == T)).map (fun e => e.2.1)
    ++ (f.marks.filter (fun p => p.2 == T)).filterMap
        (fun p => keyOfId f p.1)).eraseDups

/-- Did `T` read key `k` in the execution — by `get`, or
by a `scan` whose range covers `k` (and which `T` did not
have staged)? -/
def ReadKey (f : Facts) (T : TxId) (k : Key) : Prop :=
  (∃ ev ∈ f.reads, ev.reader = T ∧ ev.key = k)
  ∨ (∃ sev ∈ f.scans, sev.reader = T ∧ sev.lo ≤ k ∧ k < sev.hi
      ∧ k ∉ sev.stagedKeys)

/-- The write-skew *shape* on a dangerous structure's
middle and last transactions (§3.3's A5B form): `Tb` and
`Tc` are both writers with disjoint write sets, `Tc`
writes a key `Tb` read, and `Tb` writes a key `Tc` read. -/
def WriteSkewShape (ls : List Label) (Tb Tc : TxId) : Prop :=
  let f := factsOf ls
  (∀ k, k ∈ writeSetOf f Tb → k ∉ writeSetOf f Tc)
  ∧ (∃ k ∈ writeSetOf f Tc, ReadKey f Tb k)
  ∧ (∃ k ∈ writeSetOf f Tb, ReadKey f Tc k)

/-- A dangerous structure of the write-skew shape. -/
def IsWriteSkew (ls : List Label) (Ta Tb Tc : TxId) : Prop :=
  IsDangerousStructure ls Ta Tb Tc ∧ WriteSkewShape ls Tb Tc

/-- A dangerous structure not of the write-skew shape
(§3.3: the antidependency chain runs through the middle
transaction's snapshot reads being overtaken by `Tc`'s
commit). -/
def IsReadSkew (ls : List Label) (Ta Tb Tc : TxId) : Prop :=
  IsDangerousStructure ls Ta Tb Tc ∧ ¬ WriteSkewShape ls Tb Tc

/-! ### Falsification-record vocabulary (historical)

The definition below is **not** part of Theorem P1's
statement. It is retained, per plan §3.3, only as the
vocabulary of the pre-FCW falsification record: under the
FCW guard no execution of the model produces one (that is
the (FCW) fact of §6.1.5, Stage 3's to prove). -/

/-- **Interposition edge (historical — the pre-FCW
design).** A ww edge `a →ww b` with `csn(a) > S(b)`: `b`
superseded a version whose creator committed after `b`'s
snapshot was taken. -/
def InterpositionEdge (ls : List Label) (a b : TxId) : Bool :=
  edgeWW ls a b && decide (snapOf (factsOf ls) b < csnOf (factsOf ls) a)

/-! ### Smoke checks

The graph computes: these are decided by the kernel
against the replay, in Stage 0's probe style. -/

/-- The model core's smoke execution, extended with 2's
commit so both transactions are vertices: 1 writes and
commits, 2 reads the committed value and commits — a wr
edge, and no ww or rw edge. -/
def smokeLs : List Label :=
  [.begin 1, .acquire 1 7, .stage 1 7 ⟨#[65]⟩, .applyWrite 1 7,
   .commit 1, .begin 2, .get 2 7 (some ⟨#[65]⟩), .commit 2]

example : edgeWR smokeLs 1 2 = true := rfl
example : edgeWW smokeLs 1 2 = false := rfl
example : edgeRW smokeLs 1 2 = false := rfl

/-- The canonical write-skew execution (design §2's shape,
with absent reads): 1 and 2 begin on the same snapshot,
each reads the key the other then writes, both commit.
Two rw antidependencies close a 2-cycle, which is a cycle
of `G(E)` and contains a dangerous structure with
`Ta = Tc` — the F2 case. -/
def skewLs : List Label :=
  [.begin 1, .begin 2,
   .get 1 20 none, .get 2 10 none,
   .acquire 1 10, .stage 1 10 ⟨#[1]⟩, .applyWrite 1 10,
   .acquire 2 20, .stage 2 20 ⟨#[2]⟩, .applyWrite 2 20,
   .commit 1, .commit 2]

example : edgeRW skewLs 1 2 = true := rfl
example : edgeRW skewLs 2 1 = true := rfl

example : IsCycle skewLs [1, 2] :=
  ⟨by decide, by decide, by decide⟩

example : HasDangerousStructure skewLs [1, 2] :=
  ⟨1, 2, 1,
   ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩,
   [], [2], rfl⟩

end P1
