/-
  Search — exhaustive cycle-form pinning over tiny executions
  (PROOF-PLAN.md §3.3, TODO-PROOF.md S0.4).

  The search checks, for every execution it enumerates of the
  FCW-guarded model: **every cycle of `G(E)` contains a
  dangerous structure** — the commissioned form of Theorem P1,
  pinned by exhaustive search before Stage 3 proves it.
  (The edge functions are `P1Statement`'s, including the
  Gate 0 amendment of `rwRaw`'s deleter arm — the first
  search run falsified the unamended arm; see
  `Proofs/Pinning.lean` artefact 4 and TODO-PROOF.md S0.4.)

  ## Method

  Breadth-first exploration over *nodes* `(s, ids, f)`: a
  model state, the replay's live event-id chains, and the
  replay facts (`P1.Facts`), stepped in lockstep by
  `Model.nextState` and `P1.stepFacts` — so a node's facts are
  exactly `P1.factsOf` of its label history, and the graph
  checked at each node is the graph `P1Statement` defines.
  Every BFS node is itself an execution (its history), so the
  property is checked at every node. A compiled driver (see
  "Reproduction" below) runs the BFS; this file carries the
  pure machinery and the scope record.

  Cycles are enumerated as *simple* cycles (vertex lists with
  distinct entries, lengths `2 … |V|`). That suffices for the
  statement-level `P1.IsCycle`, whose lists may repeat
  vertices: in any wrap-adjacent list of length ≥ 2 over the
  vertices (no self-edges exist), a first-return segment is a
  simple cycle whose vertices are cyclically consecutive in
  the original list, and a dangerous structure of that segment
  — a cyclically consecutive rw–rw triple with least csn —
  is a cyclically consecutive triple of the original list,
  hence an `InCycleTriple` of it. So if some `IsCycle` list
  had no dangerous structure, a simple cycle in the search's
  enumeration would have none either.

  ## Scope of the enumeration (what "exhaustive" covers)

  - Worker transactions `1 … 4` and one genesis setup
    transaction `9` that writes a subset of the keys and
    commits first (the design's genesis versions, "committed
    at csn 1"). Initial nodes: the empty execution plus every
    genesis subset.
  - Keys: the configuration's key list (runs used `≤ 4`).
  - Label alphabet generated per node: `begin`, `get`,
    `scan` (full range `[0, maxKey+1)` only), `acquire`,
    `stage` (one fixed value per transaction, `⟨#[10+T]⟩`),
    `stageDelete`, `applyWrite`, `commit`, `abort`.
  - Depth: a configured bound on the label count.

  ## Exclusions and prunes (with the reason each is safe)

  - `timeoutAbort` / `deadlockAbort` are never generated:
    both have exactly `abort`'s effect (`Model.abortEffect`)
    and are enabled only in states where `abort` is enabled,
    so every state — and every fact evolution — reachable
    through them is reachable through `abort`.
  - `dropOutcome` and the collection-round labels are never
    generated. They are graph-neutral here: the committed
    arm's side condition (`csn ≤ horizon`) makes a dropped
    outcome indistinguishable from `committed csn` to every
    active or future reader and to the FCW guard (all such
    readers have `snap ≥ csn`, where `unknown` ≙ committed
    at 0 gives the same `creatorVisible` / `deleterApplies` /
    `committedAfter` answers); the aborted arm names a
    transaction whose versions and marks were already erased
    by its abort step, so no chain entry refers to it. The
    collection bookkeeping (rounds, deferrals, tickets) is
    read by no other step, and is constant (initial values)
    under the generated alphabet. (The general preservation
    lemma is S2.4's proof obligation; the search's claim is
    scoped to the alphabet above.)
  - Counters (`opCount` / `updateCount` / `lockCount`) are
    excluded from the visited-state key: under this alphabet
    their only consumer is `victimOk`, which gates only the
    excluded `deadlockAbort`. Two nodes differing only in
    counters have identical graph futures.
  - Full-range scans dominate narrower ones for edge
    generation: a narrower scan's read events are among the
    full-range scan's (same anchors), and its absent-key rw
    derivations are a subset (same `firstAfterCsnIn` targets
    over a smaller range).
  - A `get` whose read event is already recorded (same
    reader, key, snapshot, anchor) is pruned: the duplicate
    event changes no edge predicate (all are `any`-queries
    over the read list), and the step's only other effect is
    `opCount`. A `get` of a key the reader has staged is
    pruned likewise (it records no event at all). A `scan`
    whose scan event and read events are all already recorded
    is pruned on the same grounds. Re-staging the identical
    staged entry (put value or delete) is pruned: the overlay
    is unchanged and only `opCount` moves.
  - Staged values are fixed per transaction: values never
    influence step enabling or any edge predicate — read
    observations are determined by the state — except that
    distinct writers' versions carry distinct values, which
    the per-transaction constant preserves.

  ## The visited-state key

  BFS runs over *canonical* nodes (`canonNode`): creation
  events are renumbered key-major (keys ascending, creations
  in creation order within a key) with id chains, marks, and
  read anchors remapped consistently. The graph depends on
  creation order only per key, and every other use of an
  event id is renaming-invariant, so canonicalisation
  preserves the graph and commutes with stepping — while
  merging interleavings that differ only in the cross-key
  order of creations.

  `encNode` encodes the graph-relevant projection of a node
  as a `List Nat`: content (chains intact, association lists
  sorted by key), status, `commitSeq`, locks, waiting,
  per-transaction snapshot + staged overlay (counters
  excluded, above), the registry as a set, the id chains, and
  the facts (creations sorted by event id — per-key creation
  order is preserved, as ids increase with creation; reads
  and scans packed to single `Nat`s and sorted — both are
  consumed as sets by the edge predicates). Every consumer of
  the omitted or reordered components is order-insensitive
  or excluded above, so nodes with equal keys have equal
  graph futures. Packed read/scan codes use digit base `64`
  and key bitmasks; sound while every packed field is
  `< 64` and keys are `< 32` — the search's bounds (depth
  `≤ 60`, keys `≤ 4`, readers `≤ 9`) respect this with room
  to spare (the packing is a visited-set key only; a
  collision there could only merge nodes, and the field
  bounds rule collisions out in scope).

  ## Reproduction

  The BFS driver is a scratch executable (not part of the
  library): a `SearchMain.lean` with `main` running
  `Search.searchMain`-style loops over the configurations,
  wired as a temporary `lean_exe` in the lakefile, built with
  `lake build jomodb-search` and run with output to a log
  file. The exact configurations and the measured counts are
  recorded in TODO-PROOF.md at S0.4. Kernel evaluation of the
  BFS was not attempted: the node count is in the millions
  and each node replays association-list operations — the
  compiled route is the one that completes; the pinned
  artefacts of `Proofs/Pinning.lean` are the kernel-checked
  part.
-/

import Proofs.P1Statement

namespace Search

open Model P1

/-! ### Facts-based graph checks -/

/-- ww edge, computed from accumulated facts (the
`factsOf`-based `P1.edgeWW` without the replay). -/
def edgeWWF (f : Facts) (a b : TxId) : Bool :=
  isVertex f a && isVertex f b && (a != b) && wwRaw f a b

/-- wr edge, from facts. -/
def edgeWRF (f : Facts) (a b : TxId) : Bool :=
  isVertex f a && isVertex f b && (a != b) && wrRaw f a b

/-- rw edge, from facts. -/
def edgeRWF (f : Facts) (a b : TxId) : Bool :=
  isVertex f a && isVertex f b && (a != b) && rwRaw f a b

/-- Any edge, from facts. -/
def edgeAnyF (f : Facts) (a b : TxId) : Bool :=
  edgeWWF f a b || edgeWRF f a b || edgeRWF f a b

/-- The dangerous-structure predicate as a `Bool` over
facts (the `≤` form of `P1.IsDangerousStructure`). -/
def dangerousF (f : Facts) (Ta Tb Tc : TxId) : Bool :=
  isVertex f Ta && isVertex f Tb && isVertex f Tc
    && edgeRWF f Ta Tb && edgeRWF f Tb Tc
    && decide (csnOf f Tc ≤ csnOf f Ta)
    && decide (csnOf f Tc ≤ csnOf f Tb)

/-- Does the cycle (a vertex list) contain a dangerous
structure — some cyclically consecutive triple of it is
one? Mirrors `P1.HasDangerousStructure` over the facts. -/
def hasDSF (f : Facts) (cyc : List TxId) : Bool :=
  go (cyc ++ cyc.take 2)
where
  go : List TxId → Bool
    | a :: b :: c :: rest => dangerousF f a b c || go (b :: c :: rest)
    | _ => false

/-- All sequences of `n` distinct elements of `V`. -/
def seqsOf (V : List TxId) : Nat → List (List TxId)
  | 0 => [[]]
  | n + 1 => V.flatMap (fun v =>
      (seqsOf (V.erase v) n).map (fun rest => v :: rest))

/-- Adjacency lookup in a precomputed edge matrix. -/
def adjOf (em : List (TxId × TxId × Bool)) (a b : TxId) : Bool :=
  match em.find? (fun p => p.1 == a && p.2.1 == b) with
  | some p => p.2.2
  | none => false

/-- The verdict for one execution's facts: `(ok, hasCycle)`
— `ok` is false iff some simple cycle of the graph has no
dangerous structure; `hasCycle` records non-vacuity. -/
def verdictF (f : Facts) : Bool × Bool :=
  let V := committedList f
  let em := (V.flatMap (fun a => V.map (fun b => (a, b)))).map
    (fun p => (p.1, p.2, edgeAnyF f p.1 p.2))
  let adj := adjOf em
  let cycles := (List.range' 2 (V.length - 1)).flatMap
    (fun len => (seqsOf V len).filter (fun cyc => adjWrapOk adj cyc))
  (cycles.all (fun cyc => hasDSF f cyc), !cycles.isEmpty)

/-- The verdict for a label list, via the replay (used for
spot checks; the BFS accumulates facts incrementally). -/
def verdictOf (ls : List Label) : Bool × Bool := verdictF (factsOf ls)

/-! ### Nodes and stepping -/

/-- One BFS node: the model state, the replay's live id
chains, the accumulated facts, and the label history
(reversed) that reaches it. -/
structure Node where
  s : State
  ids : List (Key × List Nat)
  f : Facts
  hist : List Label

/-- The empty node (the empty execution). -/
def emptyNode : Node := ⟨initialState, [], emptyFacts, []⟩

/-- One lockstep step of a node (model step + fact update),
or `none` when the label is not enabled. -/
def stepNode (n : Node) (l : Label) : Option Node :=
  match nextState n.s l with
  | none => none
  | some s' =>
    let (ids', f') := stepFacts n.s n.ids n.f l
    some ⟨s', ids', f', l :: n.hist⟩

/-- Run a label list from a node, if every step is enabled. -/
def runNode (n : Node) : List Label → Option Node
  | [] => some n
  | l :: ls => (stepNode n l).bind (fun n' => runNode n' ls)

/-- Zip a list with consecutive indices from `start`. -/
def enumFrom (start : Nat) : List α → List (Nat × α)
  | [] => []
  | x :: xs => (start, x) :: enumFrom (start + 1) xs

/-- Canonicalise a node by renumbering its creation events:
keys in ascending order, creations of each key in creation
order, new ids `0, 1, …` — with the id chains, the deleter
marks, and the read anchors remapped consistently. The
graph of a node depends on creation order only per key
(`keyCreations` filters the creation list per key), and
every other use of an event id (`creOf`, `keyOfId`, `delOf`,
chain membership) is invariant under a consistent renaming,
so a node and its canonical form have the same graph and
their successors canonicalise identically. BFS therefore
runs over canonical nodes: interleavings that differ only
in the cross-key order of creations merge. -/
def canonNode (n : Node) : Node :=
  let ks := sortKeys (creationKeys n.f)
  let perKey : List (Key × List (Nat × TxId)) :=
    ks.map (fun k => (k, keyCreations n.f k))
  let oldIds : List Nat :=
    List.flatMap (fun p => p.2.map (fun e => e.1)) perKey
  let remap : List (Nat × Nat) :=
    (enumFrom 0 oldIds).map (fun p => (p.2, p.1))
  let newId := fun id => (alookup remap id).getD id
  let creations : List (Nat × Key × TxId) :=
    (enumFrom 0 (List.flatMap (fun p => p.2.map (fun e => (p.1, e.2))) perKey)).map
      (fun q => (q.1, q.2.1, q.2.2))
  let ids' := n.ids.map (fun p => (p.1, p.2.map newId))
  let marks' := n.f.marks.map (fun p => (newId p.1, p.2))
  let reads' := n.f.reads.map (fun ev =>
    { ev with anchor := ev.anchor.map newId })
  let f' : Facts := { n.f with creations := creations, marks := marks', reads := reads', nextId := creations.length }
  ⟨n.s, ids', f', n.hist⟩

/-! ### The canonical visited-state key -/

/-- Wrap a section with its length, so sections concatenate
unambiguously. -/
def sec (l : List Nat) : List Nat := l.length :: l

/-- Insertion of a pair into a key-sorted association list. -/
def insPair {β : Type} (p : Nat × β) : List (Nat × β) → List (Nat × β)
  | [] => [p]
  | q :: qs => if p.1 ≤ q.1 then p :: q :: qs else q :: insPair p qs

/-- Sort an association list by key. -/
def sortPairs {β : Type} (l : List (Nat × β)) : List (Nat × β) :=
  l.foldr insPair []

/-- Encode a `Nat`-valued association list, key-sorted. -/
def encNatPairs (l : List (Nat × Nat)) : List Nat :=
  (sortPairs l).flatMap (fun p => [p.1, p.2])

/-- Encode a byte value (size-prefixed bytes). -/
def encValue (v : Value) : List Nat :=
  v.size :: v.data.toList.map (fun b => b.toNat)

/-- Encode an outcome. -/
def encStatus : TxStatus → List Nat
  | .active => [0]
  | .committed csn => [1, csn]
  | .aborted => [2]
  | .unknown => [3]

/-- Encode one version (its chain position is carried by
the enclosing chain's order). -/
def encVersion (v : Version) : List Nat :=
  v.creator :: v.deleter :: encValue v.value

/-- Encode the content: key-sorted, chains in order. -/
def encContent (c : List (Key × List Version)) : List Nat :=
  (sortPairs c).flatMap (fun p =>
    p.1 :: (p.2).length :: (p.2).flatMap encVersion)

/-- Encode the status table. -/
def encStatusTable (t : List (TxId × TxStatus)) : List Nat :=
  (sortPairs t).flatMap (fun p => p.1 :: encStatus p.2)

/-- Encode a staged overlay. -/
def encStaged (st : List (Key × Option Value)) : List Nat :=
  (sortPairs st).flatMap (fun p => p.1 ::
    match p.2 with
    | none => [0]
    | some v => 1 :: encValue v)

/-- Encode the graph-relevant projection of a state
(snapshot + staged overlay per transaction; counters and
collection bookkeeping excluded — see the module header). -/
def encState (s : State) : List Nat :=
  sec (encContent s.content)
  ++ sec (encStatusTable s.status)
  ++ sec [s.commitSeq]
  ++ sec (encNatPairs s.locks)
  ++ sec (encNatPairs s.waiting)
  ++ sec ((sortPairs s.infos).flatMap
      (fun p => p.1 :: p.2.snapshot :: encStaged p.2.staged))
  ++ sec (sortKeys s.registry)

/-- Encode the live id chains. -/
def encIds (ids : List (Key × List Nat)) : List Nat :=
  (sortPairs ids).flatMap (fun p => p.1 :: (p.2).length :: p.2)

/-- Pack a read event into one `Nat` (digit base `64`;
sound while every field is `< 64` — in search scope:
readers `≤ 9`, keys `≤ 4`, snapshots and event ids bounded
by the depth bound `≤ 60`). -/
def packRead (ev : ReadEvent) : Nat :=
  let B := 64
  let anchorCode := match ev.anchor with
    | none => 0
    | some id => id + 1
  (((((ev.reader * B + ev.key) * B + ev.snap) * B + anchorCode) * 2
    + (if ev.anchorVisible then 1 else 0)) * B + ev.anchorCreator)

/-- A key set as a bitmask (keys `< 32` in search scope). -/
def maskOf (ks : List Key) : Nat :=
  ks.foldl (fun m k => m + 2 ^ k) 0

/-- Pack a scan event into one `Nat` (digit base `64`;
the key masks are `< 64` for keys `≤ 4`). -/
def packScan (sev : ScanEvent) : Nat :=
  let B := 64
  ((((sev.reader * B + sev.lo) * B + sev.hi) * B + sev.snap) * B
    + maskOf sev.contentKeys) * B + maskOf sev.stagedKeys

/-- Encode the facts (creations by event id; reads and
scans as sorted packed codes). -/
def encFacts (f : Facts) : List Nat :=
  sec (encNatPairs f.commits)
  ++ sec (encNatPairs f.snaps)
  ++ sec (List.flatMap (fun p => [p.1, p.2.1, p.2.2])
      (sortPairs (f.creations.map (fun e => (e.1, (e.2.1, e.2.2))))))
  ++ sec (encNatPairs f.marks)
  ++ sec (sortKeys (f.reads.map packRead))
  ++ sec (sortKeys (f.scans.map packScan))
  ++ sec [f.nextId]

/-- The visited-state key of a node. -/
def encNode (n : Node) : List Nat :=
  sec (encState n.s) ++ sec (encIds n.ids) ++ sec (encFacts n.f)

/-- A rolling hash of a key (bucket index only; equality in
the bucket is exact). Fixed-width arithmetic: this is a
performance-critical fold over every generated successor. -/
def hashKey (key : List Nat) : UInt64 :=
  key.foldl (fun h x => h * 1099511628211 + x.toUInt64 + 97)
    1469598103934665603

/-! ### The label generator -/

/-- Search configuration: worker transactions, keys, and
the depth bound (total label count, genesis included). -/
structure Cfg where
  txs : List TxId
  keys : List Key
  maxDepth : Nat

/-- The fixed staged value of transaction `T`. -/
def stageVal (T : TxId) : Value := ⟨#[(10 + T).toUInt8]⟩

/-- The genesis value. -/
def genesisVal : Value := ⟨#[90]⟩

/-- All subsets of a list. -/
def subsets : List α → List (List α)
  | [] => [[]]
  | x :: xs => subsets xs ++ (subsets xs).map (x :: ·)

/-- The genesis prefix for a key subset: transaction `9`
writes each key of the subset and commits. -/
def genesisLabels (sub : List Key) : List Label :=
  [.begin 9]
  ++ sub.flatMap (fun k => [.acquire 9 k, .stage 9 k genesisVal,
      .applyWrite 9 k])
  ++ [.commit 9]

/-- The initial nodes: the empty execution and one per
nonempty genesis subset. -/
def initialNodes (cfg : Cfg) : List Node :=
  emptyNode :: ((subsets cfg.keys).filterMap (fun sub =>
    if sub.isEmpty then none
    else runNode emptyNode (genesisLabels sub)))

/-- The candidate labels at a node (the step function
filters the disabled ones; see the module header for the
alphabet, the exclusions, and the prunes). -/
def genLabels (cfg : Cfg) (n : Node) : List Label :=
  let s := n.s
  let hi := (cfg.keys.foldl max 0) + 1
  cfg.txs.flatMap (fun T =>
    let base : List Label := [.begin T]
    if !(isActive s T) then base else
    let info := infoOf s T
    let gets := cfg.keys.filterMap (fun k =>
      if (alookup info.staged k).isSome then none
      else
        let ev := mkRead s n.ids n.f T k
        if decide (ev ∈ n.f.reads) then none
        else some (.get T k (readKey s T k)))
    let scanCand : List Label :=
      let inR := fun k => decide (0 ≤ k ∧ k < hi)
      let contentKeys := (akeys s.content).filter inR
      let stagedKeys := (akeys info.staged).filter inR
      let cand := (contentKeys ++ stagedKeys).eraseDups
      let evs := cand.filterMap (fun k =>
        match alookup info.staged k with
        | some _ => none
        | none => some (mkRead s n.ids n.f T k))
      let sevExists := n.f.scans.any (fun sev =>
        sev.reader == T && sev.lo == 0 && sev.hi == hi
          && sev.snap == snapshotOf s T
          && decide (sev.contentKeys = contentKeys)
          && decide (sev.stagedKeys = stagedKeys))
      if sevExists && evs.all (fun ev => decide (ev ∈ n.f.reads))
      then []
      else [.scan T 0 hi (scanResult s T 0 hi)]
    let acquires := cfg.keys.map (fun k => .acquire T k)
    let stages := cfg.keys.filterMap (fun k =>
      if alookup info.staged k = some (some (stageVal T)) then none
      else some (.stage T k (stageVal T)))
    let stageDeletes := cfg.keys.filterMap (fun k =>
      if alookup info.staged k = some none then none
      else some (.stageDelete T k))
    let applies := (akeys info.staged).map (fun k => .applyWrite T k)
    base ++ gets ++ scanCand ++ acquires ++ stages
      ++ stageDeletes ++ applies ++ [.commit T, .abort T])

/-- A printable form of a label (for search logs and
counterexample histories). -/
def labelStr : Label → String
  | .begin T => s!"begin {T}"
  | .get T k v => s!"get {T} {k} {v.map (·.data.toList.map (·.toNat))}"
  | .scan T lo hi r =>
      s!"scan {T} [{lo},{hi}) {r.map (fun p => (p.1, p.2.data.toList.map (·.toNat)))}"
  | .stage T k v => s!"stage {T} {k} {v.data.toList.map (·.toNat)}"
  | .stageDelete T k => s!"stageDelete {T} {k}"
  | .acquire T k => s!"acquire {T} {k}"
  | .applyWrite T k => s!"applyWrite {T} {k}"
  | .commit T => s!"commit {T}"
  | .abort T => s!"abort {T}"
  | .timeoutAbort T => s!"timeoutAbort {T}"
  | .deadlockAbort T => s!"deadlockAbort {T}"
  | .dropOutcome T => s!"dropOutcome {T}"
  | .beginCollectionRound => "beginCollectionRound"
  | .completeCollectionPass => "completeCollectionPass"
  | .recordDeferral T m => s!"recordDeferral {T} {m}"
  | .issueTicket m => s!"issueTicket {m}"
  | .retireTicket m => s!"retireTicket {m}"

/-- A printable history (in execution order). -/
def histStr (n : Node) : String :=
  ", ".intercalate (n.hist.reverse.map labelStr)

/-! ### Spot checks

The graph machinery computes on the landed statement's own
examples: the write-skew execution's only cycle is its
2-cycle, which has a dangerous structure; the smoke
execution is acyclic. -/

example : verdictOf P1.skewLs = (true, true) := rfl
example : verdictOf P1.smokeLs = (true, false) := rfl

end Search
