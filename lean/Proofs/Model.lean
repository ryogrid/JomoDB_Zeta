/-
  Model — the abstract execution model for P1 (PROOF-PLAN.md
  §3.1–§3.2, TODO-PROOF.md S0.3).

  A pure state machine over a `State` whose every component is
  a finite association list (never a bare function), with
  `Bool`-valued side conditions throughout and structural
  recursion only — no `partial def` anywhere (plan §3.1,
  feasibility F-4/F-18/F-20). Executions can therefore be *run*
  by the kernel, which Stage 0's probes and exhaustive searches
  rely on.

  ## Representation choices (where the plan left room)

  - **`Step` via a total step function.** `nextState : State →
    Label → Option State` computes the unique successor of a
    labelled step, or `none` when the step is not enabled;
    `Step s l s'` is *defined* as `nextState s l = some s'`,
    which makes `Step` decidable by construction
    (`inferInstance`) and executions decidable/runnable via
    `runFrom`. The plan's reason for preferring an inductive
    relation — invariant induction wants each case's hypotheses
    in the constructor — is served instead by `nextState`'s
    equation lemmas: casing on the label and unfolding exposes
    exactly the guard that was checked. This is the choice the
    S0.3 brief sanctions ("keeps `Step` decidable and the
    definitions executable").
  - **TxId `0` is the sentinel.** It is the genesis creator and
    the "no deleter" mark, and names no transaction: `begin`
    requires a nonzero ID that has never been used — IDs are
    single-use, as in the implementation's allocator.
  - **Burned IDs (S2.1 amendment, Ryo's decision
    2026-12-05).** As first formalised, `begin`'s freshness
    test was state-local (no entry in `status` or `infos`,
    not in the registry), and `dropOutcome` erases exactly
    that evidence — so a dropped ID could begin a second
    episode while its first episode's versions were still in
    the chains, falsifying design invariant 4 for the model
    (pinned counterexample, now historical, in
    `Proofs/WellFormed.lean`). The implementation's
    allocator is monotone (IDs are never reused), so the
    state now carries a `burned` component — every ID ever
    begun — which `begin` consults and no step erases. The
    older state-local tests are retained (they are implied
    by `T ∉ burned` in well-formed states, via the
    burned-coherence component of `WellFormed`).
  - **A waiting transaction takes no steps** except the grant
    of the key it waits on (`acquire` of that same key, only
    once grantable), `timeoutAbort`, `deadlockAbort`, and plain
    `abort`. All other labels check `¬ waiting`.
  - **`commit` requires an empty staged overlay.** Deferred
    (commit-phase) writes are applied by explicit `applyWrite`
    steps before `commit`, mirroring the implementation, whose
    commit phase applies the deferred entries before
    publication; an FCW failure at that point is the `abort`
    path, not a `commit`. Unapplied staged writes are never
    silently dropped.
  - **`applyWrite` for a delete** on an empty chain consumes
    the staged delete and changes nothing (there is no head to
    mark). On a head whose deleter mark is neither absent nor
    `T`'s own the step is disabled: under the key lock such a
    mark can only be a committed tombstone (an aborted mark is
    erased by `abort`, an active foreign mark would need the
    lock), and re-marking a tombstone with a later deleter
    would change other snapshots' answers, so the model has no
    such behaviour (the implementation reports NotFound when
    the delete is staged, before this can arise).
  - **Deferral draining.** `deferralsDrained` compares every
    deferral recorded for the ID against the oldest *active*
    op ticket; when no ticket is active the deferrals have
    drained by definition (no operation is in flight that a
    deferred release must wait for).
  - **`recordDeferral`** requires the ID to be in the
    round-start aborted set and the ticket to be currently
    active — the two facts the implementation's recording site
    (vacuum's batch release during a collection round) has.
  - **Streaming (OD-P3).** `stream_put` is modelled as `stage`
    (its lock discipline and publication are identical, and the
    `applyWrite` FCW guard subsumes design `09`'s open-time
    check — plan §3.1); stream reads are `get`/`scan`. The
    one-open-stream exclusion is an API discipline with no
    isolation content, so the model carries no stream state.
  - **Counters.** `opCount` counts `get`/`scan`/`stage`/
    `stageDelete`/`applyWrite`; `updateCount` counts
    `applyWrite` (the update records the deadlock detector
    weighs); `lockCount` counts fresh lock grants (a no-op
    re-acquisition does not increment it).
-/

namespace Model

/-- Transaction identifiers. `0` is the sentinel (genesis
creator / no deleter); `begin` requires a nonzero ID that
is not in the burned set (never begun before). -/
abbrev TxId := Nat

/-- Keys, ordered; scans range over `[lo, hi)`. -/
abbrev Key := Nat

/-- Values, as in the design's version cells. -/
abbrev Value := ByteArray

/-- One version in a key's chain (newest first): its creator,
its deleter (`0` = no delete mark), and its value. -/
structure Version where
  creator : TxId
  deleter : TxId
  value : Value
  deriving DecidableEq

/-- A transaction's recorded outcome. `unknown` is the reading
of an absent status entry — and of a dropped outcome — and
counts as committed at sequence 0 (plan §3.1). -/
inductive TxStatus where
  | active
  | committed (csn : Nat)
  | aborted
  | unknown
  deriving DecidableEq, Repr

/-- Per-transaction bookkeeping: the snapshot `S(T)`, the
staged-write overlay (read-your-writes; a staged `none` is a
staged delete — the deferred and chain-resident forms of the
implementation collapse to this logical effect), and the
counters the deadlock detector's victim criteria read. -/
structure TxInfo where
  snapshot : Nat
  staged : List (Key × Option Value)
  opCount : Nat
  updateCount : Nat
  lockCount : Nat
  deriving DecidableEq

/-! ### Association-list primitives

Every state component is a finite association list; these are
the only lookup/update operations, all structural. -/

/-- Lookup in an association list. -/
def alookup {α β : Type} [DecidableEq α] : List (α × β) → α → Option β
  | [], _ => none
  | (a, b) :: t, x => if a = x then some b else alookup t x

/-- Replace the entry for a key, or append it if absent. -/
def aset {α β : Type} [DecidableEq α] : List (α × β) → α → β → List (α × β)
  | [], x, b => [(x, b)]
  | (a, b) :: t, x, b' => if a = x then (a, b') :: t else (a, b) :: aset t x b'

/-- Remove every entry for a key. -/
def aremove {α β : Type} [DecidableEq α] : List (α × β) → α → List (α × β)
  | [], _ => []
  | (a, b) :: t, x => if a = x then aremove t x else (a, b) :: aremove t x

/-- The keys of an association list. -/
def akeys {α β : Type} : List (α × β) → List α
  | [] => []
  | (a, _) :: t => a :: akeys t

/-! ### State -/

/-- The model's state (plan §3.1). The last four components
are collection-round bookkeeping that exists only to carry
the aborted arm of `dropOutcome`'s side conditions; no other
step reads them. -/
structure State where
  /-- Per key, the version chain (newest first). -/
  content : List (Key × List Version)
  /-- Outcome table; an absent ID reads as `unknown`. -/
  status : List (TxId × TxStatus)
  /-- The publication counter. -/
  commitSeq : Nat
  /-- Exclusive key-lock holders. -/
  locks : List (Key × TxId)
  /-- Blocked lock acquisitions: `T ↦ k` means `T` waits for
  the holder of `k`. -/
  waiting : List (TxId × Key)
  /-- Per-transaction info (`S(T)`, staged overlay, counters). -/
  infos : List (TxId × TxInfo)
  /-- The active-transaction registry (bounded by `begin`). -/
  registry : List TxId
  /-- Collection round: the aborted set snapshotted at round
  start. -/
  roundAborted : List TxId
  /-- Collection round: a complete pass over `roundAborted`
  has run. -/
  passComplete : Bool
  /-- Batch-release deferral points recorded per aborted ID
  (a list of pairs: several deferrals per ID are allowed). -/
  deferrals : List (TxId × Nat)
  /-- The currently active op tickets. -/
  tickets : List Nat
  /-- Every ID ever begun (the burned set). The
  implementation's allocator is monotone — an ID, once
  begun, is never begun again — and this component is the
  state's memory of that fact: `begin` requires the ID to
  be absent here, and no step (in particular
  `dropOutcome`) erases it. Added by the S2.1 amendment
  (Ryo's decision, 2026-12-05); see the module header. -/
  burned : List TxId
  deriving DecidableEq

/-- The initial state: empty content, `commitSeq = 0`, no
transactions (plan §3.1). -/
def initialState : State where
  content := []
  status := []
  commitSeq := 0
  locks := []
  waiting := []
  infos := []
  registry := []
  roundAborted := []
  passComplete := false
  deferrals := []
  tickets := []
  burned := []

/-! ### State accessors -/

/-- The recorded outcome of `T`; absent reads as `unknown`
(committed at 0). -/
def statusOf (s : State) (T : TxId) : TxStatus :=
  (alookup s.status T).getD .unknown

/-- The bookkeeping of `T`; a default (snapshot 0, nothing
staged) for an ID with no entry — steps consult it only for
active `T`, which always has an entry. -/
def infoOf (s : State) (T : TxId) : TxInfo :=
  (alookup s.infos T).getD ⟨0, [], 0, 0, 0⟩

/-- `S(T)`: the snapshot `T` reads against. -/
def snapshotOf (s : State) (T : TxId) : Nat := (infoOf s T).snapshot

/-- The version chain of `k` (empty if the key has none). -/
def chainOf (s : State) (k : Key) : List Version :=
  (alookup s.content k).getD []

/-- Is `T` currently active? -/
def isActive (s : State) (T : TxId) : Bool :=
  match statusOf s T with
  | .active => true
  | _ => false

/-- Is `T` blocked acquiring a lock? -/
def isWaiting (s : State) (T : TxId) : Bool :=
  (alookup s.waiting T).isSome

/-- The current holder of `k`'s lock, if any. -/
def lockHolder (s : State) (k : Key) : Option TxId :=
  alookup s.locks k

/-- Did `x` commit strictly after snapshot `snap`? `unknown`
reads as committed at 0 and so never counts; active and
aborted never count. This is the FCW guard's creator/deleter
test and the visibility walk's "committed later" test. -/
def committedAfter (s : State) (x : TxId) (snap : Nat) : Bool :=
  match statusOf s x with
  | .committed csn => snap < csn
  | _ => false

/-! ### The visibility function (plan §3.2)

The §5.1 walk as a pure function, in the implementation's
per-version evaluation order (semantics F3): the
**self-deleter test is hoisted before the creator test**. -/

/-- Outcome lookup against an explicit status table (the
visibility function is stated over the table, per plan §3.2). -/
def statusOfL (status : List (TxId × TxStatus)) (x : TxId) : TxStatus :=
  (alookup status x).getD .unknown

/-- Creator test (plan §3.2 step 2): a version is *passed
over* unless its creator is the reader itself, or committed
at or before the snapshot (`unknown` = committed at 0
passes); active, aborted, and later-committed creators are
skipped. -/
def creatorVisible (status : List (TxId × TxStatus)) (snap : Nat)
    (self x : TxId) : Bool :=
  if x = self then true
  else match statusOfL status x with
    | .unknown => true
    | .committed csn => csn ≤ snap
    | _ => false

/-- Deleter test (plan §3.2 step 3): a delete mark *applies*
— the key is absent and the walk stops — iff the deleter
committed at or before the snapshot (`unknown` = committed
at 0 applies). A mark by an active, aborted, or
later-committed deleter does not apply; the version stands. -/
def deleterApplies (status : List (TxId × TxStatus)) (snap : Nat)
    (d : TxId) : Bool :=
  match statusOfL status d with
  | .unknown => true
  | .committed csn => csn ≤ snap
  | _ => false

/-- The visible version of a chain for a reader with
snapshot `snap`, or `none` (absent). Evaluation order per
version, exactly as plan §3.2:

1. **Self-deleter (hoisted).** If the version's deleter is
   nonzero and equals the reader, the answer is *absent* and
   the walk stops — before any creator test, so a head the
   reader itself deleted does not fall back to an older
   visible version.
2. **Creator test.** Skip the version if `creatorVisible`
   fails.
3. **Deleter test.** On a version that passed (2): no mark →
   the version is the answer; an applying mark → *absent*,
   stop; a non-applying mark → the version stands. -/
def visibleVersion (status : List (TxId × TxStatus)) (snap : Nat)
    (self : TxId) : List Version → Option Value
  | [] => none
  | v :: rest =>
    if v.deleter ≠ 0 ∧ v.deleter = self then none
    else if creatorVisible status snap self v.creator then
      if v.deleter = 0 then some v.value
      else if deleterApplies status snap v.deleter then none
      else some v.value
    else visibleVersion status snap self rest

/-- What `T` reads at `k`: its own staged write wins (a
staged delete reads absent); otherwise the visibility
function over its snapshot. -/
def readKey (s : State) (T : TxId) (k : Key) : Option Value :=
  match alookup (infoOf s T).staged k with
  | some ov => ov
  | none => visibleVersion s.status (snapshotOf s T) T (chainOf s k)

/-- Insertion into an ascending key list. -/
def insertKey (k : Key) : List Key → List Key
  | [] => [k]
  | x :: xs => if k ≤ x then k :: x :: xs else x :: insertKey k xs

/-- Ascending sort of a key list (insertion sort). -/
def sortKeys : List Key → List Key
  | [] => []
  | k :: ks => insertKey k (sortKeys ks)

/-- The content of `[lo, hi)` as `T` reads it: every key of
the content or of `T`'s staged overlay in range, ascending,
with its `readKey` value where present. This is the `scan`
label's required result. -/
def scanResult (s : State) (T : TxId) (lo hi : Key) : List (Key × Value) :=
  let cand := (akeys s.content ++ akeys (infoOf s T).staged).eraseDups
  (sortKeys (cand.filter (fun k => decide (lo ≤ k ∧ k < hi)))).filterMap
    (fun k => (readKey s T k).map (fun v => (k, v)))

/-! ### The FCW guard (plan §3.1, design `09`)

`applyWrite` is enabled only when the chain head at that
moment passes the first-committer-wins test. On failure there
is no `applyWrite` step: the transaction takes an `abort`
step instead. -/

/-- Creator test: the head's creator is `T` itself, or did
not commit after `S(T)` (an aborted or `unknown` creator
passes). Applies to both `put` and `delete`. -/
def fcwCreatorOk (s : State) (T : TxId) (chain : List Version) : Bool :=
  match chain with
  | [] => true
  | v :: _ =>
    if v.creator = T then true
    else !committedAfter s v.creator (snapshotOf s T)

/-- Deleter test (`put` only): the head's deleter mark is
absent, `T`'s own, or did not commit after `S(T)`. -/
def fcwDeleterOk (s : State) (T : TxId) (chain : List Version) : Bool :=
  match chain with
  | [] => true
  | v :: _ =>
    if v.deleter = 0 ∨ v.deleter = T then true
    else !committedAfter s v.deleter (snapshotOf s T)

/-! ### Waits-for and the deadlock victim test

The waits-for relation is functional (each transaction waits
on at most one key, each key has at most one holder), so the
cycle through `T`, if any, is found by following holder links
from `T` — a finite check over `waiting`/`locks`/`registry`
(plan §3.1, F-4). -/

/-- The transaction `T` waits for: the holder of the key `T`
is blocked on, if both exist. -/
def waitsFor (s : State) (T : TxId) : Option TxId :=
  (alookup s.waiting T).bind (fun k => alookup s.locks k)

/-- The holder-link sequence starting at `T`, of length at
most `registry.length + 1` (enough to revisit `T` iff `T` is
on a cycle). -/
def waitsSeq (s : State) (T : TxId) : List TxId :=
  go (s.registry.length + 1) T
where
  go : Nat → TxId → List TxId
    | 0, _ => []
    | fuel + 1, cur => cur :: match waitsFor s cur with
      | none => []
      | some nxt => go fuel nxt

/-- Is `T` on a waits-for cycle (its holder chain returns
to it)? -/
def inCycle (s : State) (T : TxId) : Bool :=
  match waitsSeq s T with
  | [] => false
  | _ :: rest => decide (T ∈ rest)

/-- The members of the cycle through `T` (empty if `T` is
not on a cycle): `T` followed by the holder chain up to the
return to `T`. -/
def cycleMembers (s : State) (T : TxId) : List TxId :=
  match waitsSeq s T with
  | [] => []
  | _ :: rest => T :: rest.takeWhile (fun m => m != T)

/-- The `02` victim test: `T` is on a waits-for cycle and is
its victim — fewest update records, then fewest locks held,
then largest TxId — among the cycle's members. A finite
check over the cycle list. -/
def victimOk (s : State) (T : TxId) : Bool :=
  inCycle s T && (cycleMembers s T).all (fun m =>
    let a := infoOf s T
    let b := infoOf s m
    decide (a.updateCount < b.updateCount
      ∨ (a.updateCount = b.updateCount ∧ a.lockCount < b.lockCount)
      ∨ (a.updateCount = b.updateCount ∧ a.lockCount = b.lockCount
        ∧ m ≤ T)))

/-! ### `dropOutcome` side conditions (plan §3.1) -/

/-- The committed arm's horizon: the minimum `S(T')` over
active `T'`, or `commitSeq` if none is active. -/
def horizon (s : State) : Nat :=
  s.registry.foldl (fun acc T => min acc (snapshotOf s T)) s.commitSeq

/-- The oldest active op ticket, if any. -/
def oldestTicket (s : State) : Option Nat :=
  s.tickets.foldl
    (fun acc n => match acc with
      | none => some n
      | some m => some (min m n)) none

/-- The aborted arm's deferral condition: every deferral
recorded for `T` is `<` the oldest active op ticket
(vacuously true if no deferral is recorded for `T`; also
true when no ticket is active — nothing is in flight that a
deferred release must wait for). -/
def deferralsDrained (s : State) (T : TxId) : Bool :=
  match oldestTicket s with
  | none => true
  | some m => s.deferrals.all (fun p => decide (p.1 ≠ T ∨ p.2 < m))

/-! ### State updates -/

/-- Record an outcome for `T`. -/
def setStatus (s : State) (T : TxId) (st : TxStatus) : State :=
  { s with status := aset s.status T st }

/-- Forget `T`'s outcome (the `dropOutcome` effect: the
entry goes, so lookups read `unknown`). -/
def clearStatus (s : State) (T : TxId) : State :=
  { s with status := aremove s.status T }

/-- Replace `T`'s bookkeeping. -/
def setInfo (s : State) (T : TxId) (info : TxInfo) : State :=
  { s with infos := aset s.infos T info }

/-- Update `T`'s bookkeeping in place. -/
def updateInfo (s : State) (T : TxId) (f : TxInfo → TxInfo) : State :=
  setInfo s T (f (infoOf s T))

/-- Replace the chain of `k`; an empty chain removes the
key's entry (the state's normal form). -/
def setChain (s : State) (k : Key) (ch : List Version) : State :=
  if ch.isEmpty then { s with content := aremove s.content k }
  else { s with content := aset s.content k ch }

/-- Grant `k`'s lock to `T` (which stops waiting); a fresh
grant counts toward `T`'s lock count, a re-grant does not. -/
def grantLock (s : State) (T : TxId) (k : Key) (fresh : Bool) : State :=
  let s₁ := { s with locks := aset s.locks k T,
                     waiting := aremove s.waiting T }
  if fresh then
    updateInfo s₁ T (fun i => { i with lockCount := i.lockCount + 1 })
  else s₁

/-- The shared terminal bookkeeping of `commit`/`abort`:
release `T`'s locks, clear its wait, leave the registry,
drop its per-transaction info, and record its outcome. -/
def terminate (s : State) (T : TxId) (st : TxStatus) : State :=
  let s₁ := { s with
    locks := s.locks.filter (fun p => p.2 != T),
    waiting := aremove s.waiting T,
    registry := s.registry.filter (fun x => x != T),
    infos := aremove s.infos T }
  { s₁ with status := aset s₁.status T st }

/-- The model's collapse of ARIES undo: `T`'s created
versions are removed from every chain and its deleter marks
cleared (plan §3.1 — sound for P1 because an aborted
creator/deleter is invisible to every reader, and undo
restores exactly that logical state). -/
def eraseTxEffects (s : State) (T : TxId) : State :=
  { s with content := s.content.filterMap (fun (k, ch) =>
      let ch' := ch.filterMap (fun v =>
        if v.creator = T then none
        else some (if v.deleter = T then { v with deleter := 0 } else v))
      if ch'.isEmpty then none else some (k, ch')) }

/-- The effect of any abort (`Rollback`, timeout, FCW write
conflict, deadlock victim): undo, then terminal bookkeeping
with outcome `aborted`. -/
def abortEffect (s : State) (T : TxId) : State :=
  terminate (eraseTxEffects s T) T .aborted

/-- `applyWrite`'s bookkeeping: the staged entry for `k` is
consumed; the operation and the update record are counted. -/
def consumeStaged (s : State) (T : TxId) (k : Key) : State :=
  updateInfo s T (fun i => { i with
    staged := aremove i.staged k,
    opCount := i.opCount + 1,
    updateCount := i.updateCount + 1 })

/-! ### Labels and the step function -/

/-- A labelled step. The labels of `get`/`scan` carry the
observation, so read correctness is a theorem about the
visibility function, not an assumption (plan §3.1, the
original port's `NoDirtyReads` pattern). Streaming appears
only through its collapse (OD-P3): `stream_put` is `stage`,
stream reads are `get`/`scan`. -/
inductive Label where
  /-- `T` begins; `S(T)` is set to the current `commitSeq`. -/
  | begin (T : TxId)
  /-- `T` reads `k` and observes `v`. -/
  | get (T : TxId) (k : Key) (v : Option Value)
  /-- `T` scans `[lo, hi)` and observes `result`. -/
  | scan (T : TxId) (lo hi : Key) (result : List (Key × Value))
  /-- `T` stages a write of `v` at `k` (the logical effect of
  `put`, and of `stream_put`). Requires `T` to hold `k`'s
  lock. -/
  | stage (T : TxId) (k : Key) (v : Value)
  /-- `T` stages a delete of `k` (the logical effect of
  `delete_`). Requires `T` to hold `k`'s lock. -/
  | stageDelete (T : TxId) (k : Key)
  /-- `T` acquires `k`'s lock: granted if free or already
  `T`'s, else `T` becomes waiting on `k`. -/
  | acquire (T : TxId) (k : Key)
  /-- `T`'s staged write to `k` is applied (immediately for
  resident entries, at commit for deferred ones — the model
  collapses both): the version is created / the delete mark
  set, under the lock and subject to the FCW guard. -/
  | applyWrite (T : TxId) (k : Key)
  /-- `T` commits: publication is atomic (plan §3.1). -/
  | commit (T : TxId)
  /-- `T` aborts (user `Rollback`, FCW write conflict, or
  internal abort). -/
  | abort (T : TxId)
  /-- A waiting `T`'s lock wait times out; it aborts. -/
  | timeoutAbort (T : TxId)
  /-- The deadlock detector aborts `T`, a waits-for cycle's
  victim by the `02` criteria. -/
  | deadlockAbort (T : TxId)
  /-- `T`'s outcome is forgotten (reads as `unknown`
  afterwards), under one of the two arms of plan §3.1. -/
  | dropOutcome (T : TxId)
  /-- Collection bookkeeping: snapshot the aborted set and
  open a pass (no other effect). -/
  | beginCollectionRound
  /-- Collection bookkeeping: the pass over the round-start
  aborted set ran complete (no other effect). -/
  | completeCollectionPass
  /-- Collection bookkeeping: record a batch-release
  deferral of `n` for the aborted ID `T` (no other effect). -/
  | recordDeferral (T : TxId) (n : Nat)
  /-- Collection bookkeeping: op ticket `n` becomes active. -/
  | issueTicket (n : Nat)
  /-- Collection bookkeeping: op ticket `n` retires. -/
  | retireTicket (n : Nat)
  deriving DecidableEq

/-- The step function: the unique successor of a labelled
step from `s`, or `none` when the step is not enabled. Each
branch checks the step's side conditions — all `Bool`-valued
or decidable checks over the finite state — and applies its
effect. -/
def nextState (s : State) : Label → Option State
  | .begin T =>
    if T ≠ 0 ∧ T ∉ s.burned ∧ T ∉ akeys s.status
        ∧ T ∉ akeys s.infos
        ∧ T ∉ s.registry ∧ s.registry.length < 1000 then
      let s₁ := { s with registry := T :: s.registry,
                         burned := T :: s.burned }
      let s₂ := setStatus s₁ T .active
      some (setInfo s₂ T ⟨s.commitSeq, [], 0, 0, 0⟩)
    else none
  | .get T k v =>
    if isActive s T && !isWaiting s T && decide (v = readKey s T k) then
      some (updateInfo s T (fun i => { i with opCount := i.opCount + 1 }))
    else none
  | .scan T lo hi result =>
    if isActive s T && !isWaiting s T
        && decide (result = scanResult s T lo hi) then
      some (updateInfo s T (fun i => { i with opCount := i.opCount + 1 }))
    else none
  | .stage T k v =>
    if isActive s T && !isWaiting s T
        && decide (lockHolder s k = some T) then
      some (updateInfo s T (fun i => { i with
        staged := aset i.staged k (some v), opCount := i.opCount + 1 }))
    else none
  | .stageDelete T k =>
    if isActive s T && !isWaiting s T
        && decide (lockHolder s k = some T) then
      some (updateInfo s T (fun i => { i with
        staged := aset i.staged k none, opCount := i.opCount + 1 }))
    else none
  | .acquire T k =>
    if !isActive s T then none
    else match alookup s.waiting T with
      | some k' =>
        -- Waiting: the only `acquire` step is the grant of
        -- the awaited key, once it is grantable.
        if k' ≠ k then none
        else match lockHolder s k with
          | none => some (grantLock s T k false)
          | some h => if h = T then some (grantLock s T k false) else none
      | none =>
        match lockHolder s k with
          | none => some (grantLock s T k true)
          | some h =>
            if h = T then some s
            else some { s with waiting := aset s.waiting T k }
  | .applyWrite T k =>
    if !isActive s T || isWaiting s T then none
    else match alookup (infoOf s T).staged k with
      | none => none
      | some stagedVal =>
        if lockHolder s k ≠ some T then none
        else
          let ch := chainOf s k
          if !fcwCreatorOk s T ch then none
          else match stagedVal with
            | some v =>
              if !fcwDeleterOk s T ch then none
              else some (consumeStaged (setChain s k (⟨T, 0, v⟩ :: ch)) T k)
            | none =>
              match ch with
                | [] => some (consumeStaged s T k)
                | v :: rest =>
                  if v.deleter ≠ 0 ∧ v.deleter ≠ T then none
                  else some (consumeStaged
                    (setChain s k ({ v with deleter := T } :: rest)) T k)
  | .commit T =>
    if !isActive s T || isWaiting s T then none
    else if !(infoOf s T).staged.isEmpty then none
    else
      let csn := s.commitSeq + 1
      some (terminate { s with commitSeq := csn } T (.committed csn))
  | .abort T =>
    if !isActive s T then none
    else some (abortEffect s T)
  | .timeoutAbort T =>
    if !isActive s T || !isWaiting s T then none
    else some (abortEffect s T)
  | .deadlockAbort T =>
    if !isActive s T || !victimOk s T then none
    else some (abortEffect s T)
  | .dropOutcome T =>
    match statusOf s T with
      | .committed csn =>
        if csn ≤ horizon s then some (clearStatus s T) else none
      | .aborted =>
        if decide (T ∈ s.roundAborted) && s.passComplete
            && deferralsDrained s T then
          some (clearStatus s T)
        else none
      | _ => none
  | .beginCollectionRound =>
    some { s with
      roundAborted := (akeys s.status).filter (fun x =>
        match statusOf s x with
        | .aborted => true
        | _ => false),
      passComplete := false }
  | .completeCollectionPass =>
    some { s with passComplete := true }
  | .recordDeferral T n =>
    if decide (T ∈ s.roundAborted) && decide (n ∈ s.tickets) then
      some { s with deferrals := s.deferrals ++ [(T, n)] }
    else none
  | .issueTicket n =>
    if decide (n ∉ s.tickets) then
      some { s with tickets := n :: s.tickets }
    else none
  | .retireTicket n =>
    if decide (n ∈ s.tickets) then
      some { s with tickets := s.tickets.filter (fun m => m != n) }
    else none

/-- The step relation: `s'` is the successor of `s` under
label `l`. Defined through `nextState`, hence decidable —
the instance below is `inferInstance` on the unfolded
equality. -/
def Step (s : State) (l : Label) (s' : State) : Prop :=
  nextState s l = some s'

instance (s : State) (l : Label) (s' : State) : Decidable (Step s l s') :=
  inferInstanceAs (Decidable (nextState s l = some s'))

/-- Run a finite label sequence from `s`: the final state,
or `none` if some step is not enabled. Structural on the
list, so candidate executions are computed by the kernel. -/
def runFrom (s : State) : List Label → Option State
  | [] => some s
  | l :: ls => match nextState s l with
    | none => none
    | some s' => runFrom s' ls

/-- An execution: the finite list of labels `ls` runs from
the initial state to `s` (plan §3.1). Its label projection
is the execution's history; the committed projection keeps
the operations of transactions that take a `commit` step. -/
def Execution (ls : List Label) (s : State) : Prop :=
  runFrom initialState ls = some s

instance (ls : List Label) (s : State) : Decidable (Execution ls s) :=
  inferInstanceAs (Decidable (runFrom initialState ls = some s))

/-- Reachability from the initial state. -/
def Reachable (s : State) : Prop :=
  ∃ ls, Execution ls s

/-! ### The chain csn-monotonicity invariant (statement)

Along any key's version chain, the committed creators'
commit sequence numbers weakly decrease from head to tail,
and strictly decrease across distinct creators (plan §3.1,
as corrected). Stated here as the named invariant; the
proof — from the FCW guard plus lock serialisation — is
S2.2's (`Model.chainCsnMonotone_of_reachable` in
`Proofs/LockLemmas.lean`).

History: as first stated at S0.3 this required the strict
inequality over ALL adjacent pairs. S2.2 falsified that
form: a transaction may stack two versions on one key in
one episode, and the two share a creator and commit at one
csn, so the strict inequality fails on the diagonal (the
kernel-checked pin is `Model.chainCsnMonotone_falsified`
in `Proofs/LockLemmas.lean`, against the S0.3 statement
preserved there as `Model.ChainCsnMonotone_strict`). Per
Ryo's decision (2026-12-06), the corrected form below is
the invariant. -/

/-- **Chain csn-monotonicity (corrected form, adopted
2026-12-06).** For every key, and every pair of adjacent
versions `v` (newer) and `u` (immediately older) in its
chain whose creators both committed, `csn (creator u) ≤
csn (creator v)`, with strict inequality when the two
creators are distinct transactions. -/
def ChainCsnMonotone (s : State) : Prop :=
  ∀ (k : Key) (pre : List Version) (v u : Version) (post : List Version),
    chainOf s k = pre ++ v :: u :: post →
    ∀ {cNew cOld : Nat},
      statusOf s v.creator = .committed cNew →
      statusOf s u.creator = .committed cOld →
      cOld ≤ cNew ∧ (v.creator ≠ u.creator → cOld < cNew)

/-! ### Smoke checks

The model runs: these are decided by the kernel (`rfl`)
against `runFrom`, in the style Stage 0's probes will use. -/

/-- A write, a commit, and a read of the committed value by
a second transaction. -/
example : ∃ s, Execution
    [.begin 1, .acquire 1 7, .stage 1 7 ⟨#[65]⟩, .applyWrite 1 7,
     .commit 1, .begin 2, .get 2 7 (some ⟨#[65]⟩)] s :=
  ⟨_, rfl⟩

/-- FCW: transaction 2 began before 1 committed, so 2's
apply to the same key is guard-disabled (no execution
continues through it); 2 must abort instead. -/
example : runFrom initialState
    [.begin 2, .begin 1, .acquire 1 7, .stage 1 7 ⟨#[65]⟩,
     .applyWrite 1 7, .commit 1, .acquire 2 7, .stage 2 7 ⟨#[66]⟩,
     .applyWrite 2 7] = none :=
  rfl

end Model
