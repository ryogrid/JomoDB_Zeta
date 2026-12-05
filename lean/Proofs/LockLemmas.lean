import Proofs.WellFormed

/-!
# Lock lemmas: creation, commit order, and chain csn-monotonicity (S2.2)

Plan §6.1.2 / TODO-PROOF S2.2. The four deliverables:

* **Creation only by the lock holder** — `applyWrite_lock_and_effect`:
  an `applyWrite T k` step fires only with `lockHolder s k = some T`,
  and its effect on the chain at `k` is exactly one of: push a new
  version created by `T`, mark the head's deleter as `T`, or nothing
  (delete on an empty chain).
* **Version order agrees with creators' commit order** —
  `commit_order_agrees`: if `v` sits above `u` in one chain and both
  creators are committed with distinct ids, the lower creator's csn
  is strictly smaller.
* **Deleter commits after creator** — `deleter_commits_after_creator`.
* **Chain csn-monotonicity** — see the falsification note at the end
  of this file: the invariant as first stated at S0.3 (strict
  decrease over ALL adjacent pairs) is FALSE (a transaction may
  stack two versions on one key in one episode; both creators are
  itself, committing at one csn, so the strict inequality fails
  on the diagonal). The strongest true form — csns weakly decrease
  head-to-tail, strictly across distinct creators — was adopted
  as `Model.ChainCsnMonotone` itself (Ryo's decision, 2026-12-06)
  and is proved as `chainCsnMonotone_of_reachable`. Stage 3
  consumes only the distinct-creator form (`edgeWW` already
  quantifies over distinct endpoints), so nothing downstream
  changes.

## The strengthened invariant

`ChainCsnMonotone` is not inductive in either its original
strict form or the adopted corrected form: at a `commit` step
the new csn `commitSeq+1`
must be compared against csns assigned earlier, and at an abort the
chain surgery (filter + deleter-mark clearing) must preserve the
order facts for the survivors. The inductive strengthening proved
here is `LockInv`, built from per-pair and per-version facts:

* `PairOk s v u` (for `v` above `u`): (A) distinct committed creators
  are csn-ordered; (B) if `u`'s creator is active, `v`'s creator is
  the same transaction. (B) is the lock-serialisation content: while
  `u`'s creator is active it holds the key's lock (WellFormed's
  `creatorHoldsLock`), so anything created above `u` in the meantime
  was created by that same holder; the FCW guard is what keeps a
  *committed* foreign version from ever being below a later creation
  in the first place — concretely, (A) for a freshly pushed version
  is vacuous because its creator is still active, and the fact is
  born at that creator's `commit` step, where (B) plus the csn bound
  do the work.
* `VersionOk s v`: (E) a committed deleter's csn exceeds the
  creator's; (F) while the creator is active, any deleter mark is a
  self-mark. (F) is the deleter-side lock fact (WellFormed's
  `deleterHoldsLock` at the marking step).
* `ChainOk s l`: every version in `l` is `VersionOk`, every ordered
  pair (head against each lower version, recursively) is `PairOk`,
  and the tail is `ChainOk`. The all-pairs form (rather than
  adjacent-only) is what abort's filter surgery preserves.
* `LockInv s`: `ChainOk` at every content entry, plus the csn bound
  `∀ x c, statusOf s x = .committed c → c ≤ s.commitSeq`, which is
  what makes a fresh commit's csn the largest so far.

`LockInv` is proved initial and step-preserving alongside
`WellFormed` (the lock-holding components of `WellFormed` are used
at `applyWrite` and `commit`).
-/

namespace Model

/-- Pair order fact: for `v` above `u` in one chain, distinct
committed creators are csn-ordered (A), and nothing foreign sits
above an active creator (B). -/
def PairOk (s : State) (v u : Version) : Prop :=
  (v.creator ≠ u.creator → ∀ cN cO : Nat,
      statusOf s v.creator = .committed cN →
      statusOf s u.creator = .committed cO → cO < cN) ∧
  (statusOf s u.creator = .active → v.creator = u.creator)

/-- Per-version deleter fact: a committed deleter commits after
the creator (E), and an active creator's marks are self-marks (F). -/
def VersionOk (s : State) (v : Version) : Prop :=
  (v.deleter ≠ 0 → v.deleter ≠ v.creator → ∀ cC cD : Nat,
      statusOf s v.creator = .committed cC →
      statusOf s v.deleter = .committed cD → cC < cD) ∧
  (statusOf s v.creator = .active → v.deleter ≠ 0 → v.deleter = v.creator)

/-- The all-pairs chain invariant: each version is `VersionOk`,
each version is `PairOk` against every version below it, and the
tail is again `ChainOk`. -/
def ChainOk (s : State) : List Version → Prop
  | [] => True
  | v :: rest => VersionOk s v ∧ (∀ u ∈ rest, PairOk s v u) ∧ ChainOk s rest

/-- The strengthened lock invariant (entry form, over `content`):
every chain is `ChainOk`, and every committed csn is bounded by
`commitSeq`. -/
def LockInv (s : State) : Prop :=
  (∀ e ∈ s.content, ChainOk s e.2) ∧
  (∀ (x : TxId) (c : Nat), statusOf s x = .committed c → c ≤ s.commitSeq)

/-! ### Congruence and status-change transfers -/

/-- `PairOk` depends on the state only through the two creators'
statuses. -/
theorem pairOk_congr {s s' : State} {v u : Version}
    (hc : statusOf s' v.creator = statusOf s v.creator)
    (hd : statusOf s' u.creator = statusOf s u.creator)
    (h : PairOk s v u) : PairOk s' v u := by
  refine ⟨fun hne cN cO hN hO => ?_, fun hact => ?_⟩
  · rw [hc] at hN; rw [hd] at hO; exact h.1 hne cN cO hN hO
  · rw [hd] at hact; exact h.2 hact

/-- `VersionOk` depends on the state only through the creator's
and the deleter's statuses. -/
theorem versionOk_congr {s s' : State} {v : Version}
    (hc : statusOf s' v.creator = statusOf s v.creator)
    (hd : statusOf s' v.deleter = statusOf s v.deleter)
    (h : VersionOk s v) : VersionOk s' v := by
  refine ⟨fun hd0 hdc cC cD hC hD => ?_, fun hact hd0 => ?_⟩
  · rw [hc] at hC; rw [hd] at hD; exact h.1 hd0 hdc cC cD hC hD
  · rw [hc] at hact; exact h.2 hact hd0

/-- `PairOk` is unchanged by renaming the two versions to ones
with the same creators. -/
theorem pairOk_of_creator_eq {s : State} {v v' u u' : Version}
    (hv : v'.creator = v.creator) (hu : u'.creator = u.creator)
    (h : PairOk s v u) : PairOk s v' u' := by
  refine ⟨fun hne cN cO hN hO => ?_, fun hact => ?_⟩
  · rw [hv] at hN; rw [hu] at hO
    rw [hv, hu] at hne
    exact h.1 hne cN cO hN hO
  · rw [hu] at hact; rw [hv, hu]; exact h.2 hact

/-- Pointwise status congruence lifts to `ChainOk`. -/
theorem chainOk_congr {s s' : State} (l : List Version) :
    (∀ v ∈ l, statusOf s' v.creator = statusOf s v.creator ∧
      statusOf s' v.deleter = statusOf s v.deleter) →
    ChainOk s l → ChainOk s' l := by
  induction l with
  | nil => intro _ _; exact trivial
  | cons v rest ih =>
    intro h hc
    obtain ⟨hvo, hpairs, hrest⟩ := hc
    have hvr := h v List.mem_cons_self
    refine ⟨versionOk_congr hvr.1 hvr.2 hvo, fun u hu => ?_,
      ih (fun w hw => h w (List.mem_cons_of_mem v hw)) hrest⟩
    exact pairOk_congr hvr.1 (h u (List.mem_cons_of_mem v hu)).1
      (hpairs u hu)

/-- `ChainOk` transfers along a pointwise status equality. -/
theorem chainOk_of_statusOf_eq {s s' : State} {l : List Version}
    (h : ∀ x, statusOf s' x = statusOf s x) (hc : ChainOk s l) :
    ChainOk s' l :=
  chainOk_congr l (fun _v _ => ⟨h _, h _⟩) hc

/-- `PairOk` survives forgetting one transaction's outcome
(the `dropOutcome` status change): committed/active facts at the
forgotten id die against `.unknown`, all others are untouched. -/
theorem pairOk_forget {s s' : State} {T : TxId} {v u : Version}
    (hstat : ∀ x, statusOf s' x =
      if x = T then TxStatus.unknown else statusOf s x)
    (h : PairOk s v u) : PairOk s' v u := by
  refine ⟨fun hne cN cO hN hO => ?_, fun hact => ?_⟩
  · rw [hstat] at hN hO
    by_cases hvT : v.creator = T
    · rw [if_pos hvT] at hN; cases hN
    · rw [if_neg hvT] at hN
      by_cases huT : u.creator = T
      · rw [if_pos huT] at hO; cases hO
      · rw [if_neg huT] at hO; exact h.1 hne cN cO hN hO
  · rw [hstat] at hact
    by_cases huT : u.creator = T
    · rw [if_pos huT] at hact; cases hact
    · rw [if_neg huT] at hact; exact h.2 hact

/-- `VersionOk` survives forgetting one transaction's outcome. -/
theorem versionOk_forget {s s' : State} {T : TxId} {v : Version}
    (hstat : ∀ x, statusOf s' x =
      if x = T then TxStatus.unknown else statusOf s x)
    (h : VersionOk s v) : VersionOk s' v := by
  refine ⟨fun hd0 hdc cC cD hC hD => ?_, fun hact hd0 => ?_⟩
  · rw [hstat] at hC hD
    by_cases hcT : v.creator = T
    · rw [if_pos hcT] at hC; cases hC
    · rw [if_neg hcT] at hC
      by_cases hdT : v.deleter = T
      · rw [if_pos hdT] at hD; cases hD
      · rw [if_neg hdT] at hD; exact h.1 hd0 hdc cC cD hC hD
  · rw [hstat] at hact
    by_cases hcT : v.creator = T
    · rw [if_pos hcT] at hact; cases hact
    · rw [if_neg hcT] at hact; exact h.2 hact hd0

/-- `ChainOk` survives forgetting one transaction's outcome. -/
theorem chainOk_forget {s s' : State} {T : TxId}
    (hstat : ∀ x, statusOf s' x =
      if x = T then TxStatus.unknown else statusOf s x) (l : List Version) :
    ChainOk s l → ChainOk s' l := by
  induction l with
  | nil => intro _; exact trivial
  | cons v rest ih =>
    intro hc
    obtain ⟨hvo, hpairs, hrest⟩ := hc
    exact ⟨versionOk_forget hstat hvo,
      fun u hu => pairOk_forget hstat (hpairs u hu), ih hrest⟩

/-- `PairOk` survives a commit: `T` (active in `s`) becomes
`.committed N`, with every older csn `< N`. The two mixed cases
are the content of the invariant: if the lower creator is the one
committing, (B) forces the upper creator to be `T` too; if the
upper creator is `T`, the lower one was committed before, and the
bound applies. -/
theorem pairOk_commit {s s' : State} {T : TxId} {N : Nat} {v u : Version}
    (hstat : ∀ x, statusOf s' x =
      if x = T then TxStatus.committed N else statusOf s x)
    (hTact : statusOf s T = TxStatus.active)
    (hbound : ∀ x c, statusOf s x = TxStatus.committed c → c < N)
    (h : PairOk s v u) : PairOk s' v u := by
  refine ⟨fun hne cN cO hN hO => ?_, fun hact => ?_⟩
  · rw [hstat] at hN hO
    by_cases hvT : v.creator = T
    · by_cases huT : u.creator = T
      · exact absurd (hvT.trans huT.symm) hne
      · rw [if_pos hvT] at hN; rw [if_neg huT] at hO
        cases hN
        exact hbound _ _ hO
    · by_cases huT : u.creator = T
      · have hactu : statusOf s u.creator = TxStatus.active := by
          rw [huT]; exact hTact
        have h2v := h.2 hactu
        rw [huT] at h2v
        exact (hvT h2v).elim
      · rw [if_neg hvT] at hN; rw [if_neg huT] at hO
        exact h.1 hne cN cO hN hO
  · rw [hstat] at hact
    by_cases huT : u.creator = T
    · rw [if_pos huT] at hact; cases hact
    · rw [if_neg huT] at hact; exact h.2 hact

/-- `VersionOk` survives a commit: if the creator is the one
committing, (F) forces any mark to be a self-mark, contradicting
the distinct-deleter hypothesis; if the deleter is the one
committing, the creator was committed before and the bound
applies. -/
theorem versionOk_commit {s s' : State} {T : TxId} {N : Nat} {v : Version}
    (hstat : ∀ x, statusOf s' x =
      if x = T then TxStatus.committed N else statusOf s x)
    (hTact : statusOf s T = TxStatus.active)
    (hbound : ∀ x c, statusOf s x = TxStatus.committed c → c < N)
    (h : VersionOk s v) : VersionOk s' v := by
  refine ⟨fun hd0 hdc cC cD hC hD => ?_, fun hact hd0 => ?_⟩
  · rw [hstat] at hC hD
    by_cases hcT : v.creator = T
    · by_cases hdT : v.deleter = T
      · exact absurd (hdT.trans hcT.symm) hdc
      · have hact : statusOf s v.creator = TxStatus.active := by
          rw [hcT]; exact hTact
        have h2d := h.2 hact hd0
        rw [hcT] at h2d
        exact (hdT h2d).elim
    · by_cases hdT : v.deleter = T
      · rw [if_neg hcT] at hC; rw [if_pos hdT] at hD
        cases hD
        exact hbound _ _ hC
      · rw [if_neg hcT] at hC; rw [if_neg hdT] at hD
        exact h.1 hd0 hdc cC cD hC hD
  · rw [hstat] at hact
    by_cases hcT : v.creator = T
    · rw [if_pos hcT] at hact; cases hact
    · rw [if_neg hcT] at hact; exact h.2 hact hd0

/-- `ChainOk` survives a commit. -/
theorem chainOk_commit {s s' : State} {T : TxId} {N : Nat}
    (hstat : ∀ x, statusOf s' x =
      if x = T then TxStatus.committed N else statusOf s x)
    (hTact : statusOf s T = TxStatus.active)
    (hbound : ∀ x c, statusOf s x = TxStatus.committed c → c < N)
    (l : List Version) :
    ChainOk s l → ChainOk s' l := by
  induction l with
  | nil => intro _; exact trivial
  | cons v rest ih =>
    intro hc
    obtain ⟨hvo, hpairs, hrest⟩ := hc
    exact ⟨versionOk_commit hstat hTact hbound hvo,
      fun u hu => pairOk_commit hstat hTact hbound (hpairs u hu),
      ih hrest⟩

/-- `ChainOk` survives the abort surgery: versions created by the
aborting transaction are filtered out, and its deleter marks are
cleared to `0` (making the survivors' deleter facts vacuous),
while every other status is unchanged. This is the transfer along
`eraseTxEffects`' `filterMap`. -/
theorem chainOk_filterMap_erase {s s' : State} {T : TxId}
    (hstat : ∀ x, x ≠ T → statusOf s' x = statusOf s x) (l : List Version) :
    ChainOk s l →
    ChainOk s' (l.filterMap (fun v => if v.creator = T then none
      else some (if v.deleter = T then { v with deleter := 0 } else v))) := by
  induction l with
  | nil => intro _; exact trivial
  | cons v rest ih =>
    intro hc
    obtain ⟨hvo, hpairs, hrest⟩ := hc
    by_cases hcv : v.creator = T
    · have hfv : (if v.creator = T then (none : Option Version)
          else some (if v.deleter = T then { v with deleter := 0 } else v))
          = none := if_pos hcv
      have hgoal : (v :: rest).filterMap
            (fun w => if w.creator = T then none
              else some (if w.deleter = T then { w with deleter := 0 } else w))
          = rest.filterMap
            (fun w => if w.creator = T then none
              else some (if w.deleter = T then { w with deleter := 0 } else w)) := by
        simp only [List.filterMap, hfv]
      rw [hgoal]
      exact ih hrest
    · have hgoal : (v :: rest).filterMap
            (fun w => if w.creator = T then none
              else some (if w.deleter = T then { w with deleter := 0 } else w))
          = (if v.deleter = T then { v with deleter := 0 } else v) ::
            rest.filterMap
            (fun w => if w.creator = T then none
              else some (if w.deleter = T then { w with deleter := 0 } else w)) := by
        by_cases hd : v.deleter = T
        · have hfv : (if v.creator = T then (none : Option Version)
              else some (if v.deleter = T then { v with deleter := 0 } else v))
              = some { v with deleter := 0 } := by
            rw [if_neg hcv, if_pos hd]
          rw [if_pos hd]; simp only [List.filterMap, hfv]
        · have hfv : (if v.creator = T then (none : Option Version)
              else some (if v.deleter = T then { v with deleter := 0 } else v))
              = some v := by
            rw [if_neg hcv, if_neg hd]
          rw [if_neg hd]; simp only [List.filterMap, hfv]
      rw [hgoal]
      by_cases hd : v.deleter = T
      · rw [if_pos hd]
        refine ⟨?_, ?_, ih hrest⟩
        · exact ⟨fun h0 => (h0 rfl).elim, fun _ h0 => (h0 rfl).elim⟩
        · intro w hw
          rw [mem_filterMap_erase] at hw
          obtain ⟨u, hu, huT, hwu⟩ := hw
          have hwc : w.creator = u.creator := by
            rw [hwu]
            by_cases hdu : u.deleter = T
            · rw [if_pos hdu]
            · rw [if_neg hdu]
          exact pairOk_of_creator_eq rfl hwc
            (pairOk_congr (hstat _ hcv) (hstat _ huT) (hpairs u hu))
      · rw [if_neg hd]
        refine ⟨?_, ?_, ih hrest⟩
        · exact versionOk_congr (hstat _ hcv) (hstat _ hd) hvo
        · intro w hw
          rw [mem_filterMap_erase] at hw
          obtain ⟨u, hu, huT, hwu⟩ := hw
          have hwc : w.creator = u.creator := by
            rw [hwu]
            by_cases hdu : u.deleter = T
            · rw [if_pos hdu]
            · rw [if_neg hdu]
          exact pairOk_of_creator_eq rfl hwc
            (pairOk_congr (hstat _ hcv) (hstat _ huT) (hpairs u hu))

/-! ### Frame lemmas for `LockInv` -/

/-- A step that changes neither the content, nor any status,
nor `commitSeq` preserves `LockInv`. -/
theorem lockInv_frame {s s' : State} (hInv : LockInv s)
    (hcontent : s'.content = s.content)
    (hstatus : ∀ x, statusOf s' x = statusOf s x)
    (hseq : s'.commitSeq = s.commitSeq) : LockInv s' := by
  refine ⟨fun e he => ?_, fun x c hx => ?_⟩
  · rw [hcontent] at he
    exact chainOk_of_statusOf_eq hstatus (hInv.1 e he)
  · rw [hstatus] at hx
    rw [hseq]
    exact hInv.2 x c hx

/-- `grantLock` is a frame step for `LockInv`. -/
theorem inv_grantLock {s : State} (hInv : LockInv s) (T : TxId)
    (k : Key) (fresh : Bool) : LockInv (grantLock s T k fresh) :=
  lockInv_frame hInv (by cases fresh <;> rfl)
    (fun x => statusOf_grantLock s T k fresh x)
    (by cases fresh <;> rfl)

/-- Replacing one key's chain by a `ChainOk` chain preserves
`LockInv`. -/
theorem inv_setChain {s : State} (hWF : WellFormed s)
    (hInv : LockInv s) (k : Key) (ch : List Version) (hne : ch ≠ [])
    (hch : ChainOk s ch) : LockInv (setChain s k ch) := by
  rw [setChain_eq_aset s k ch hne]
  have hstat : ∀ x, statusOf { s with content := aset s.content k ch } x
      = statusOf s x := fun x => rfl
  refine ⟨fun e he => ?_, fun x c hx => hInv.2 x c hx⟩
  obtain ⟨a, cv⟩ := e
  rcases (mem_aset hWF.contentNodup).mp he with ⟨rfl, rfl⟩ | ⟨he'', -⟩
  · exact chainOk_of_statusOf_eq hstat hch
  · exact chainOk_of_statusOf_eq hstat (hInv.1 _ he'')

/-- Consuming a staged entry is a frame step for `LockInv`. -/
theorem inv_consumeStaged {s : State} (hInv : LockInv s)
    (T : TxId) (k : Key) : LockInv (consumeStaged s T k) := by
  refine ⟨fun e he => ?_, fun x c hx => ?_⟩
  · exact chainOk_of_statusOf_eq
      (show ∀ x, statusOf (consumeStaged s T k) x = statusOf s x
        from fun x => rfl) (hInv.1 e he)
  · exact hInv.2 x c hx

/-- The abort effect preserves `LockInv`: the chains are the
`eraseTxEffects` filter images (transferred by
`chainOk_filterMap_erase`), the aborting transaction's own
status becomes `.aborted` (never `.committed`), and all other
statuses and `commitSeq` are unchanged. -/
theorem inv_abortEffect {s : State} (hInv : LockInv s) (T : TxId) :
    LockInv (abortEffect s T) := by
  have hstat : ∀ x, x ≠ T →
      statusOf (abortEffect s T) x = statusOf s x := by
    intro x hx
    unfold abortEffect
    rw [statusOf_terminate, if_neg hx, statusOf_eraseTxEffects]
  refine ⟨fun e he => ?_, fun x c hx => ?_⟩
  · obtain ⟨a, cv⟩ := e
    have he' : (a, cv) ∈ (eraseTxEffects s T).content := he
    rw [mem_eraseTxEffects] at he'
    obtain ⟨ch, hch, rfl, -⟩ := he'
    exact chainOk_filterMap_erase hstat ch (hInv.1 _ hch)
  · by_cases hxT : x = T
    · rw [hxT] at hx
      have hst : statusOf (abortEffect s T) T = TxStatus.aborted := by
        unfold abortEffect
        rw [statusOf_terminate, if_pos rfl]
      rw [hst] at hx; cases hx
    · have hx' : statusOf s x = TxStatus.committed c := by
        rw [← hstat x hxT]; exact hx
      exact hInv.2 x c hx'

/-- The initial state satisfies `LockInv` (no content, and no
status at all — `statusOf` reads `.unknown` everywhere). -/
theorem lockInv_initial : LockInv initialState := by
  refine ⟨fun e he => ?_, fun x c hx => ?_⟩
  · have h2 : e ∈ ([] : List (Key × List Version)) := he
    cases h2
  · have hunk : statusOf initialState x = TxStatus.unknown := rfl
    rw [hunk] at hx
    cases hx

/-! ### Preservation, per label -/

/-- `begin` preserves `LockInv`: the only status change is at
the fresh id `T`, and burned coherence (plus the guard
`T ∉ s.burned`) says no version's creator or nonzero deleter
is `T`, so every chain's facts transfer by congruence. -/
theorem inv_step_begin {s s' : State} (hWF : WellFormed s)
    (hInv : LockInv s) {T : TxId} (h : Step s (.begin T) s') :
    LockInv s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond : T ≠ 0 ∧ T ∉ s.burned ∧ T ∉ akeys s.status
      ∧ T ∉ akeys s.infos
      ∧ T ∉ s.registry ∧ s.registry.length < 1000
  · rw [if_pos hcond] at h
    obtain ⟨hT0, hTburn, -, -, -, -⟩ := hcond
    have hs' : s' = setInfo
        (setStatus { { s with registry := T :: s.registry }
          with burned := T :: s.burned } T .active)
        T ⟨s.commitSeq, [], 0, 0, 0⟩ := (Option.some.inj h).symm
    subst hs'
    have hso : ∀ x, statusOf (setInfo
        (setStatus { { s with registry := T :: s.registry }
          with burned := T :: s.burned } T .active)
        T ⟨s.commitSeq, [], 0, 0, 0⟩) x =
        if x = T then TxStatus.active else statusOf s x := by
      intro x
      rw [statusOf_setInfo, statusOf_setStatus]
      by_cases hx : x = T
      · simp [hx]
      · have hproj : statusOf { { s with registry := T :: s.registry }
            with burned := T :: s.burned } x = statusOf s x := rfl
        rw [if_neg hx, if_neg hx, hproj]
    refine ⟨fun e he => ?_, fun x c hx => ?_⟩
    · have he' : e ∈ s.content := he
      refine chainOk_congr e.2 ?_ (hInv.1 e he')
      intro v hv
      refine ⟨?_, ?_⟩
      · rw [hso, if_neg (fun hh : v.creator = T =>
          hTburn (hh ▸ (hWF.burnedCoherence.content e he' v hv).1))]
      · by_cases hd0 : v.deleter = 0
        · rw [hd0, hso, if_neg (fun hh : (0 : TxId) = T => hT0 hh.symm)]
        · have hdB := (hWF.burnedCoherence.content e he' v hv).2 hd0
          rw [hso, if_neg (fun hh : v.deleter = T => hTburn (hh ▸ hdB))]
    · rw [hso] at hx
      by_cases hxT : x = T
      · rw [if_pos hxT] at hx; cases hx
      · rw [if_neg hxT] at hx
        exact hInv.2 x c hx
  · rw [if_neg hcond] at h
    cases h

/-- `get` is a frame step (an `updateInfo`). -/
theorem inv_step_get {s s' : State} (hInv : LockInv s)
    {T : TxId} {k : Key} {v : Option Value}
    (h : Step s (.get T k v) s') : LockInv s' := by
  unfold Step at h
  simp only [nextState] at h
  split at h
  · have hs' : s' = updateInfo s T
        (fun i => { i with opCount := i.opCount + 1 }) :=
      (Option.some.inj h).symm
    subst hs'
    exact lockInv_frame hInv rfl (fun x => statusOf_updateInfo s T _ x) rfl
  · cases h

/-- `scan` is a frame step (an `updateInfo`). -/
theorem inv_step_scan {s s' : State} (hInv : LockInv s)
    {T : TxId} {lo hi : Key} {result : List (Key × Value)}
    (h : Step s (.scan T lo hi result) s') : LockInv s' := by
  unfold Step at h
  simp only [nextState] at h
  split at h
  · have hs' : s' = updateInfo s T
        (fun i => { i with opCount := i.opCount + 1 }) :=
      (Option.some.inj h).symm
    subst hs'
    exact lockInv_frame hInv rfl (fun x => statusOf_updateInfo s T _ x) rfl
  · cases h

/-- `stage` is a frame step (an `updateInfo`). -/
theorem inv_step_stage {s s' : State} (hInv : LockInv s)
    {T : TxId} {k : Key} {v : Value}
    (h : Step s (.stage T k v) s') : LockInv s' := by
  unfold Step at h
  simp only [nextState] at h
  split at h
  · have hs' : s' = updateInfo s T (fun i => { i with
        staged := aset i.staged k (some v),
        opCount := i.opCount + 1 }) :=
      (Option.some.inj h).symm
    subst hs'
    exact lockInv_frame hInv rfl (fun x => statusOf_updateInfo s T _ x) rfl
  · cases h

/-- `stageDelete` is a frame step (an `updateInfo`). -/
theorem inv_step_stageDelete {s s' : State} (hInv : LockInv s)
    {T : TxId} {k : Key}
    (h : Step s (.stageDelete T k) s') : LockInv s' := by
  unfold Step at h
  simp only [nextState] at h
  split at h
  · have hs' : s' = updateInfo s T (fun i => { i with
        staged := aset i.staged k none,
        opCount := i.opCount + 1 }) :=
      (Option.some.inj h).symm
    subst hs'
    exact lockInv_frame hInv rfl (fun x => statusOf_updateInfo s T _ x) rfl
  · cases h

/-- `acquire` is a frame step in every branch (grant, re-grant,
no-op, or becoming waiting). -/
theorem inv_step_acquire {s s' : State} (hInv : LockInv s)
    {T : TxId} {k : Key} (h : Step s (.acquire T k) s') :
    LockInv s' := by
  unfold Step at h
  simp only [nextState] at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · split at h
        · have hs' : s' = grantLock s T k false := (Option.some.inj h).symm
          subst hs'; exact inv_grantLock hInv T k false
        · split at h
          · have hs' : s' = grantLock s T k false := (Option.some.inj h).symm
            subst hs'; exact inv_grantLock hInv T k false
          · cases h
    · split at h
      · have hs' : s' = grantLock s T k true := (Option.some.inj h).symm
        subst hs'; exact inv_grantLock hInv T k true
      · split at h
        · have hs' : s' = s := (Option.some.inj h).symm
          subst hs'; exact hInv
        · have hs' : s' = { s with waiting := aset s.waiting T k } :=
            (Option.some.inj h).symm
          subst hs'
          exact lockInv_frame hInv rfl (fun x => rfl) rfl

/-- `applyWrite` preserves `LockInv`. The put branch pushes a
fresh version by the (active) lock holder `T`: its own
`VersionOk` is vacuous (no deleter), its `PairOk` against the
old chain is vacuous in the order component (`T` is active, not
committed) and is exactly the lock fact in the active component
(every active creator below holds this key's lock, which is
`T`'s). The delete branch marks the head by `T`: the marked
head's deleter facts are vacuous/order-free because `T` is
active, and its pair facts are the old head's (same creator). -/
theorem inv_step_applyWrite {s s' : State} (hWF : WellFormed s)
    (hInv : LockInv s) {T : TxId} {k : Key}
    (h : Step s (.applyWrite T k) s') : LockInv s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond1 : (!isActive s T || isWaiting s T) = true
  · rw [if_pos hcond1] at h; cases h
  rw [if_neg hcond1] at h
  have hact : isActive s T = true := isActive_of_not_or hcond1
  have hTne : statusOf s T = TxStatus.active := isActive_iff.mp hact
  cases hst : alookup (infoOf s T).staged k with
  | none =>
    simp only [hst] at h; cases h
  | some sv =>
    simp only [hst] at h
    by_cases hcond2 : lockHolder s k ≠ some T
    · rw [if_pos hcond2] at h; cases h
    rw [if_neg hcond2] at h
    have hlock : lockHolder s k = some T := by
      cases hlk : lockHolder s k with
      | none => exact (hcond2 (by simp [hlk])).elim
      | some u =>
        by_cases hu : u = T
        · rw [hu]
        · exact (hcond2 (by simp [hlk, hu])).elim
    by_cases hcond3 : (!fcwCreatorOk s T (chainOf s k)) = true
    · rw [if_pos hcond3] at h; cases h
    rw [if_neg hcond3] at h
    cases sv with
    | some v =>
      dsimp only at h
      by_cases hcond4 : (!fcwDeleterOk s T (chainOf s k)) = true
      · rw [if_pos hcond4] at h; cases h
      · rw [if_neg hcond4] at h
        have hs' : s' = consumeStaged
            (setChain s k (⟨T, 0, v⟩ :: chainOf s k)) T k :=
          (Option.some.inj h).symm
        subst hs'
        refine inv_consumeStaged (inv_setChain hWF hInv k _
          (List.cons_ne_nil _ _) ?_) T k
        refine ⟨?_, ?_, ?_⟩
        · exact ⟨fun h0 => (h0 rfl).elim, fun _ h0 => (h0 rfl).elim⟩
        · intro u hu
          refine ⟨fun _ cN cO hN _ => ?_, fun hactU => ?_⟩
          · change statusOf s T = TxStatus.committed cN at hN
            rw [hTne] at hN; cases hN
          · by_cases hch : chainOf s k = []
            · rw [hch] at hu; simp at hu
            · have hhold := hWF.creatorHoldsLock _
                (mem_of_chainOf_ne hch) u hu (isActive_iff.mpr hactU)
              rw [hlock] at hhold
              exact Option.some.inj hhold
        · by_cases hch : chainOf s k = []
          · rw [hch]; exact trivial
          · exact hInv.1 _ (mem_of_chainOf_ne hch)
    | none =>
      dsimp only at h
      cases hch : chainOf s k with
      | nil =>
        simp only [hch] at h
        have hs' : s' = consumeStaged s T k := (Option.some.inj h).symm
        subst hs'; exact inv_consumeStaged hInv T k
      | cons v rest =>
        simp only [hch] at h
        by_cases hcond5 : v.deleter ≠ 0 ∧ v.deleter ≠ T
        · rw [if_pos hcond5] at h; cases h
        · rw [if_neg hcond5] at h
          have hs' : s' = consumeStaged
              (setChain s k ({ v with deleter := T } :: rest)) T k :=
            (Option.some.inj h).symm
          subst hs'
          have hentry : (k, chainOf s k) ∈ s.content :=
            mem_of_chainOf_ne (by rw [hch]; exact List.cons_ne_nil _ _)
          have hchain : ChainOk s (v :: rest) := by
            have hc := hInv.1 _ hentry
            rwa [hch] at hc
          obtain ⟨hvo, hpairs, hrest⟩ := hchain
          refine inv_consumeStaged (inv_setChain hWF hInv k _
            (List.cons_ne_nil _ _) ?_) T k
          refine ⟨?_, ?_, hrest⟩
          · refine ⟨fun _ _ cC cD _ hD => ?_, fun hactV _ => ?_⟩
            · change statusOf s T = TxStatus.committed cD at hD
              rw [hTne] at hD; cases hD
            · have hvIn : v ∈ chainOf s k := by
                rw [hch]; exact List.mem_cons_self
              have hhold := hWF.creatorHoldsLock _ hentry v hvIn
                (isActive_iff.mpr hactV)
              rw [hlock] at hhold
              exact Option.some.inj hhold
          · intro u hu
            exact hpairs u hu

/-- `commit` preserves `LockInv`, via the commit transfer:
the committing transaction was active (so (B)/(F) kill the
mixed cases) and its new csn exceeds every older csn (the
`LockInv` bound). -/
theorem inv_step_commit {s s' : State} (hInv : LockInv s)
    {T : TxId} (h : Step s (.commit T) s') : LockInv s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond1 : (!isActive s T || isWaiting s T) = true
  · rw [if_pos hcond1] at h; cases h
  rw [if_neg hcond1] at h
  by_cases hcond2 : (!(infoOf s T).staged.isEmpty) = true
  · rw [if_pos hcond2] at h; cases h
  rw [if_neg hcond2] at h
  have hs' : s' = terminate { s with commitSeq := s.commitSeq + 1 } T
      (.committed (s.commitSeq + 1)) := (Option.some.inj h).symm
  subst hs'
  have hTact : statusOf s T = TxStatus.active :=
    isActive_iff.mp (isActive_of_not_or hcond1)
  have hstat : ∀ x, statusOf
        (terminate { s with commitSeq := s.commitSeq + 1 } T
          (.committed (s.commitSeq + 1))) x =
      if x = T then TxStatus.committed (s.commitSeq + 1)
        else statusOf s x :=
    fun x => statusOf_terminate _ _ _ x
  have hbound : ∀ x c, statusOf s x = TxStatus.committed c →
      c < s.commitSeq + 1 :=
    fun x c hx => Nat.lt_succ_of_le (hInv.2 x c hx)
  refine ⟨fun e he => ?_, fun x c hx => ?_⟩
  · exact chainOk_commit hstat hTact hbound _ (hInv.1 e he)
  · by_cases hxT : x = T
    · rw [hxT] at hx
      have hx' : statusOf
            (terminate { s with commitSeq := s.commitSeq + 1 } T
              (.committed (s.commitSeq + 1))) T
          = TxStatus.committed (s.commitSeq + 1) := by
        rw [statusOf_terminate, if_pos rfl]
      rw [hx'] at hx
      cases hx
      exact Nat.le_refl _
    · have hx2 : statusOf s x = TxStatus.committed c := by
        have hstx := hstat x
        rw [if_neg hxT] at hstx
        rw [hstx] at hx
        exact hx
      exact Nat.le_succ_of_le (hInv.2 x c hx2)

/-- `abort` preserves `LockInv` (the abort effect). -/
theorem inv_step_abort {s s' : State} (hInv : LockInv s)
    {T : TxId} (h : Step s (.abort T) s') : LockInv s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond : (!isActive s T) = true
  · rw [if_pos hcond] at h; cases h
  · rw [if_neg hcond] at h
    have hs' : s' = abortEffect s T := (Option.some.inj h).symm
    subst hs'; exact inv_abortEffect hInv T

/-- `timeoutAbort` preserves `LockInv` (the abort effect). -/
theorem inv_step_timeoutAbort {s s' : State} (hInv : LockInv s)
    {T : TxId} (h : Step s (.timeoutAbort T) s') : LockInv s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond : (!isActive s T || !isWaiting s T) = true
  · rw [if_pos hcond] at h; cases h
  · rw [if_neg hcond] at h
    have hs' : s' = abortEffect s T := (Option.some.inj h).symm
    subst hs'; exact inv_abortEffect hInv T

/-- `deadlockAbort` preserves `LockInv` (the abort effect). -/
theorem inv_step_deadlockAbort {s s' : State} (hInv : LockInv s)
    {T : TxId} (h : Step s (.deadlockAbort T) s') : LockInv s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond : (!isActive s T || !victimOk s T) = true
  · rw [if_pos hcond] at h; cases h
  · rw [if_neg hcond] at h
    have hs' : s' = abortEffect s T := (Option.some.inj h).symm
    subst hs'; exact inv_abortEffect hInv T

/-- `dropOutcome` preserves `LockInv`, via the forget
transfer. -/
theorem inv_step_dropOutcome {s s' : State} (hInv : LockInv s)
    {T : TxId} (h : Step s (.dropOutcome T) s') : LockInv s' := by
  unfold Step at h
  simp only [nextState] at h
  cases hst : statusOf s T with
  | committed csn =>
    simp only [hst] at h
    by_cases hcond : csn ≤ horizon s
    · rw [if_pos hcond] at h
      have hs' : s' = clearStatus s T := (Option.some.inj h).symm
      subst hs'
      refine ⟨fun e he => ?_, fun x c hx => ?_⟩
      · exact chainOk_forget (fun x => statusOf_clearStatus s T x) _
          (hInv.1 e he)
      · have hstx := statusOf_clearStatus s T x
        rw [hstx] at hx
        by_cases hxT : x = T
        · rw [if_pos hxT] at hx; cases hx
        · rw [if_neg hxT] at hx
          exact hInv.2 x c hx
    · rw [if_neg hcond] at h; cases h
  | aborted =>
    simp only [hst] at h
    by_cases hcond : (decide (T ∈ s.roundAborted) && s.passComplete
        && deferralsDrained s T) = true
    · rw [if_pos hcond] at h
      have hs' : s' = clearStatus s T := (Option.some.inj h).symm
      subst hs'
      refine ⟨fun e he => ?_, fun x c hx => ?_⟩
      · exact chainOk_forget (fun x => statusOf_clearStatus s T x) _
          (hInv.1 e he)
      · have hstx := statusOf_clearStatus s T x
        rw [hstx] at hx
        by_cases hxT : x = T
        · rw [if_pos hxT] at hx; cases hx
        · rw [if_neg hxT] at hx
          exact hInv.2 x c hx
    · rw [if_neg hcond] at h; cases h
  | active =>
    simp only [hst] at h; cases h
  | unknown =>
    simp only [hst] at h; cases h

/-- `beginCollectionRound` is a frame step. -/
theorem inv_step_beginCollectionRound {s s' : State} (hInv : LockInv s)
    (h : Step s .beginCollectionRound s') : LockInv s' := by
  unfold Step at h
  simp only [nextState] at h
  have hs' : s' = { s with
      roundAborted := (akeys s.status).filter (fun x =>
        match statusOf s x with
        | .aborted => true
        | _ => false),
      passComplete := false } := (Option.some.inj h).symm
  subst hs'
  exact lockInv_frame hInv rfl (fun x => rfl) rfl

/-- `completeCollectionPass` is a frame step. -/
theorem inv_step_completeCollectionPass {s s' : State}
    (hInv : LockInv s) (h : Step s .completeCollectionPass s') :
    LockInv s' := by
  unfold Step at h
  simp only [nextState] at h
  have hs' : s' = { s with passComplete := true } :=
    (Option.some.inj h).symm
  subst hs'
  exact lockInv_frame hInv rfl (fun x => rfl) rfl

/-- `recordDeferral` is a frame step. -/
theorem inv_step_recordDeferral {s s' : State} (hInv : LockInv s)
    {T : TxId} {n : Nat} (h : Step s (.recordDeferral T n) s') :
    LockInv s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond : (decide (T ∈ s.roundAborted)
      && decide (n ∈ s.tickets)) = true
  · rw [if_pos hcond] at h
    have hs' : s' = { s with deferrals := s.deferrals ++ [(T, n)] } :=
      (Option.some.inj h).symm
    subst hs'
    exact lockInv_frame hInv rfl (fun x => rfl) rfl
  · rw [if_neg hcond] at h; cases h

/-- `issueTicket` is a frame step. -/
theorem inv_step_issueTicket {s s' : State} (hInv : LockInv s)
    {n : Nat} (h : Step s (.issueTicket n) s') : LockInv s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond : (decide (n ∉ s.tickets)) = true
  · rw [if_pos hcond] at h
    have hs' : s' = { s with tickets := n :: s.tickets } :=
      (Option.some.inj h).symm
    subst hs'
    exact lockInv_frame hInv rfl (fun x => rfl) rfl
  · rw [if_neg hcond] at h; cases h

/-- `retireTicket` is a frame step. -/
theorem inv_step_retireTicket {s s' : State} (hInv : LockInv s)
    {n : Nat} (h : Step s (.retireTicket n) s') : LockInv s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond : (decide (n ∈ s.tickets)) = true
  · rw [if_pos hcond] at h
    have hs' : s' = { s with
        tickets := s.tickets.filter (fun m => m != n) } :=
      (Option.some.inj h).symm
    subst hs'
    exact lockInv_frame hInv rfl (fun x => rfl) rfl
  · rw [if_neg hcond] at h; cases h

/-! ### Assembly: preservation over all labels -/

/-- **`LockInv` preservation (S2.2).** Every step from a
well-formed, `LockInv` state lands in a `LockInv` state. -/
theorem lockInv_step {s s' : State} (hWF : WellFormed s)
    (hInv : LockInv s) (l : Label) (h : Step s l s') : LockInv s' := by
  cases l with
  | begin T => exact inv_step_begin hWF hInv h
  | get T k v => exact inv_step_get hInv h
  | scan T lo hi result => exact inv_step_scan hInv h
  | stage T k v => exact inv_step_stage hInv h
  | stageDelete T k => exact inv_step_stageDelete hInv h
  | acquire T k => exact inv_step_acquire hInv h
  | applyWrite T k => exact inv_step_applyWrite hWF hInv h
  | commit T => exact inv_step_commit hInv h
  | abort T => exact inv_step_abort hInv h
  | timeoutAbort T => exact inv_step_timeoutAbort hInv h
  | deadlockAbort T => exact inv_step_deadlockAbort hInv h
  | dropOutcome T => exact inv_step_dropOutcome hInv h
  | beginCollectionRound => exact inv_step_beginCollectionRound hInv h
  | completeCollectionPass =>
    exact inv_step_completeCollectionPass hInv h
  | recordDeferral T n => exact inv_step_recordDeferral hInv h
  | issueTicket n => exact inv_step_issueTicket hInv h
  | retireTicket n => exact inv_step_retireTicket hInv h

/-- Every state reached by an execution from the initial state
satisfies `LockInv` (proved by induction over the run, carrying
`WellFormed` alongside for the lock-holding facts). -/
theorem lockInv_of_execution {ls : List Label} {s : State}
    (h : Execution ls s) : LockInv s := by
  have key : ∀ (ls : List Label) (s₀ s : State),
      WellFormed s₀ → LockInv s₀ → runFrom s₀ ls = some s → LockInv s := by
    intro ls
    induction ls with
    | nil =>
      intro s₀ s _ hInv hr
      have hss : s₀ = s := Option.some.inj hr
      subst hss
      exact hInv
    | cons l ls ih =>
      intro s₀ s hWF hInv hr
      cases hnext : nextState s₀ l with
      | none =>
        simp only [runFrom, hnext] at hr
        cases hr
      | some s₁ =>
        simp only [runFrom, hnext] at hr
        exact ih s₁ s
          (wellFormed_step hWF l (show Step s₀ l s₁ from hnext))
          (lockInv_step hWF hInv l (show Step s₀ l s₁ from hnext)) hr
  exact key ls initialState s wellFormed_initial lockInv_initial h

/-- Reachable states are well-formed and satisfy `LockInv`. -/
theorem wellFormed_and_lockInv_of_reachable {s : State}
    (h : Reachable s) : WellFormed s ∧ LockInv s := by
  obtain ⟨ls, hls⟩ := h
  exact ⟨wellFormed_of_execution hls, lockInv_of_execution hls⟩


/-! ### The S2.2 deliverables -/

/-- **Creation only by the lock holder.** An `applyWrite T k`
step fires only when `T` holds `k`'s lock in the pre-state,
and its effect on `k`'s chain is exactly one of: push a new
version created by `T` (put), mark the head's deleter as `T`
(delete on a nonempty chain), or nothing (delete on an empty
chain). A pure step fact — no invariant is needed, the lock
check is a guard of `nextState` itself. -/
theorem applyWrite_lock_and_effect {s s' : State} {T : TxId}
    {k : Key} (h : Step s (.applyWrite T k) s') :
    lockHolder s k = some T ∧
    ((∃ v : Value, chainOf s' k = ⟨T, 0, v⟩ :: chainOf s k) ∨
     (∃ (v : Version) (rest : List Version),
       chainOf s k = v :: rest ∧
       chainOf s' k = { v with deleter := T } :: rest) ∨
     chainOf s' k = chainOf s k) := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond1 : (!isActive s T || isWaiting s T) = true
  · rw [if_pos hcond1] at h; cases h
  rw [if_neg hcond1] at h
  cases hst : alookup (infoOf s T).staged k with
  | none =>
    simp only [hst] at h; cases h
  | some sv =>
    simp only [hst] at h
    by_cases hcond2 : lockHolder s k ≠ some T
    · rw [if_pos hcond2] at h; cases h
    rw [if_neg hcond2] at h
    have hlock : lockHolder s k = some T := by
      cases hlk : lockHolder s k with
      | none => exact (hcond2 (by simp [hlk])).elim
      | some u =>
        by_cases hu : u = T
        · rw [hu]
        · exact (hcond2 (by simp [hlk, hu])).elim
    by_cases hcond3 : (!fcwCreatorOk s T (chainOf s k)) = true
    · rw [if_pos hcond3] at h; cases h
    rw [if_neg hcond3] at h
    cases sv with
    | some v =>
      dsimp only at h
      by_cases hcond4 : (!fcwDeleterOk s T (chainOf s k)) = true
      · rw [if_pos hcond4] at h; cases h
      · rw [if_neg hcond4] at h
        have hs' : s' = consumeStaged
            (setChain s k (⟨T, 0, v⟩ :: chainOf s k)) T k :=
          (Option.some.inj h).symm
        refine ⟨hlock, Or.inl ⟨v, ?_⟩⟩
        have heff : chainOf s' k = ⟨T, 0, v⟩ :: chainOf s k := by
          rw [hs']
          exact chainOf_setChain s k _
        exact heff
    | none =>
      dsimp only at h
      cases hch : chainOf s k with
      | nil =>
        simp only [hch] at h
        have hs' : s' = consumeStaged s T k := (Option.some.inj h).symm
        refine ⟨hlock, Or.inr (Or.inr ?_)⟩
        rw [hs']
        exact hch
      | cons v rest =>
        simp only [hch] at h
        by_cases hcond5 : v.deleter ≠ 0 ∧ v.deleter ≠ T
        · rw [if_pos hcond5] at h; cases h
        · rw [if_neg hcond5] at h
          have hs' : s' = consumeStaged
              (setChain s k ({ v with deleter := T } :: rest)) T k :=
            (Option.some.inj h).symm
          refine ⟨hlock, Or.inr (Or.inl ⟨v, rest, rfl, ?_⟩)⟩
          have heff : chainOf s' k
              = { v with deleter := T } :: rest := by
            rw [hs']
            exact chainOf_setChain s k _
          exact heff

/-- `v` occurs strictly above `u` in the list `l` (some
versions before `v`, some between, some after `u`). The
append association is fixed to match `ChainCsnMonotone`'s
decomposition, so an adjacent pair is an `Above` pair with
an empty middle by `rfl`-defeq. -/
def Above (l : List Version) (v u : Version) : Prop :=
  ∃ pre mid post : List Version, l = pre ++ v :: (mid ++ u :: post)

/-- Extraction: the pair fact for any two versions of a
`ChainOk` chain with the first above the second. Induction
on the list: at the head, membership in the tail gives the
pair directly; below the head, the tail's `ChainOk` and the
induction hypothesis apply. -/
theorem pairOk_of_chainOk_above {s : State} (l : List Version) :
    ∀ {v u : Version}, ChainOk s l → Above l v u → PairOk s v u := by
  induction l with
  | nil =>
    intro v u _ habs
    obtain ⟨pre, mid, post, hpre⟩ := habs
    cases pre <;> simp at hpre
  | cons w rest ih =>
    intro v u hc habs
    obtain ⟨hvo, hpairs, hrest⟩ := hc
    obtain ⟨pre, mid, post, hpre⟩ := habs
    cases pre with
    | nil =>
      simp only [List.nil_append] at hpre
      have hwv : w = v := (List.cons.inj hpre).1
      have hrest' : rest = mid ++ u :: post := (List.cons.inj hpre).2
      subst hwv
      apply hpairs
      rw [hrest']
      exact List.mem_append_right _ List.mem_cons_self
    | cons x pre' =>
      have hrest' : rest = pre' ++ v :: (mid ++ u :: post) :=
        (List.cons.inj hpre).2
      exact ih hrest ⟨pre', mid, post, hrest'⟩

/-- Extraction: the per-version fact for any member of a
`ChainOk` chain. -/
theorem versionOk_of_chainOk_mem {s : State} (l : List Version) :
    ∀ {v : Version}, ChainOk s l → v ∈ l → VersionOk s v := by
  induction l with
  | nil =>
    intro v _ hv
    simp at hv
  | cons w rest ih =>
    intro v hc hv
    obtain ⟨hvo, -, hrest⟩ := hc
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hvo
    · exact ih hrest hv

/-- **Version order agrees with creators' commit order.**
In any `LockInv` state, if `v` sits above `u` in one key's
chain and both creators are committed with distinct ids, the
lower (older) creator's csn is strictly smaller. -/
theorem commit_order_agrees {s : State} (hInv : LockInv s)
    {k : Key} {v u : Version} (habove : Above (chainOf s k) v u)
    (hne : v.creator ≠ u.creator)
    {cN cO : Nat} (hN : statusOf s v.creator = .committed cN)
    (hO : statusOf s u.creator = .committed cO) : cO < cN := by
  by_cases hch : chainOf s k = []
  · obtain ⟨pre, mid, post, hpre⟩ := habove
    rw [hch] at hpre
    cases pre <;> simp at hpre
  · have hpo := pairOk_of_chainOk_above _
      (hInv.1 _ (mem_of_chainOf_ne hch)) habove
    exact hpo.1 hne cN cO hN hO

/-- `commit_order_agrees` at a reachable state. -/
theorem commit_order_agrees_of_reachable {s : State}
    (h : Reachable s) {k : Key} {v u : Version}
    (habove : Above (chainOf s k) v u)
    (hne : v.creator ≠ u.creator)
    {cN cO : Nat} (hN : statusOf s v.creator = .committed cN)
    (hO : statusOf s u.creator = .committed cO) : cO < cN := by
  obtain ⟨ls, hls⟩ := h
  exact commit_order_agrees (lockInv_of_execution hls) habove hne hN hO

/-- **Deleter commits after creator.** For a version with a
deleter mark (`deleter ≠ 0`) whose creator and deleter both
committed, the creator's csn is at most the deleter's, and
strictly less when the deleter is a different transaction
(the equal case is the self-delete: one transaction, one
csn). -/
theorem deleter_commits_after_creator {s : State} (hInv : LockInv s)
    {k : Key} {v : Version} (hmem : v ∈ chainOf s k)
    (hd0 : v.deleter ≠ 0)
    {cC cD : Nat} (hC : statusOf s v.creator = .committed cC)
    (hD : statusOf s v.deleter = .committed cD) :
    cC ≤ cD ∧ (v.deleter ≠ v.creator → cC < cD) := by
  by_cases hch : chainOf s k = []
  · rw [hch] at hmem; simp at hmem
  · have hvo := versionOk_of_chainOk_mem _
      (hInv.1 _ (mem_of_chainOf_ne hch)) hmem
    refine ⟨?_, fun hdc => hvo.1 hd0 hdc cC cD hC hD⟩
    by_cases hdc : v.deleter = v.creator
    · have hD' : statusOf s v.creator = TxStatus.committed cD := by
        rwa [hdc] at hD
      have hh := hC.symm.trans hD'
      cases hh
      exact Nat.le_refl _
    · exact Nat.le_of_lt (hvo.1 hd0 hdc cC cD hC hD)

/-- `deleter_commits_after_creator` at a reachable state. -/
theorem deleter_commits_after_creator_of_reachable {s : State}
    (h : Reachable s) {k : Key} {v : Version}
    (hmem : v ∈ chainOf s k) (hd0 : v.deleter ≠ 0)
    {cC cD : Nat} (hC : statusOf s v.creator = .committed cC)
    (hD : statusOf s v.deleter = .committed cD) :
    cC ≤ cD ∧ (v.deleter ≠ v.creator → cC < cD) := by
  obtain ⟨ls, hls⟩ := h
  exact deleter_commits_after_creator (lockInv_of_execution hls)
    hmem hd0 hC hD

/-! ### Chain csn-monotonicity: falsification and the
strongest true form

The invariant as first stated at S0.3 (S0.3's named
obligation) quantifies over ALL adjacent pairs with a strict
inequality. That is false for the model: nothing in
`stage`/`applyWrite` stops a transaction from applying two
staged writes to the same key in one episode — the second
`stage` needs only `T` active and holding the lock (it still
does), and the second `applyWrite`'s FCW creator test passes
trivially against its own head version. The two versions
share a creator, hence commit at one csn, and the strict
inequality becomes `N < N`. The execution below is genuine
(kernel-checked), so the stated invariant — not the model —
is what gives: plan §3.1's justification ("a version is
created only by the lock holder, under the FCW guard")
silently assumes the new head's creator differs from the
transaction applying the write.

The strongest true form weakens the diagonal: csns weakly
decrease head-to-tail, strictly across distinct creators.
That is exactly what Stage 3 consumes — graph edges join
distinct transactions by construction (`edgeWW` already
requires distinct endpoints), and §6.1.5/§6.1.6 only ever
quantify over pairs of distinct transactions. Per Ryo's
decision (2026-12-06) the corrected form is the invariant:
it is `Model.ChainCsnMonotone` in `Proofs/Model.lean`. The
S0.3 strict statement is preserved verbatim below as
`ChainCsnMonotone_strict`, solely as the object of the
falsification pin; both forms are recorded in TODO-PROOF's
falsified-originals section. -/

/-- **The S0.3 statement, preserved verbatim (falsified).**
Chain csn-monotonicity as first stated at S0.3: the strict
inequality over ALL adjacent pairs. Retained only as the
object of `chainCsnMonotone_falsified` below — it is not a
live obligation anywhere; the adopted invariant is
`Model.ChainCsnMonotone`. -/
def ChainCsnMonotone_strict (s : State) : Prop :=
  ∀ (k : Key) (pre : List Version) (v u : Version) (post : List Version),
    chainOf s k = pre ++ v :: u :: post →
    ∀ (cNew cOld : Nat),
      statusOf s v.creator = .committed cNew →
      statusOf s u.creator = .committed cOld →
      cOld < cNew

/-- The counterexample execution: transaction `1` writes key
`7` twice in one episode and commits; its two versions are
adjacent in the chain, both created by `1`, both committed at
csn `1`. -/
def doubleCreateLabels : List Label :=
  [.begin 1, .acquire 1 7, .stage 1 7 ⟨#[65]⟩, .applyWrite 1 7,
   .stage 1 7 ⟨#[66]⟩, .applyWrite 1 7, .commit 1]

/-- **Falsification pin.** `ChainCsnMonotone_strict` — the
statement as stated at S0.3 — does not hold for the model:
the state reached by `doubleCreateLabels` is a genuine
execution state violating it at the adjacent pair of
transaction `1`'s own versions (the chain there is
`[⟨1, 0, #[66]⟩, ⟨1, 0, #[65]⟩]`, both creators committed at
csn `1`, so the statement demands `1 < 1`). -/
theorem chainCsnMonotone_falsified :
    ∃ s, Execution doubleCreateLabels s ∧ ¬ ChainCsnMonotone_strict s := by
  refine ⟨_, rfl, ?_⟩
  intro h
  have hlt := h 7 [] ⟨1, 0, ⟨#[66]⟩⟩ ⟨1, 0, ⟨#[65]⟩⟩ [] rfl 1 1 rfl rfl
  exact Nat.lt_irrefl 1 hlt

/-- The adopted invariant `Model.ChainCsnMonotone` holds at
every reachable state: adjacent pairs are `Above` pairs
with an empty middle, so `commit_order_agrees` gives the
strict inequality across distinct creators; on the diagonal
(same creator) the two csns are equal by function-ness of
`statusOf`. -/
theorem chainCsnMonotone_of_reachable {s : State} (h : Reachable s) :
    ChainCsnMonotone s := by
  obtain ⟨ls, hls⟩ := h
  have hInv := lockInv_of_execution hls
  intro k pre v u post hchain cNew cOld hN hO
  have habove : Above (chainOf s k) v u := ⟨pre, [], post, hchain⟩
  by_cases hne : v.creator = u.creator
  · refine ⟨?_, fun hne' => (hne' hne).elim⟩
    have hO' : statusOf s v.creator = TxStatus.committed cOld := by
      rwa [← hne] at hO
    have hh := hN.symm.trans hO'
    cases hh
    exact Nat.le_refl _
  · exact ⟨Nat.le_of_lt (commit_order_agrees hInv habove hne hN hO),
      fun _ => commit_order_agrees hInv habove hne hN hO⟩

end Model
