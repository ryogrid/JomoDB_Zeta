/-
  Publication — publication ordering and the horizon lemma
  (PROOF-PLAN.md §6.1.4, TODO-PROOF.md S2.4).

  Three groups of results:

  1. **Publication ordering.** Publication (a `commit`
     step) is the linearization point: if `Ti`'s commit
     sequence number satisfies `csn ≤ S(Tj)`, then `Ti`'s
     commit step precedes `Tj`'s begin step in the
     execution. Stated at the begin step itself
     (`publication_ordering`): in any execution split as
     `ls₁ ++ .begin Tj :: ls₂`, if the final state records
     `Ti` as committed at `csn`, `Tj` is still active, and
     `csn ≤ S(Tj)`, then `Ti` already reads committed at
     `csn` in the state *before* `Tj`'s begin — status
     lookups are consistent with the step order. The
     list-order corollary (`commit_precedes_begin`) extracts
     the `.commit Ti` step inside the prefix `ls₁`.

  2. **The horizon lemma.** A `dropOutcome` step never
     changes any active transaction's §3.2 answers
     (`answers_dropOutcome_committed`,
     `answers_dropOutcome_aborted`, over the `clearStatus`
     forms `readKey_clearStatus_*` /
     `scanResult_clearStatus_*`), in both arms: the
     committed arm because the dropped csn is at or below
     the horizon, hence at or below every active snapshot,
     so every walk test the outcome feeds has the same
     outcome for `unknown` as for `committed csn`; the
     aborted arm because a well-formed state has no
     version the aborted transaction created or
     delete-marked (abort erases atomically), so no walk
     test ever queries its outcome. The arm's three side
     conditions are the step's own preconditions; their
     necessity is the correspondence argument's, per plan
     §6.1.4. The bystander form (`stateAtKey_clearStatus_*`,
     `stateAt_clearStatus_*`) is included for Stage 4's
     use.

  3. **The genesis side hypothesis of S2.3, discharged.**
     In every reachable state the sentinel `0` has no
     status entry (`statusOf_zero_of_reachable`): no step
     records an outcome for `0`, because `begin` requires a
     nonzero ID — equivalently `0 ∉ burned`, and burned
     coherence turns a status entry into a burned member.
     Hence `creatorCommittedLE s.status snap 0 = true`
     (`creatorCommittedLE_zero_of_reachable`), and the
     S2.3 decomposition theorems hold unconditionally at
     reachable states (`readKey_decomp_of_reachable`,
     `readKey_eq_stateAtKey_of_reachable`).

  The step analysis is organised as frame facts: per label,
  how `commitSeq`, `burned`, `statusOf`, and `snapshotOf`
  can change. No `sorry` anywhere; the headline theorems
  are registered in `Proofs/AxiomAudit.lean`.
-/

import Proofs.WellFormed
import Proofs.LockLemmas
import Proofs.Visibility

namespace Model

/-! ### Field projections of the update combinators

Every combinator of `Model` updates one field (or, for
`terminate`, a fixed group); the projections below record
which fields each leaves alone. All are `rfl` — the
content is that the later per-label analyses can rewrite
with them. -/

theorem commitSeq_setStatus (s : State) (T : TxId) (st : TxStatus) :
    (setStatus s T st).commitSeq = s.commitSeq := rfl

theorem commitSeq_setInfo (s : State) (T : TxId) (info : TxInfo) :
    (setInfo s T info).commitSeq = s.commitSeq := rfl

theorem commitSeq_updateInfo (s : State) (T : TxId)
    (f : TxInfo → TxInfo) :
    (updateInfo s T f).commitSeq = s.commitSeq := rfl

theorem commitSeq_clearStatus (s : State) (T : TxId) :
    (clearStatus s T).commitSeq = s.commitSeq := rfl

theorem commitSeq_setChain (s : State) (k : Key) (ch : List Version) :
    (setChain s k ch).commitSeq = s.commitSeq := by
  cases ch <;> rfl

theorem commitSeq_grantLock (s : State) (T : TxId) (k : Key)
    (fresh : Bool) :
    (grantLock s T k fresh).commitSeq = s.commitSeq := by
  cases fresh <;> rfl

theorem commitSeq_terminate (s : State) (T : TxId) (st : TxStatus) :
    (terminate s T st).commitSeq = s.commitSeq := rfl

theorem commitSeq_eraseTxEffects (s : State) (T : TxId) :
    (eraseTxEffects s T).commitSeq = s.commitSeq := rfl

theorem commitSeq_consumeStaged (s : State) (T : TxId) (k : Key) :
    (consumeStaged s T k).commitSeq = s.commitSeq := rfl

theorem burned_setStatus (s : State) (T : TxId) (st : TxStatus) :
    (setStatus s T st).burned = s.burned := rfl

theorem burned_setInfo (s : State) (T : TxId) (info : TxInfo) :
    (setInfo s T info).burned = s.burned := rfl

theorem burned_updateInfo (s : State) (T : TxId)
    (f : TxInfo → TxInfo) :
    (updateInfo s T f).burned = s.burned := rfl

theorem burned_clearStatus (s : State) (T : TxId) :
    (clearStatus s T).burned = s.burned := rfl

theorem burned_setChain (s : State) (k : Key) (ch : List Version) :
    (setChain s k ch).burned = s.burned := by
  cases ch <;> rfl

theorem burned_grantLock (s : State) (T : TxId) (k : Key)
    (fresh : Bool) :
    (grantLock s T k fresh).burned = s.burned := by
  cases fresh <;> rfl

theorem burned_terminate (s : State) (T : TxId) (st : TxStatus) :
    (terminate s T st).burned = s.burned := rfl

theorem burned_eraseTxEffects (s : State) (T : TxId) :
    (eraseTxEffects s T).burned = s.burned := rfl

theorem burned_consumeStaged (s : State) (T : TxId) (k : Key) :
    (consumeStaged s T k).burned = s.burned := rfl

theorem infoOf_setStatus (s : State) (T : TxId) (st : TxStatus)
    (x : TxId) :
    infoOf (setStatus s T st) x = infoOf s x := rfl

theorem infoOf_clearStatus (s : State) (T : TxId) (x : TxId) :
    infoOf (clearStatus s T) x = infoOf s x := rfl

theorem infoOf_setChain (s : State) (k : Key) (ch : List Version)
    (x : TxId) :
    infoOf (setChain s k ch) x = infoOf s x := by
  cases ch <;> rfl

theorem infoOf_eraseTxEffects (s : State) (T : TxId) (x : TxId) :
    infoOf (eraseTxEffects s T) x = infoOf s x := rfl

/-- `terminate` removes only the terminating transaction's
info entry. -/
theorem infoOf_terminate_of_ne (s : State) (U : TxId)
    (st : TxStatus) {x : TxId} (hx : x ≠ U) :
    infoOf (terminate s U st) x = infoOf s x := by
  show (alookup (aremove s.infos U) x).getD _ =
    (alookup s.infos x).getD _
  rw [alookup_aremove_of_ne _ hx]

/-- An `updateInfo` whose function preserves the snapshot
field preserves every `snapshotOf`. -/
theorem snapshotOf_updateInfo (s : State) (T : TxId)
    (f : TxInfo → TxInfo) (hf : ∀ i, (f i).snapshot = i.snapshot)
    (x : TxId) :
    snapshotOf (updateInfo s T f) x = snapshotOf s x := by
  unfold snapshotOf
  rw [infoOf_updateInfo]
  by_cases hx : x = T
  · subst hx; rw [if_pos rfl]; exact hf _
  · rw [if_neg hx]

/-- The snapshot field of a `grantLock` successor is the
original one (a fresh grant's `updateInfo` touches only
`lockCount`). -/
theorem snapshotOf_grantLock (s : State) (T : TxId) (k : Key)
    (fresh : Bool) (x : TxId) :
    snapshotOf (grantLock s T k fresh) x = snapshotOf s x := by
  cases fresh with
  | false => rfl
  | true =>
    have h2 : snapshotOf (updateInfo { { s with
        locks := aset s.locks k T } with
        waiting := aremove s.waiting T } T
        (fun i => { i with lockCount := i.lockCount + 1 })) x
        = snapshotOf { { s with locks := aset s.locks k T } with
            waiting := aremove s.waiting T } x :=
      snapshotOf_updateInfo _ _
        (fun i => { i with lockCount := i.lockCount + 1 })
        (fun i => rfl) _
    exact h2

/-! ### `commitSeq` is monotone along steps and runs -/

/-- `commitSeq` never decreases at a step; only `commit`
moves it, by one. -/
theorem commitSeq_step_mono {s s' : State} (l : Label)
    (h : Step s l s') : s.commitSeq ≤ s'.commitSeq := by
  have h2 : nextState s l = some s' := h
  cases l with
  | begin T =>
    simp only [nextState] at h2
    by_cases hcond : T ≠ 0 ∧ T ∉ s.burned ∧ T ∉ akeys s.status
        ∧ T ∉ akeys s.infos ∧ T ∉ s.registry
        ∧ s.registry.length < 1000
    · rw [if_pos hcond] at h2
      have hs' : s' = setInfo
          (setStatus { { s with registry := T :: s.registry } with
            burned := T :: s.burned } T .active)
          T ⟨s.commitSeq, [], 0, 0, 0⟩ := (Option.some.inj h2).symm
      subst hs'
      rw [commitSeq_setInfo, commitSeq_setStatus]
      exact Nat.le_refl _
    · rw [if_neg hcond] at h2; cases h2
  | get T k v =>
    simp only [nextState] at h2
    by_cases hcond : (isActive s T && !isWaiting s T &&
        decide (v = readKey s T k)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = updateInfo s T
          (fun i => { i with opCount := i.opCount + 1 }) :=
        (Option.some.inj h2).symm
      subst hs'; rw [commitSeq_updateInfo]; exact Nat.le_refl _
    · rw [if_neg hcond] at h2; cases h2
  | scan T lo hi result =>
    simp only [nextState] at h2
    by_cases hcond : (isActive s T && !isWaiting s T &&
        decide (result = scanResult s T lo hi)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = updateInfo s T
          (fun i => { i with opCount := i.opCount + 1 }) :=
        (Option.some.inj h2).symm
      subst hs'; rw [commitSeq_updateInfo]; exact Nat.le_refl _
    · rw [if_neg hcond] at h2; cases h2
  | stage T k v =>
    simp only [nextState] at h2
    by_cases hcond : (isActive s T && !isWaiting s T &&
        decide (lockHolder s k = some T)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = updateInfo s T (fun i => { i with
          staged := aset i.staged k (some v),
          opCount := i.opCount + 1 }) := (Option.some.inj h2).symm
      subst hs'; rw [commitSeq_updateInfo]; exact Nat.le_refl _
    · rw [if_neg hcond] at h2; cases h2
  | stageDelete T k =>
    simp only [nextState] at h2
    by_cases hcond : (isActive s T && !isWaiting s T &&
        decide (lockHolder s k = some T)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = updateInfo s T (fun i => { i with
          staged := aset i.staged k none,
          opCount := i.opCount + 1 }) := (Option.some.inj h2).symm
      subst hs'; rw [commitSeq_updateInfo]; exact Nat.le_refl _
    · rw [if_neg hcond] at h2; cases h2
  | acquire T k =>
    simp only [nextState] at h2
    split at h2
    · cases h2
    · split at h2
      · split at h2
        · cases h2
        · split at h2
          · have hs' : s' = grantLock s T k false :=
              (Option.some.inj h2).symm
            subst hs'; rw [commitSeq_grantLock]; exact Nat.le_refl _
          · split at h2
            · have hs' : s' = grantLock s T k false :=
                (Option.some.inj h2).symm
              subst hs'; rw [commitSeq_grantLock]; exact Nat.le_refl _
            · cases h2
      · split at h2
        · have hs' : s' = grantLock s T k true :=
            (Option.some.inj h2).symm
          subst hs'; rw [commitSeq_grantLock]; exact Nat.le_refl _
        · split at h2
          · have hs' : s' = s := (Option.some.inj h2).symm
            subst hs'; exact Nat.le_refl _
          · have hs' : s' = { s with waiting := aset s.waiting T k } :=
              (Option.some.inj h2).symm
            subst hs'; exact Nat.le_refl _
  | applyWrite T k =>
    simp only [nextState] at h2
    by_cases hcond1 : (!isActive s T || isWaiting s T) = true
    · rw [if_pos hcond1] at h2; cases h2
    rw [if_neg hcond1] at h2
    cases hst : alookup (infoOf s T).staged k with
    | none => simp only [hst] at h2; cases h2
    | some sv =>
      simp only [hst] at h2
      by_cases hcond2 : lockHolder s k ≠ some T
      · rw [if_pos hcond2] at h2; cases h2
      rw [if_neg hcond2] at h2
      by_cases hcond3 : (!fcwCreatorOk s T (chainOf s k)) = true
      · rw [if_pos hcond3] at h2; cases h2
      rw [if_neg hcond3] at h2
      cases sv with
      | some v =>
        dsimp only at h2
        by_cases hcond4 : (!fcwDeleterOk s T (chainOf s k)) = true
        · rw [if_pos hcond4] at h2; cases h2
        · rw [if_neg hcond4] at h2
          have hs' : s' = consumeStaged
              (setChain s k (⟨T, 0, v⟩ :: chainOf s k)) T k :=
            (Option.some.inj h2).symm
          subst hs'
          rw [commitSeq_consumeStaged, commitSeq_setChain]
          exact Nat.le_refl _
      | none =>
        dsimp only at h2
        cases hch : chainOf s k with
        | nil =>
          simp only [hch] at h2
          have hs' : s' = consumeStaged s T k :=
            (Option.some.inj h2).symm
          subst hs'; rw [commitSeq_consumeStaged]; exact Nat.le_refl _
        | cons v rest =>
          simp only [hch] at h2
          by_cases hcond4 : v.deleter ≠ 0 ∧ v.deleter ≠ T
          · rw [if_pos hcond4] at h2; cases h2
          · rw [if_neg hcond4] at h2
            have hs' : s' = consumeStaged
                (setChain s k ({ v with deleter := T } :: rest)) T k :=
              (Option.some.inj h2).symm
            subst hs'
            rw [commitSeq_consumeStaged, commitSeq_setChain]
            exact Nat.le_refl _
  | commit T =>
    simp only [nextState] at h2
    by_cases hcond1 : (!isActive s T || isWaiting s T) = true
    · rw [if_pos hcond1] at h2; cases h2
    rw [if_neg hcond1] at h2
    by_cases hcond2 : (!(infoOf s T).staged.isEmpty) = true
    · rw [if_pos hcond2] at h2; cases h2
    rw [if_neg hcond2] at h2
    have hs' : s' = terminate { s with commitSeq := s.commitSeq + 1 } T
        (.committed (s.commitSeq + 1)) := (Option.some.inj h2).symm
    subst hs'; rw [commitSeq_terminate]; exact Nat.le_succ _
  | abort T =>
    simp only [nextState] at h2
    by_cases hcond : (!isActive s T) = true
    · rw [if_pos hcond] at h2; cases h2
    rw [if_neg hcond] at h2
    have hs' : s' = abortEffect s T := (Option.some.inj h2).symm
    subst hs'
    show s.commitSeq ≤ (terminate (eraseTxEffects s T) T .aborted).commitSeq
    rw [commitSeq_terminate, commitSeq_eraseTxEffects]
    exact Nat.le_refl _
  | timeoutAbort T =>
    simp only [nextState] at h2
    by_cases hcond : (!isActive s T || !isWaiting s T) = true
    · rw [if_pos hcond] at h2; cases h2
    rw [if_neg hcond] at h2
    have hs' : s' = abortEffect s T := (Option.some.inj h2).symm
    subst hs'
    show s.commitSeq ≤ (terminate (eraseTxEffects s T) T .aborted).commitSeq
    rw [commitSeq_terminate, commitSeq_eraseTxEffects]
    exact Nat.le_refl _
  | deadlockAbort T =>
    simp only [nextState] at h2
    by_cases hcond : (!isActive s T || !victimOk s T) = true
    · rw [if_pos hcond] at h2; cases h2
    rw [if_neg hcond] at h2
    have hs' : s' = abortEffect s T := (Option.some.inj h2).symm
    subst hs'
    show s.commitSeq ≤ (terminate (eraseTxEffects s T) T .aborted).commitSeq
    rw [commitSeq_terminate, commitSeq_eraseTxEffects]
    exact Nat.le_refl _
  | dropOutcome T =>
    simp only [nextState] at h2
    cases hst : statusOf s T with
    | committed csn =>
      simp only [hst] at h2
      by_cases hcond : csn ≤ horizon s
      · rw [if_pos hcond] at h2
        have hs' : s' = clearStatus s T := (Option.some.inj h2).symm
        subst hs'; rw [commitSeq_clearStatus]; exact Nat.le_refl _
      · rw [if_neg hcond] at h2; cases h2
    | aborted =>
      simp only [hst] at h2
      by_cases hcond : (decide (T ∈ s.roundAborted) && s.passComplete
          && deferralsDrained s T) = true
      · rw [if_pos hcond] at h2
        have hs' : s' = clearStatus s T := (Option.some.inj h2).symm
        subst hs'; rw [commitSeq_clearStatus]; exact Nat.le_refl _
      · rw [if_neg hcond] at h2; cases h2
    | active => simp only [hst] at h2; cases h2
    | unknown => simp only [hst] at h2; cases h2
  | beginCollectionRound =>
    simp only [nextState] at h2
    have hs' : s' = { s with
        roundAborted := (akeys s.status).filter (fun x =>
          match statusOf s x with
          | .aborted => true
          | _ => false),
        passComplete := false } := (Option.some.inj h2).symm
    subst hs'; exact Nat.le_refl _
  | completeCollectionPass =>
    simp only [nextState] at h2
    have hs' : s' = { s with passComplete := true } :=
      (Option.some.inj h2).symm
    subst hs'; exact Nat.le_refl _
  | recordDeferral T n =>
    simp only [nextState] at h2
    by_cases hcond : (decide (T ∈ s.roundAborted) &&
        decide (n ∈ s.tickets)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = { s with deferrals := s.deferrals ++ [(T, n)] } :=
        (Option.some.inj h2).symm
      subst hs'; exact Nat.le_refl _
    · rw [if_neg hcond] at h2; cases h2
  | issueTicket n =>
    simp only [nextState] at h2
    by_cases hcond : (decide (n ∉ s.tickets)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = { s with tickets := n :: s.tickets } :=
        (Option.some.inj h2).symm
      subst hs'; exact Nat.le_refl _
    · rw [if_neg hcond] at h2; cases h2
  | retireTicket n =>
    simp only [nextState] at h2
    by_cases hcond : (decide (n ∈ s.tickets)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = { s with
          tickets := s.tickets.filter (fun m => m != n) } :=
        (Option.some.inj h2).symm
      subst hs'; exact Nat.le_refl _
    · rw [if_neg hcond] at h2; cases h2

/-- `commitSeq` is monotone along a run. -/
theorem commitSeq_mono_run :
    ∀ (ls : List Label) (s₀ s : State), runFrom s₀ ls = some s →
      s₀.commitSeq ≤ s.commitSeq := by
  intro ls
  induction ls with
  | nil =>
    intro s₀ s hr
    have hss : s₀ = s := Option.some.inj hr
    subst hss; exact Nat.le_refl _
  | cons l ls ih =>
    intro s₀ s hr
    cases hnext : nextState s₀ l with
    | none => simp only [runFrom, hnext] at hr; cases hr
    | some s₁ =>
      simp only [runFrom, hnext] at hr
      exact Nat.le_trans (commitSeq_step_mono l hnext) (ih s₁ s hr)

/-! ### The burned set at a step -/

/-- The burned set of a `begin` successor is the cons of
the begun (nonzero) ID; it is unchanged at every other
step. -/
theorem burned_begin_succ (s : State) (T : TxId) :
    (setInfo (setStatus { { s with registry := T :: s.registry } with
      burned := T :: s.burned } T .active)
      T ⟨s.commitSeq, [], 0, 0, 0⟩).burned = T :: s.burned := rfl

/-- The burned set of a `commit` successor. -/
theorem burned_commit_succ (s : State) (T : TxId) :
    (terminate { s with commitSeq := s.commitSeq + 1 } T
      (.committed (s.commitSeq + 1))).burned = s.burned := rfl

/-- The burned set of an abort successor. -/
theorem burned_abort_succ (s : State) (T : TxId) :
    (abortEffect s T).burned = s.burned := rfl

/-- At a step, `burned` either stays equal or — for
`begin U` only — gains exactly the begun ID `U ≠ 0`. -/
theorem burned_step_eq {s s' : State} (l : Label)
    (h : Step s l s') :
    s'.burned = s.burned ∨
      ∃ U, l = .begin U ∧ U ≠ 0 ∧ s'.burned = U :: s.burned := by
  have h2 : nextState s l = some s' := h
  cases l with
  | begin U =>
    simp only [nextState] at h2
    by_cases hcond : U ≠ 0 ∧ U ∉ s.burned ∧ U ∉ akeys s.status
        ∧ U ∉ akeys s.infos ∧ U ∉ s.registry
        ∧ s.registry.length < 1000
    · rw [if_pos hcond] at h2
      have hs' : s' = setInfo
          (setStatus { { s with registry := U :: s.registry } with
            burned := U :: s.burned } U .active)
          U ⟨s.commitSeq, [], 0, 0, 0⟩ := (Option.some.inj h2).symm
      subst hs'
      exact Or.inr ⟨U, rfl, hcond.1, burned_begin_succ s U⟩
    · rw [if_neg hcond] at h2; cases h2
  | get U k v =>
    simp only [nextState] at h2
    by_cases hcond : (isActive s U && !isWaiting s U &&
        decide (v = readKey s U k)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = updateInfo s U
          (fun i => { i with opCount := i.opCount + 1 }) :=
        (Option.some.inj h2).symm
      subst hs'; exact Or.inl (burned_updateInfo s U _)
    · rw [if_neg hcond] at h2; cases h2
  | scan U lo hi result =>
    simp only [nextState] at h2
    by_cases hcond : (isActive s U && !isWaiting s U &&
        decide (result = scanResult s U lo hi)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = updateInfo s U
          (fun i => { i with opCount := i.opCount + 1 }) :=
        (Option.some.inj h2).symm
      subst hs'; exact Or.inl (burned_updateInfo s U _)
    · rw [if_neg hcond] at h2; cases h2
  | stage U k v =>
    simp only [nextState] at h2
    by_cases hcond : (isActive s U && !isWaiting s U &&
        decide (lockHolder s k = some U)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = updateInfo s U (fun i => { i with
          staged := aset i.staged k (some v),
          opCount := i.opCount + 1 }) := (Option.some.inj h2).symm
      subst hs'; exact Or.inl (burned_updateInfo s U _)
    · rw [if_neg hcond] at h2; cases h2
  | stageDelete U k =>
    simp only [nextState] at h2
    by_cases hcond : (isActive s U && !isWaiting s U &&
        decide (lockHolder s k = some U)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = updateInfo s U (fun i => { i with
          staged := aset i.staged k none,
          opCount := i.opCount + 1 }) := (Option.some.inj h2).symm
      subst hs'; exact Or.inl (burned_updateInfo s U _)
    · rw [if_neg hcond] at h2; cases h2
  | acquire U k =>
    simp only [nextState] at h2
    split at h2
    · cases h2
    · split at h2
      · split at h2
        · cases h2
        · split at h2
          · have hs' : s' = grantLock s U k false :=
              (Option.some.inj h2).symm
            subst hs'; exact Or.inl (burned_grantLock s U k _)
          · split at h2
            · have hs' : s' = grantLock s U k false :=
                (Option.some.inj h2).symm
              subst hs'; exact Or.inl (burned_grantLock s U k _)
            · cases h2
      · split at h2
        · have hs' : s' = grantLock s U k true :=
            (Option.some.inj h2).symm
          subst hs'; exact Or.inl (burned_grantLock s U k _)
        · split at h2
          · have hs' : s' = s := (Option.some.inj h2).symm
            subst hs'; exact Or.inl rfl
          · have hs' : s' = { s with waiting := aset s.waiting U k } :=
              (Option.some.inj h2).symm
            subst hs'; exact Or.inl rfl
  | applyWrite U k =>
    simp only [nextState] at h2
    by_cases hcond1 : (!isActive s U || isWaiting s U) = true
    · rw [if_pos hcond1] at h2; cases h2
    rw [if_neg hcond1] at h2
    cases hst : alookup (infoOf s U).staged k with
    | none => simp only [hst] at h2; cases h2
    | some sv =>
      simp only [hst] at h2
      by_cases hcond2 : lockHolder s k ≠ some U
      · rw [if_pos hcond2] at h2; cases h2
      rw [if_neg hcond2] at h2
      by_cases hcond3 : (!fcwCreatorOk s U (chainOf s k)) = true
      · rw [if_pos hcond3] at h2; cases h2
      rw [if_neg hcond3] at h2
      cases sv with
      | some v =>
        dsimp only at h2
        by_cases hcond4 : (!fcwDeleterOk s U (chainOf s k)) = true
        · rw [if_pos hcond4] at h2; cases h2
        · rw [if_neg hcond4] at h2
          have hs' : s' = consumeStaged
              (setChain s k (⟨U, 0, v⟩ :: chainOf s k)) U k :=
            (Option.some.inj h2).symm
          subst hs'
          exact Or.inl (by rw [burned_consumeStaged, burned_setChain])
      | none =>
        dsimp only at h2
        cases hch : chainOf s k with
        | nil =>
          simp only [hch] at h2
          have hs' : s' = consumeStaged s U k :=
            (Option.some.inj h2).symm
          subst hs'; exact Or.inl (burned_consumeStaged s U k)
        | cons v rest =>
          simp only [hch] at h2
          by_cases hcond4 : v.deleter ≠ 0 ∧ v.deleter ≠ U
          · rw [if_pos hcond4] at h2; cases h2
          · rw [if_neg hcond4] at h2
            have hs' : s' = consumeStaged
                (setChain s k ({ v with deleter := U } :: rest)) U k :=
              (Option.some.inj h2).symm
            subst hs'
            exact Or.inl (by rw [burned_consumeStaged, burned_setChain])
  | commit U =>
    simp only [nextState] at h2
    by_cases hcond1 : (!isActive s U || isWaiting s U) = true
    · rw [if_pos hcond1] at h2; cases h2
    rw [if_neg hcond1] at h2
    by_cases hcond2 : (!(infoOf s U).staged.isEmpty) = true
    · rw [if_pos hcond2] at h2; cases h2
    rw [if_neg hcond2] at h2
    have hs' : s' = terminate { s with commitSeq := s.commitSeq + 1 } U
        (.committed (s.commitSeq + 1)) := (Option.some.inj h2).symm
    subst hs'; exact Or.inl (burned_commit_succ s U)
  | abort U =>
    simp only [nextState] at h2
    by_cases hcond : (!isActive s U) = true
    · rw [if_pos hcond] at h2; cases h2
    rw [if_neg hcond] at h2
    have hs' : s' = abortEffect s U := (Option.some.inj h2).symm
    subst hs'; exact Or.inl (burned_abort_succ s U)
  | timeoutAbort U =>
    simp only [nextState] at h2
    by_cases hcond : (!isActive s U || !isWaiting s U) = true
    · rw [if_pos hcond] at h2; cases h2
    rw [if_neg hcond] at h2
    have hs' : s' = abortEffect s U := (Option.some.inj h2).symm
    subst hs'; exact Or.inl (burned_abort_succ s U)
  | deadlockAbort U =>
    simp only [nextState] at h2
    by_cases hcond : (!isActive s U || !victimOk s U) = true
    · rw [if_pos hcond] at h2; cases h2
    rw [if_neg hcond] at h2
    have hs' : s' = abortEffect s U := (Option.some.inj h2).symm
    subst hs'; exact Or.inl (burned_abort_succ s U)
  | dropOutcome U =>
    simp only [nextState] at h2
    cases hst : statusOf s U with
    | committed csn =>
      simp only [hst] at h2
      by_cases hcond : csn ≤ horizon s
      · rw [if_pos hcond] at h2
        have hs' : s' = clearStatus s U := (Option.some.inj h2).symm
        subst hs'; exact Or.inl (burned_clearStatus s U)
      · rw [if_neg hcond] at h2; cases h2
    | aborted =>
      simp only [hst] at h2
      by_cases hcond : (decide (U ∈ s.roundAborted) && s.passComplete
          && deferralsDrained s U) = true
      · rw [if_pos hcond] at h2
        have hs' : s' = clearStatus s U := (Option.some.inj h2).symm
        subst hs'; exact Or.inl (burned_clearStatus s U)
      · rw [if_neg hcond] at h2; cases h2
    | active => simp only [hst] at h2; cases h2
    | unknown => simp only [hst] at h2; cases h2
  | beginCollectionRound =>
    simp only [nextState] at h2
    have hs' : s' = { s with
        roundAborted := (akeys s.status).filter (fun x =>
          match statusOf s x with
          | .aborted => true
          | _ => false),
        passComplete := false } := (Option.some.inj h2).symm
    subst hs'; exact Or.inl rfl
  | completeCollectionPass =>
    simp only [nextState] at h2
    have hs' : s' = { s with passComplete := true } :=
      (Option.some.inj h2).symm
    subst hs'; exact Or.inl rfl
  | recordDeferral U n =>
    simp only [nextState] at h2
    by_cases hcond : (decide (U ∈ s.roundAborted) &&
        decide (n ∈ s.tickets)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = { s with deferrals := s.deferrals ++ [(U, n)] } :=
        (Option.some.inj h2).symm
      subst hs'; exact Or.inl rfl
    · rw [if_neg hcond] at h2; cases h2
  | issueTicket n =>
    simp only [nextState] at h2
    by_cases hcond : (decide (n ∉ s.tickets)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = { s with tickets := n :: s.tickets } :=
        (Option.some.inj h2).symm
      subst hs'; exact Or.inl rfl
    · rw [if_neg hcond] at h2; cases h2
  | retireTicket n =>
    simp only [nextState] at h2
    by_cases hcond : (decide (n ∈ s.tickets)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = { s with
          tickets := s.tickets.filter (fun m => m != n) } :=
        (Option.some.inj h2).symm
      subst hs'; exact Or.inl rfl
    · rw [if_neg hcond] at h2; cases h2

/-- The burned set only grows at a step. -/
theorem burned_step_mono {s s' : State} (l : Label)
    (h : Step s l s') {T : TxId} (hT : T ∈ s.burned) :
    T ∈ s'.burned := by
  rcases burned_step_eq l h with heq | ⟨U, -, -, heq⟩
  · rw [heq]; exact hT
  · rw [heq]; exact List.mem_cons_of_mem _ hT

/-- The sentinel `0` never enters the burned set at a
step. -/
theorem zero_not_burned_step {s s' : State} (l : Label)
    (h : Step s l s') (h0 : 0 ∉ s.burned) : 0 ∉ s'.burned := by
  rcases burned_step_eq l h with heq | ⟨U, -, hU, heq⟩
  · rw [heq]; exact h0
  · rw [heq]
    intro hmem
    rcases List.mem_cons.mp hmem with h0U | hmem
    · exact hU h0U.symm
    · exact h0 hmem

/-- The burned set is monotone along a run. -/
theorem burned_mono_run {T : TxId} :
    ∀ (ls : List Label) (s₀ s : State), T ∈ s₀.burned →
      runFrom s₀ ls = some s → T ∈ s.burned := by
  intro ls
  induction ls with
  | nil =>
    intro s₀ s hT hr
    have hss : s₀ = s := Option.some.inj hr
    subst hss; exact hT
  | cons l ls ih =>
    intro s₀ s hT hr
    cases hnext : nextState s₀ l with
    | none => simp only [runFrom, hnext] at hr; cases hr
    | some s₁ =>
      simp only [runFrom, hnext] at hr
      exact ih s₁ s (burned_step_mono l hnext hT) hr

/-- A transaction in the burned set cannot begin: the
step is disabled outright. -/
theorem begin_none_of_burned {s : State} {T : TxId}
    (hT : T ∈ s.burned) : nextState s (.begin T) = none := by
  simp only [nextState]
  rw [if_neg]
  intro hcond
  exact hcond.2.1 hT

/-- The sentinel `0` is in no reachable state's burned
set. -/
theorem zero_not_burned_of_execution {ls : List Label} {s : State}
    (h : Execution ls s) : 0 ∉ s.burned := by
  have key : ∀ (ls : List Label) (s₀ s : State),
      0 ∉ s₀.burned → runFrom s₀ ls = some s → 0 ∉ s.burned := by
    intro ls
    induction ls with
    | nil =>
      intro s₀ s h0 hr
      have hss : s₀ = s := Option.some.inj hr
      subst hss; exact h0
    | cons l ls ih =>
      intro s₀ s h0 hr
      cases hnext : nextState s₀ l with
      | none => simp only [runFrom, hnext] at hr; cases hr
      | some s₁ =>
        simp only [runFrom, hnext] at hr
        exact ih s₁ s (zero_not_burned_step l hnext h0) hr
  have h' : runFrom initialState ls = some s := h
  exact key ls initialState s (by simp [initialState]) h'

/-! ### Well-formedness along steps and executions -/

/-- Well-formedness is preserved at any single step
(dispatches to the per-label S2.1 lemmas). -/
theorem wf_step_any {s s' : State} (hWF : WellFormed s)
    (l : Label) (h : Step s l s') : WellFormed s' := by
  cases l with
  | begin T => exact wf_step_begin hWF h
  | get T k v => exact wf_step_get hWF h
  | scan T lo hi result => exact wf_step_scan hWF h
  | stage T k v => exact wf_step_stage hWF h
  | stageDelete T k => exact wf_step_stageDelete hWF h
  | acquire T k => exact wf_step_acquire hWF h
  | applyWrite T k => exact wf_step_applyWrite hWF h
  | commit T => exact wf_step_commit hWF h
  | abort T => exact wf_step_abort hWF h
  | timeoutAbort T => exact wf_step_timeoutAbort hWF h
  | deadlockAbort T => exact wf_step_deadlockAbort hWF h
  | dropOutcome T => exact wf_step_dropOutcome hWF h
  | beginCollectionRound => exact wf_step_beginCollectionRound hWF h
  | completeCollectionPass => exact wf_step_completeCollectionPass hWF h
  | recordDeferral T n => exact wf_step_recordDeferral hWF h
  | issueTicket n => exact wf_step_issueTicket hWF h
  | retireTicket n => exact wf_step_retireTicket hWF h

/-- Every state of an execution is well-formed. -/
theorem wf_of_execution {ls : List Label} {s : State}
    (h : Execution ls s) : WellFormed s := by
  have key : ∀ (ls : List Label) (s₀ s : State),
      WellFormed s₀ → runFrom s₀ ls = some s → WellFormed s := by
    intro ls
    induction ls with
    | nil =>
      intro s₀ s hWF hr
      have hss : s₀ = s := Option.some.inj hr
      subst hss; exact hWF
    | cons l ls ih =>
      intro s₀ s hWF hr
      cases hnext : nextState s₀ l with
      | none => simp only [runFrom, hnext] at hr; cases hr
      | some s₁ =>
        simp only [runFrom, hnext] at hr
        exact ih s₁ s (wf_step_any hWF l hnext) hr
  have h' : runFrom initialState ls = some s := h
  exact key ls initialState s wellFormed_initial h'

/-! ### Small frame facts for `statusOf` / `infoOf` -/

/-- `statusOf` does not read the registry or burned
fields. -/
theorem statusOf_registry_burned_update (s : State)
    (r b : List TxId) (x : TxId) :
    statusOf { { s with registry := r } with burned := b } x =
      statusOf s x := rfl

/-- `statusOf` does not read `commitSeq`. -/
theorem statusOf_commitSeq_update (s : State) (n : Nat)
    (x : TxId) :
    statusOf { s with commitSeq := n } x = statusOf s x := rfl

/-- `infoOf` does not read the registry or burned
fields. -/
theorem infoOf_registry_burned_update (s : State)
    (r b : List TxId) (x : TxId) :
    infoOf { { s with registry := r } with burned := b } x =
      infoOf s x := rfl

/-- `infoOf` does not read `commitSeq`. -/
theorem infoOf_commitSeq_update (s : State) (n : Nat)
    (x : TxId) :
    infoOf { s with commitSeq := n } x = infoOf s x := rfl

/-- `statusOf` does not read the staged bookkeeping that
`consumeStaged` updates. -/
theorem statusOf_consumeStaged (s : State) (T : TxId)
    (k : Key) (x : TxId) :
    statusOf (consumeStaged s T k) x = statusOf s x :=
  statusOf_updateInfo s T _ x

/-- `snapshotOf` does not read the staged bookkeeping
that `consumeStaged` updates (its `updateInfo` function
preserves the snapshot field). -/
theorem snapshotOf_consumeStaged (s : State) (T : TxId)
    (k : Key) (x : TxId) :
    snapshotOf (consumeStaged s T k) x = snapshotOf s x :=
  snapshotOf_updateInfo s T
    (fun i => { i with
      staged := aremove i.staged k,
      opCount := i.opCount + 1,
      updateCount := i.updateCount + 1 })
    (fun i => rfl) x

/-- `snapshotOf` does not read the content field. -/
theorem snapshotOf_setChain (s : State) (k : Key)
    (ch : List Version) (x : TxId) :
    snapshotOf (setChain s k ch) x = snapshotOf s x := by
  unfold snapshotOf
  rw [infoOf_setChain]

/-- The commit successor's `commitSeq`. -/
theorem commitSeq_commit_succ (s : State) (T : TxId) :
    (terminate { s with commitSeq := s.commitSeq + 1 } T
      (.committed (s.commitSeq + 1))).commitSeq =
      s.commitSeq + 1 := by
  rw [commitSeq_terminate]

/-- From a negated disabled-test, the transaction is
active. -/
theorem isActive_of_not_disabled {s : State} {U : TxId}
    {b : Bool} (h : (!isActive s U || b) = true → False) :
    isActive s U = true := by
  cases hia : isActive s U with
  | true => rfl
  | false =>
    exfalso
    apply h
    simp [hia]

/-- From a negated disabled-test, the transaction is
active (single-test form). -/
theorem isActive_of_not_disabled1 {s : State} {U : TxId}
    (h : (!isActive s U) = true → False) :
    isActive s U = true := by
  cases hia : isActive s U with
  | true => rfl
  | false =>
    exfalso
    apply h
    simp [hia]

/-- A status entry whose value is not `.unknown` puts
its key in `akeys s.status`. -/
theorem mem_akeys_of_statusOf_ne {s : State} {T : TxId}
    {st : TxStatus} (h : statusOf s T = st)
    (hne : st ≠ .unknown) : T ∈ akeys s.status := by
  have hlk : alookup s.status T = some st := by
    cases hlk : alookup s.status T with
    | none =>
      exfalso
      apply hne
      have h2 : statusOf s T = .unknown := by
        show (alookup s.status T).getD .unknown = .unknown
        rw [hlk]
        rfl
      rw [h] at h2
      exact h2
    | some v =>
      have hv : v = st := by
        have h2 : statusOf s T = v := by
          show (alookup s.status T).getD .unknown = v
          rw [hlk]
          rfl
        rw [h] at h2
        exact h2.symm
      exact congrArg some hv
  exact mem_akeys_of_mem (mem_of_alookup hlk)

/-- An active transaction is in the burned set (its
status entry is mentioned, and mentioned IDs are
burned). -/
theorem burned_of_isActive {s : State} (hWF : WellFormed s)
    {T : TxId} (h : isActive s T = true) : T ∈ s.burned := by
  have hst : statusOf s T = .active := isActive_iff.mp h
  have hmem : T ∈ akeys s.status :=
    mem_akeys_of_statusOf_ne hst (by simp)
  obtain ⟨st, hentry⟩ := exists_of_mem_akeys hmem
  exact hWF.burnedCoherence.status _ hentry

/-! ### The `statusOf` effect of a step, case by case -/

/-- **Step specification for `statusOf`.** At any step,
the status function either does not change at all, or
changes at exactly the stepped transaction, in the way
the label prescribes. The side facts a later argument
needs are carried along: a begun ID was unburned and
status-free; a committing or aborting ID was active. -/
theorem statusOf_step_spec {s s' : State} (l : Label)
    (h : Step s l s') :
    (∀ x, statusOf s' x = statusOf s x)
    ∨ (∃ U, l = .begin U ∧ U ∉ s.burned ∧ U ∉ akeys s.status ∧
        ∀ x, statusOf s' x =
          if x = U then .active else statusOf s x)
    ∨ (∃ U, l = .commit U ∧ statusOf s U = .active ∧
        ∀ x, statusOf s' x =
          if x = U then .committed (s.commitSeq + 1)
          else statusOf s x)
    ∨ (∃ U, (l = .abort U ∨ l = .timeoutAbort U ∨
          l = .deadlockAbort U) ∧ statusOf s U = .active ∧
        ∀ x, statusOf s' x =
          if x = U then .aborted else statusOf s x)
    ∨ (∃ U, l = .dropOutcome U ∧
        ∀ x, statusOf s' x =
          if x = U then .unknown else statusOf s x) := by
  have h2 : nextState s l = some s' := h
  cases l with
  | begin U =>
    simp only [nextState] at h2
    by_cases hcond : U ≠ 0 ∧ U ∉ s.burned ∧ U ∉ akeys s.status
        ∧ U ∉ akeys s.infos ∧ U ∉ s.registry
        ∧ s.registry.length < 1000
    · rw [if_pos hcond] at h2
      have hs' : s' = setInfo
          (setStatus { { s with registry := U :: s.registry } with
            burned := U :: s.burned } U .active)
          U ⟨s.commitSeq, [], 0, 0, 0⟩ := (Option.some.inj h2).symm
      subst hs'
      exact Or.inr (Or.inl ⟨U, rfl, hcond.2.1, hcond.2.2.1,
        fun x => by
          rw [statusOf_setInfo, statusOf_setStatus,
            statusOf_registry_burned_update]⟩)
    · rw [if_neg hcond] at h2; cases h2
  | get U k v =>
    simp only [nextState] at h2
    by_cases hcond : (isActive s U && !isWaiting s U &&
        decide (v = readKey s U k)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = updateInfo s U
          (fun i => { i with opCount := i.opCount + 1 }) :=
        (Option.some.inj h2).symm
      subst hs'
      exact Or.inl (fun x => statusOf_updateInfo s U _ x)
    · rw [if_neg hcond] at h2; cases h2
  | scan U lo hi result =>
    simp only [nextState] at h2
    by_cases hcond : (isActive s U && !isWaiting s U &&
        decide (result = scanResult s U lo hi)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = updateInfo s U
          (fun i => { i with opCount := i.opCount + 1 }) :=
        (Option.some.inj h2).symm
      subst hs'
      exact Or.inl (fun x => statusOf_updateInfo s U _ x)
    · rw [if_neg hcond] at h2; cases h2
  | stage U k v =>
    simp only [nextState] at h2
    by_cases hcond : (isActive s U && !isWaiting s U &&
        decide (lockHolder s k = some U)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = updateInfo s U (fun i => { i with
          staged := aset i.staged k (some v),
          opCount := i.opCount + 1 }) := (Option.some.inj h2).symm
      subst hs'
      exact Or.inl (fun x => statusOf_updateInfo s U _ x)
    · rw [if_neg hcond] at h2; cases h2
  | stageDelete U k =>
    simp only [nextState] at h2
    by_cases hcond : (isActive s U && !isWaiting s U &&
        decide (lockHolder s k = some U)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = updateInfo s U (fun i => { i with
          staged := aset i.staged k none,
          opCount := i.opCount + 1 }) := (Option.some.inj h2).symm
      subst hs'
      exact Or.inl (fun x => statusOf_updateInfo s U _ x)
    · rw [if_neg hcond] at h2; cases h2
  | acquire U k =>
    simp only [nextState] at h2
    split at h2
    · cases h2
    · split at h2
      · split at h2
        · cases h2
        · split at h2
          · have hs' : s' = grantLock s U k false :=
              (Option.some.inj h2).symm
            subst hs'
            exact Or.inl (fun x => statusOf_grantLock s U k _ x)
          · split at h2
            · have hs' : s' = grantLock s U k false :=
                (Option.some.inj h2).symm
              subst hs'
              exact Or.inl (fun x => statusOf_grantLock s U k _ x)
            · cases h2
      · split at h2
        · have hs' : s' = grantLock s U k true :=
            (Option.some.inj h2).symm
          subst hs'
          exact Or.inl (fun x => statusOf_grantLock s U k _ x)
        · split at h2
          · have hs' : s' = s := (Option.some.inj h2).symm
            subst hs'
            exact Or.inl (fun x => rfl)
          · have hs' : s' = { s with waiting := aset s.waiting U k } :=
              (Option.some.inj h2).symm
            subst hs'
            exact Or.inl (fun x => rfl)
  | applyWrite U k =>
    simp only [nextState] at h2
    by_cases hcond1 : (!isActive s U || isWaiting s U) = true
    · rw [if_pos hcond1] at h2; cases h2
    rw [if_neg hcond1] at h2
    cases hst : alookup (infoOf s U).staged k with
    | none => simp only [hst] at h2; cases h2
    | some sv =>
      simp only [hst] at h2
      by_cases hcond2 : lockHolder s k ≠ some U
      · rw [if_pos hcond2] at h2; cases h2
      rw [if_neg hcond2] at h2
      by_cases hcond3 : (!fcwCreatorOk s U (chainOf s k)) = true
      · rw [if_pos hcond3] at h2; cases h2
      rw [if_neg hcond3] at h2
      cases sv with
      | some v =>
        dsimp only at h2
        by_cases hcond4 : (!fcwDeleterOk s U (chainOf s k)) = true
        · rw [if_pos hcond4] at h2; cases h2
        · rw [if_neg hcond4] at h2
          have hs' : s' = consumeStaged
              (setChain s k (⟨U, 0, v⟩ :: chainOf s k)) U k :=
            (Option.some.inj h2).symm
          subst hs'
          exact Or.inl (fun x => by
            rw [statusOf_consumeStaged, statusOf_setChain])
      | none =>
        dsimp only at h2
        cases hch : chainOf s k with
        | nil =>
          simp only [hch] at h2
          have hs' : s' = consumeStaged s U k :=
            (Option.some.inj h2).symm
          subst hs'
          exact Or.inl (fun x => statusOf_consumeStaged s U k x)
        | cons v rest =>
          simp only [hch] at h2
          by_cases hcond4 : v.deleter ≠ 0 ∧ v.deleter ≠ U
          · rw [if_pos hcond4] at h2; cases h2
          · rw [if_neg hcond4] at h2
            have hs' : s' = consumeStaged
                (setChain s k ({ v with deleter := U } :: rest)) U k :=
              (Option.some.inj h2).symm
            subst hs'
            exact Or.inl (fun x => by
              rw [statusOf_consumeStaged, statusOf_setChain])
  | commit U =>
    simp only [nextState] at h2
    by_cases hcond1 : (!isActive s U || isWaiting s U) = true
    · rw [if_pos hcond1] at h2; cases h2
    rw [if_neg hcond1] at h2
    by_cases hcond2 : (!(infoOf s U).staged.isEmpty) = true
    · rw [if_pos hcond2] at h2; cases h2
    rw [if_neg hcond2] at h2
    have hs' : s' = terminate { s with commitSeq := s.commitSeq + 1 } U
        (.committed (s.commitSeq + 1)) := (Option.some.inj h2).symm
    subst hs'
    exact Or.inr (Or.inr (Or.inl ⟨U, rfl,
      isActive_iff.mp (isActive_of_not_disabled hcond1),
      fun x => by
        rw [statusOf_terminate, statusOf_commitSeq_update]⟩))
  | abort U =>
    simp only [nextState] at h2
    by_cases hcond : (!isActive s U) = true
    · rw [if_pos hcond] at h2; cases h2
    rw [if_neg hcond] at h2
    have hs' : s' = abortEffect s U := (Option.some.inj h2).symm
    subst hs'
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨U, Or.inl rfl,
      isActive_iff.mp (isActive_of_not_disabled1 hcond),
      fun x => by
        show statusOf (terminate (eraseTxEffects s U) U .aborted) x =
          (if x = U then .aborted else statusOf s x)
        rw [statusOf_terminate, statusOf_eraseTxEffects]⟩)))
  | timeoutAbort U =>
    simp only [nextState] at h2
    by_cases hcond : (!isActive s U || !isWaiting s U) = true
    · rw [if_pos hcond] at h2; cases h2
    rw [if_neg hcond] at h2
    have hs' : s' = abortEffect s U := (Option.some.inj h2).symm
    subst hs'
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨U,
      Or.inr (Or.inl rfl),
      isActive_iff.mp (isActive_of_not_disabled hcond),
      fun x => by
        show statusOf (terminate (eraseTxEffects s U) U .aborted) x =
          (if x = U then .aborted else statusOf s x)
        rw [statusOf_terminate, statusOf_eraseTxEffects]⟩)))
  | deadlockAbort U =>
    simp only [nextState] at h2
    by_cases hcond : (!isActive s U || !victimOk s U) = true
    · rw [if_pos hcond] at h2; cases h2
    rw [if_neg hcond] at h2
    have hs' : s' = abortEffect s U := (Option.some.inj h2).symm
    subst hs'
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨U,
      Or.inr (Or.inr rfl),
      isActive_iff.mp (isActive_of_not_disabled hcond),
      fun x => by
        show statusOf (terminate (eraseTxEffects s U) U .aborted) x =
          (if x = U then .aborted else statusOf s x)
        rw [statusOf_terminate, statusOf_eraseTxEffects]⟩)))
  | dropOutcome U =>
    simp only [nextState] at h2
    cases hst : statusOf s U with
    | committed csn =>
      simp only [hst] at h2
      by_cases hcond : csn ≤ horizon s
      · rw [if_pos hcond] at h2
        have hs' : s' = clearStatus s U := (Option.some.inj h2).symm
        subst hs'
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨U, rfl,
          fun x => statusOf_clearStatus s U x⟩)))
      · rw [if_neg hcond] at h2; cases h2
    | aborted =>
      simp only [hst] at h2
      by_cases hcond : (decide (U ∈ s.roundAborted) && s.passComplete
          && deferralsDrained s U) = true
      · rw [if_pos hcond] at h2
        have hs' : s' = clearStatus s U := (Option.some.inj h2).symm
        subst hs'
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨U, rfl,
          fun x => statusOf_clearStatus s U x⟩)))
      · rw [if_neg hcond] at h2; cases h2
    | active => simp only [hst] at h2; cases h2
    | unknown => simp only [hst] at h2; cases h2
  | beginCollectionRound =>
    simp only [nextState] at h2
    have hs' : s' = { s with
        roundAborted := (akeys s.status).filter (fun x =>
          match statusOf s x with
          | .aborted => true
          | _ => false),
        passComplete := false } := (Option.some.inj h2).symm
    subst hs'
    exact Or.inl (fun x => rfl)
  | completeCollectionPass =>
    simp only [nextState] at h2
    have hs' : s' = { s with passComplete := true } :=
      (Option.some.inj h2).symm
    subst hs'
    exact Or.inl (fun x => rfl)
  | recordDeferral U n =>
    simp only [nextState] at h2
    by_cases hcond : (decide (U ∈ s.roundAborted) &&
        decide (n ∈ s.tickets)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = { s with deferrals := s.deferrals ++ [(U, n)] } :=
        (Option.some.inj h2).symm
      subst hs'
      exact Or.inl (fun x => rfl)
    · rw [if_neg hcond] at h2; cases h2
  | issueTicket n =>
    simp only [nextState] at h2
    by_cases hcond : (decide (n ∉ s.tickets)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = { s with tickets := n :: s.tickets } :=
        (Option.some.inj h2).symm
      subst hs'
      exact Or.inl (fun x => rfl)
    · rw [if_neg hcond] at h2; cases h2
  | retireTicket n =>
    simp only [nextState] at h2
    by_cases hcond : (decide (n ∈ s.tickets)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = { s with
          tickets := s.tickets.filter (fun m => m != n) } :=
        (Option.some.inj h2).symm
      subst hs'
      exact Or.inl (fun x => rfl)
    · rw [if_neg hcond] at h2; cases h2

/-- **Backward step lemma.** A committed status at the
end of a step either was already committed before it,
with the same csn, or the step is the commit itself,
which publishes `commitSeq + 1`. -/
theorem statusOf_step_back {s s' : State} (l : Label)
    (h : Step s l s') {T : TxId} {csn : Nat}
    (h' : statusOf s' T = .committed csn) :
    statusOf s T = .committed csn ∨
      (l = .commit T ∧ csn = s.commitSeq + 1) := by
  rcases statusOf_step_spec l h with hspec
    | ⟨U, -, -, -, hspec⟩ | ⟨U, hl, -, hspec⟩
    | ⟨U, -, -, hspec⟩ | ⟨U, -, hspec⟩
  · have hT := hspec T
    rw [hT] at h'
    exact Or.inl h'
  · have hT := hspec T
    by_cases hTU : T = U
    · subst hTU
      rw [if_pos rfl] at hT
      rw [hT] at h'
      cases h'
    · rw [if_neg hTU] at hT
      rw [hT] at h'
      exact Or.inl h'
  · have hT := hspec T
    by_cases hTU : T = U
    · subst hTU
      rw [if_pos rfl] at hT
      have hcc : s.commitSeq + 1 = csn :=
        TxStatus.committed.inj (hT.symm.trans h')
      exact Or.inr ⟨hl, hcc.symm⟩
    · rw [if_neg hTU] at hT
      rw [hT] at h'
      exact Or.inl h'
  · have hT := hspec T
    by_cases hTU : T = U
    · subst hTU
      rw [if_pos rfl] at hT
      rw [hT] at h'
      cases h'
    · rw [if_neg hTU] at hT
      rw [hT] at h'
      exact Or.inl h'
  · have hT := hspec T
    by_cases hTU : T = U
    · subst hTU
      rw [if_pos rfl] at hT
      rw [hT] at h'
      cases h'
    · rw [if_neg hTU] at hT
      rw [hT] at h'
      exact Or.inl h'

/-- **Backward run lemma.** A committed status at the
end of a run either was already committed at its start,
with the same csn, or the run contains the commit
step. -/
theorem statusOf_committed_back_run :
    ∀ (ls : List Label) (s₀ s : State) {T : TxId} {csn : Nat},
      runFrom s₀ ls = some s → statusOf s T = .committed csn →
      statusOf s₀ T = .committed csn ∨ (.commit T) ∈ ls := by
  intro ls
  induction ls with
  | nil =>
    intro s₀ s T csn hr h'
    have hss : s₀ = s := Option.some.inj hr
    subst hss
    exact Or.inl h'
  | cons l ls ih =>
    intro s₀ s T csn hr h'
    cases hnext : nextState s₀ l with
    | none => simp only [runFrom, hnext] at hr; cases hr
    | some s₁ =>
      simp only [runFrom, hnext] at hr
      rcases ih s₁ s hr h' with hback | hmem
      · rcases statusOf_step_back l hnext hback with h1 | ⟨hl, -⟩
        · exact Or.inl h1
        · exact Or.inr (by rw [hl]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ hmem)

/-! ### Splitting a run at a chosen step -/

/-- A run whose label list has the form `ls₁ ++ l :: ls₂`
splits at the displayed step: a prefix run to `s_b`, the
step itself to `s₁`, and the suffix run from `s₁`. -/
theorem runFrom_split_cons {ls₁ : List Label} :
    ∀ (s₀ : State) (l : Label) (ls₂ : List Label) (s : State),
      runFrom s₀ (ls₁ ++ l :: ls₂) = some s →
      ∃ s_b s₁, runFrom s₀ ls₁ = some s_b ∧
        nextState s_b l = some s₁ ∧ runFrom s₁ ls₂ = some s := by
  induction ls₁ with
  | nil =>
    intro s₀ l ls₂ s h
    cases hnext : nextState s₀ l with
    | none => simp only [List.nil_append, runFrom, hnext] at h; cases h
    | some s₁ =>
      simp only [List.nil_append, runFrom, hnext] at h
      exact ⟨s₀, s₁, rfl, hnext, h⟩
  | cons l' ls₁ ih =>
    intro s₀ l ls₂ s h
    cases hnext : nextState s₀ l' with
    | none =>
      simp only [List.cons_append, runFrom, hnext] at h; cases h
    | some s₁ =>
      simp only [List.cons_append, runFrom, hnext] at h
      obtain ⟨s_b, s₂, hpre, hstep, hrun⟩ := ih s₁ l ls₂ s h
      refine ⟨s_b, s₂, ?_, hstep, hrun⟩
      simp only [runFrom, hnext]
      exact hpre

/-! ### The `begin` successor's relevant fields -/

/-- At a `begin Tj` successor, the begun transaction is
active, its snapshot is the pre-step `commitSeq`, and
`commitSeq` itself is unchanged. -/
theorem begin_succ_facts {s_b s₁ : State} {Tj : TxId}
    (h : nextState s_b (.begin Tj) = some s₁) :
    s₁.commitSeq = s_b.commitSeq ∧ statusOf s₁ Tj = .active ∧
      snapshotOf s₁ Tj = s_b.commitSeq := by
  simp only [nextState] at h
  by_cases hcond : Tj ≠ 0 ∧ Tj ∉ s_b.burned ∧
      Tj ∉ akeys s_b.status ∧ Tj ∉ akeys s_b.infos ∧
      Tj ∉ s_b.registry ∧ s_b.registry.length < 1000
  · rw [if_pos hcond] at h
    have hs₁ : s₁ = setInfo
        (setStatus { { s_b with registry := Tj :: s_b.registry } with
          burned := Tj :: s_b.burned } Tj .active)
        Tj ⟨s_b.commitSeq, [], 0, 0, 0⟩ := (Option.some.inj h).symm
    subst hs₁
    refine ⟨?_, ?_, ?_⟩
    · rw [commitSeq_setInfo, commitSeq_setStatus]
    · rw [statusOf_setInfo, statusOf_setStatus, if_pos rfl]
    · unfold snapshotOf
      rw [infoOf_setInfo, if_pos rfl]
  · rw [if_neg hcond] at h; cases h

/-! ### The `snapshotOf` effect of a step -/

/-- **Step cases for `snapshotOf`.** At any step, the
snapshot of `Tj` either does not change, or the step is
`Tj`'s own `begin` (which sets it to the pre-step
`commitSeq`), or the step terminates `Tj` — in which
case its final status is recorded here as well. Every
`updateInfo` the model performs preserves the snapshot
field, and `clearStatus` does not touch `infos` at all,
so no other step moves a snapshot. -/
theorem snapshotOf_step_cases {s s' : State} (l : Label)
    (h : Step s l s') (Tj : TxId) :
    snapshotOf s' Tj = snapshotOf s Tj
    ∨ (l = .begin Tj ∧ snapshotOf s' Tj = s.commitSeq)
    ∨ ((l = .commit Tj ∧
          statusOf s' Tj = .committed (s.commitSeq + 1)) ∨
        (l = .abort Tj ∧ statusOf s' Tj = .aborted) ∨
        (l = .timeoutAbort Tj ∧ statusOf s' Tj = .aborted) ∨
        (l = .deadlockAbort Tj ∧ statusOf s' Tj = .aborted)) := by
  have h2 : nextState s l = some s' := h
  cases l with
  | begin U =>
    simp only [nextState] at h2
    by_cases hcond : U ≠ 0 ∧ U ∉ s.burned ∧ U ∉ akeys s.status
        ∧ U ∉ akeys s.infos ∧ U ∉ s.registry
        ∧ s.registry.length < 1000
    · rw [if_pos hcond] at h2
      have hs' : s' = setInfo
          (setStatus { { s with registry := U :: s.registry } with
            burned := U :: s.burned } U .active)
          U ⟨s.commitSeq, [], 0, 0, 0⟩ := (Option.some.inj h2).symm
      subst hs'
      by_cases hTU : Tj = U
      · subst hTU
        exact Or.inr (Or.inl ⟨rfl, by
          unfold snapshotOf
          rw [infoOf_setInfo, if_pos rfl]⟩)
      · exact Or.inl (by
          unfold snapshotOf
          rw [infoOf_setInfo, if_neg hTU, infoOf_setStatus,
            infoOf_registry_burned_update])
    · rw [if_neg hcond] at h2; cases h2
  | get U k v =>
    simp only [nextState] at h2
    by_cases hcond : (isActive s U && !isWaiting s U &&
        decide (v = readKey s U k)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = updateInfo s U
          (fun i => { i with opCount := i.opCount + 1 }) :=
        (Option.some.inj h2).symm
      subst hs'
      exact Or.inl (snapshotOf_updateInfo s U
        (fun i => { i with opCount := i.opCount + 1 })
        (fun i => rfl) Tj)
    · rw [if_neg hcond] at h2; cases h2
  | scan U lo hi result =>
    simp only [nextState] at h2
    by_cases hcond : (isActive s U && !isWaiting s U &&
        decide (result = scanResult s U lo hi)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = updateInfo s U
          (fun i => { i with opCount := i.opCount + 1 }) :=
        (Option.some.inj h2).symm
      subst hs'
      exact Or.inl (snapshotOf_updateInfo s U
        (fun i => { i with opCount := i.opCount + 1 })
        (fun i => rfl) Tj)
    · rw [if_neg hcond] at h2; cases h2
  | stage U k v =>
    simp only [nextState] at h2
    by_cases hcond : (isActive s U && !isWaiting s U &&
        decide (lockHolder s k = some U)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = updateInfo s U (fun i => { i with
          staged := aset i.staged k (some v),
          opCount := i.opCount + 1 }) := (Option.some.inj h2).symm
      subst hs'
      exact Or.inl (snapshotOf_updateInfo s U
        (fun i => { i with
          staged := aset i.staged k (some v),
          opCount := i.opCount + 1 })
        (fun i => rfl) Tj)
    · rw [if_neg hcond] at h2; cases h2
  | stageDelete U k =>
    simp only [nextState] at h2
    by_cases hcond : (isActive s U && !isWaiting s U &&
        decide (lockHolder s k = some U)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = updateInfo s U (fun i => { i with
          staged := aset i.staged k none,
          opCount := i.opCount + 1 }) := (Option.some.inj h2).symm
      subst hs'
      exact Or.inl (snapshotOf_updateInfo s U
        (fun i => { i with
          staged := aset i.staged k none,
          opCount := i.opCount + 1 })
        (fun i => rfl) Tj)
    · rw [if_neg hcond] at h2; cases h2
  | acquire U k =>
    simp only [nextState] at h2
    split at h2
    · cases h2
    · split at h2
      · split at h2
        · cases h2
        · split at h2
          · have hs' : s' = grantLock s U k false :=
              (Option.some.inj h2).symm
            subst hs'
            exact Or.inl (snapshotOf_grantLock s U k _ Tj)
          · split at h2
            · have hs' : s' = grantLock s U k false :=
                (Option.some.inj h2).symm
              subst hs'
              exact Or.inl (snapshotOf_grantLock s U k _ Tj)
            · cases h2
      · split at h2
        · have hs' : s' = grantLock s U k true :=
            (Option.some.inj h2).symm
          subst hs'
          exact Or.inl (snapshotOf_grantLock s U k _ Tj)
        · split at h2
          · have hs' : s' = s := (Option.some.inj h2).symm
            subst hs'
            exact Or.inl rfl
          · have hs' : s' = { s with waiting := aset s.waiting U k } :=
              (Option.some.inj h2).symm
            subst hs'
            exact Or.inl (by rfl)
  | applyWrite U k =>
    simp only [nextState] at h2
    by_cases hcond1 : (!isActive s U || isWaiting s U) = true
    · rw [if_pos hcond1] at h2; cases h2
    rw [if_neg hcond1] at h2
    cases hst : alookup (infoOf s U).staged k with
    | none => simp only [hst] at h2; cases h2
    | some sv =>
      simp only [hst] at h2
      by_cases hcond2 : lockHolder s k ≠ some U
      · rw [if_pos hcond2] at h2; cases h2
      rw [if_neg hcond2] at h2
      by_cases hcond3 : (!fcwCreatorOk s U (chainOf s k)) = true
      · rw [if_pos hcond3] at h2; cases h2
      rw [if_neg hcond3] at h2
      cases sv with
      | some v =>
        dsimp only at h2
        by_cases hcond4 : (!fcwDeleterOk s U (chainOf s k)) = true
        · rw [if_pos hcond4] at h2; cases h2
        · rw [if_neg hcond4] at h2
          have hs' : s' = consumeStaged
              (setChain s k (⟨U, 0, v⟩ :: chainOf s k)) U k :=
            (Option.some.inj h2).symm
          subst hs'
          exact Or.inl (by
            rw [snapshotOf_consumeStaged, snapshotOf_setChain])
      | none =>
        dsimp only at h2
        cases hch : chainOf s k with
        | nil =>
          simp only [hch] at h2
          have hs' : s' = consumeStaged s U k :=
            (Option.some.inj h2).symm
          subst hs'
          exact Or.inl (snapshotOf_consumeStaged s U k Tj)
        | cons v rest =>
          simp only [hch] at h2
          by_cases hcond4 : v.deleter ≠ 0 ∧ v.deleter ≠ U
          · rw [if_pos hcond4] at h2; cases h2
          · rw [if_neg hcond4] at h2
            have hs' : s' = consumeStaged
                (setChain s k ({ v with deleter := U } :: rest)) U k :=
              (Option.some.inj h2).symm
            subst hs'
            exact Or.inl (by
              rw [snapshotOf_consumeStaged, snapshotOf_setChain])
  | commit U =>
    simp only [nextState] at h2
    by_cases hcond1 : (!isActive s U || isWaiting s U) = true
    · rw [if_pos hcond1] at h2; cases h2
    rw [if_neg hcond1] at h2
    by_cases hcond2 : (!(infoOf s U).staged.isEmpty) = true
    · rw [if_pos hcond2] at h2; cases h2
    rw [if_neg hcond2] at h2
    have hs' : s' = terminate { s with commitSeq := s.commitSeq + 1 } U
        (.committed (s.commitSeq + 1)) := (Option.some.inj h2).symm
    subst hs'
    by_cases hTU : Tj = U
    · subst hTU
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by
        rw [statusOf_terminate, if_pos rfl]⟩))
    · exact Or.inl (by
        unfold snapshotOf
        rw [infoOf_terminate_of_ne _ _ _ hTU,
          infoOf_commitSeq_update])
  | abort U =>
    simp only [nextState] at h2
    by_cases hcond : (!isActive s U) = true
    · rw [if_pos hcond] at h2; cases h2
    rw [if_neg hcond] at h2
    have hs' : s' = abortEffect s U := (Option.some.inj h2).symm
    subst hs'
    by_cases hTU : Tj = U
    · subst hTU
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by
        show statusOf (terminate (eraseTxEffects s Tj) Tj .aborted) Tj =
          .aborted
        rw [statusOf_terminate, if_pos rfl]⟩)))
    · exact Or.inl (by
        show snapshotOf (terminate (eraseTxEffects s U) U .aborted) Tj =
          snapshotOf s Tj
        unfold snapshotOf
        rw [infoOf_terminate_of_ne _ _ _ hTU, infoOf_eraseTxEffects])
  | timeoutAbort U =>
    simp only [nextState] at h2
    by_cases hcond : (!isActive s U || !isWaiting s U) = true
    · rw [if_pos hcond] at h2; cases h2
    rw [if_neg hcond] at h2
    have hs' : s' = abortEffect s U := (Option.some.inj h2).symm
    subst hs'
    by_cases hTU : Tj = U
    · subst hTU
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by
        show statusOf (terminate (eraseTxEffects s Tj) Tj .aborted) Tj =
          .aborted
        rw [statusOf_terminate, if_pos rfl]⟩))))
    · exact Or.inl (by
        show snapshotOf (terminate (eraseTxEffects s U) U .aborted) Tj =
          snapshotOf s Tj
        unfold snapshotOf
        rw [infoOf_terminate_of_ne _ _ _ hTU, infoOf_eraseTxEffects])
  | deadlockAbort U =>
    simp only [nextState] at h2
    by_cases hcond : (!isActive s U || !victimOk s U) = true
    · rw [if_pos hcond] at h2; cases h2
    rw [if_neg hcond] at h2
    have hs' : s' = abortEffect s U := (Option.some.inj h2).symm
    subst hs'
    by_cases hTU : Tj = U
    · subst hTU
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by
        show statusOf (terminate (eraseTxEffects s Tj) Tj .aborted) Tj =
          .aborted
        rw [statusOf_terminate, if_pos rfl]⟩))))
    · exact Or.inl (by
        show snapshotOf (terminate (eraseTxEffects s U) U .aborted) Tj =
          snapshotOf s Tj
        unfold snapshotOf
        rw [infoOf_terminate_of_ne _ _ _ hTU, infoOf_eraseTxEffects])
  | dropOutcome U =>
    simp only [nextState] at h2
    cases hst : statusOf s U with
    | committed csn =>
      simp only [hst] at h2
      by_cases hcond : csn ≤ horizon s
      · rw [if_pos hcond] at h2
        have hs' : s' = clearStatus s U := (Option.some.inj h2).symm
        subst hs'
        exact Or.inl (by
          unfold snapshotOf
          rw [infoOf_clearStatus])
      · rw [if_neg hcond] at h2; cases h2
    | aborted =>
      simp only [hst] at h2
      by_cases hcond : (decide (U ∈ s.roundAborted) && s.passComplete
          && deferralsDrained s U) = true
      · rw [if_pos hcond] at h2
        have hs' : s' = clearStatus s U := (Option.some.inj h2).symm
        subst hs'
        exact Or.inl (by
          unfold snapshotOf
          rw [infoOf_clearStatus])
      · rw [if_neg hcond] at h2; cases h2
    | active => simp only [hst] at h2; cases h2
    | unknown => simp only [hst] at h2; cases h2
  | beginCollectionRound =>
    simp only [nextState] at h2
    have hs' : s' = { s with
        roundAborted := (akeys s.status).filter (fun x =>
          match statusOf s x with
          | .aborted => true
          | _ => false),
        passComplete := false } := (Option.some.inj h2).symm
    subst hs'
    exact Or.inl (by rfl)
  | completeCollectionPass =>
    simp only [nextState] at h2
    have hs' : s' = { s with passComplete := true } :=
      (Option.some.inj h2).symm
    subst hs'
    exact Or.inl (by rfl)
  | recordDeferral U n =>
    simp only [nextState] at h2
    by_cases hcond : (decide (U ∈ s.roundAborted) &&
        decide (n ∈ s.tickets)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = { s with deferrals := s.deferrals ++ [(U, n)] } :=
        (Option.some.inj h2).symm
      subst hs'
      exact Or.inl (by rfl)
    · rw [if_neg hcond] at h2; cases h2
  | issueTicket n =>
    simp only [nextState] at h2
    by_cases hcond : (decide (n ∉ s.tickets)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = { s with tickets := n :: s.tickets } :=
        (Option.some.inj h2).symm
      subst hs'
      exact Or.inl (by rfl)
    · rw [if_neg hcond] at h2; cases h2
  | retireTicket n =>
    simp only [nextState] at h2
    by_cases hcond : (decide (n ∈ s.tickets)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = { s with
          tickets := s.tickets.filter (fun m => m != n) } :=
        (Option.some.inj h2).symm
      subst hs'
      exact Or.inl (by rfl)
    · rw [if_neg hcond] at h2; cases h2

/-! ### Non-activity persists along a run -/

/-- Once a burned transaction's status is not `.active`
it never becomes `.active` again along a run: the only
step that creates an `.active` entry is `begin`, which
the burned set blocks, and the only steps that touch an
existing entry are the stepped transaction's own commit,
abort, or outcome drop — each of which the step
specification shows moving the entry away from, or
keeping it away from, `.active`. -/
theorem statusOf_ne_active_run :
    ∀ (ls : List Label) (s₀ s : State) {T : TxId},
      runFrom s₀ ls = some s → WellFormed s₀ → T ∈ s₀.burned →
      statusOf s₀ T ≠ .active → statusOf s T ≠ .active := by
  intro ls
  induction ls with
  | nil =>
    intro s₀ s T hr hWF hb hne
    have hss : s₀ = s := Option.some.inj hr
    subst hss
    exact hne
  | cons l ls ih =>
    intro s₀ s T hr hWF hb hne
    cases hnext : nextState s₀ l with
    | none => simp only [runFrom, hnext] at hr; cases hr
    | some s₁ =>
      simp only [runFrom, hnext] at hr
      have hWF₁ : WellFormed s₁ := wf_step_any hWF l hnext
      have hb₁ : T ∈ s₁.burned := burned_step_mono l hnext hb
      rcases statusOf_step_spec l hnext with hspec
        | ⟨U, -, hUb, -, hspec⟩ | ⟨U, -, hact, hspec⟩
        | ⟨U, -, hact, hspec⟩ | ⟨U, -, hspec⟩
      · exact ih s₁ s hr hWF₁ hb₁ (fun hh => hne (by
          rw [← hspec T]; exact hh))
      · have hTU : T ≠ U := fun hh => hUb (hh ▸ hb)
        have h1 : statusOf s₁ T = statusOf s₀ T := by
          rw [hspec T, if_neg hTU]
        exact ih s₁ s hr hWF₁ hb₁ (fun hh => hne (by
          rw [← h1]; exact hh))
      · have hTU : T ≠ U := fun hh => by
          subst hh
          exact hne hact
        have h1 : statusOf s₁ T = statusOf s₀ T := by
          rw [hspec T, if_neg hTU]
        exact ih s₁ s hr hWF₁ hb₁ (fun hh => hne (by
          rw [← h1]; exact hh))
      · have hTU : T ≠ U := fun hh => by
          subst hh
          exact hne hact
        have h1 : statusOf s₁ T = statusOf s₀ T := by
          rw [hspec T, if_neg hTU]
        exact ih s₁ s hr hWF₁ hb₁ (fun hh => hne (by
          rw [← h1]; exact hh))
      · by_cases hTU : T = U
        · subst hTU
          have h1 : statusOf s₁ T = .unknown := by
            rw [hspec T, if_pos rfl]
          exact ih s₁ s hr hWF₁ hb₁ (by
            rw [h1]
            intro hh
            cases hh)
        · have h1 : statusOf s₁ T = statusOf s₀ T := by
            rw [hspec T, if_neg hTU]
          exact ih s₁ s hr hWF₁ hb₁ (fun hh => hne (by
            rw [← h1]; exact hh))

/-! ### Snapshots of a continuously active transaction -/

/-- **Snapshot frame along a run.** If `Tj` is active at
both ends of a run and well-formedness holds at its
start, `Tj`'s snapshot does not move: the only steps
that could move it are `Tj`'s own `begin` (impossible —
`Tj` is already begun and active) and `Tj`'s
termination (impossible — activity at the end, plus
persistence of non-activity, rules it out). -/
theorem snapshotOf_frame_run_of_active :
    ∀ (ls : List Label) (s₁ s : State) {Tj : TxId},
      runFrom s₁ ls = some s → WellFormed s₁ →
      isActive s₁ Tj = true → isActive s Tj = true →
      snapshotOf s Tj = snapshotOf s₁ Tj := by
  intro ls
  induction ls with
  | nil =>
    intro s₁ s Tj hr hWF hact₁ hact
    have hss : s₁ = s := Option.some.inj hr
    subst hss
    rfl
  | cons l ls ih =>
    intro s₁ s Tj hr hWF hact₁ hact
    cases hnext : nextState s₁ l with
    | none => simp only [runFrom, hnext] at hr; cases hr
    | some s₂ =>
      simp only [runFrom, hnext] at hr
      have hWF₂ : WellFormed s₂ := wf_step_any hWF l hnext
      have hb₁ : Tj ∈ s₁.burned := burned_of_isActive hWF hact₁
      have hb₂ : Tj ∈ s₂.burned := burned_step_mono l hnext hb₁
      have hact₂ : isActive s₂ Tj = true := by
        by_cases hh : isActive s₂ Tj = true
        · exact hh
        · exfalso
          have hne : statusOf s₂ Tj ≠ .active := fun hst =>
            hh (isActive_iff.mpr hst)
          have hne' := statusOf_ne_active_run ls s₂ s hr hWF₂ hb₂ hne
          exact hne' (isActive_iff.mp hact)
      rcases snapshotOf_step_cases l hnext Tj with hfr
        | ⟨hl, -⟩ | hterm
      · exact (ih s₂ s hr hWF₂ hact₂ hact).trans hfr
      · exfalso
        have hcond : Tj ∉ akeys s₁.status := by
          have h2 : nextState s₁ (.begin Tj) = some s₂ := by
            rw [← hl]; exact hnext
          simp only [nextState] at h2
          by_cases hcond : Tj ≠ 0 ∧ Tj ∉ s₁.burned ∧
              Tj ∉ akeys s₁.status ∧ Tj ∉ akeys s₁.infos ∧
              Tj ∉ s₁.registry ∧ s₁.registry.length < 1000
          · exact hcond.2.2.1
          · rw [if_neg hcond] at h2; cases h2
        have hmem : Tj ∈ akeys s₁.status :=
          mem_akeys_of_statusOf_ne (isActive_iff.mp hact₁) (by simp)
        exact hcond hmem
      · exfalso
        have hne : statusOf s₂ Tj ≠ .active := by
          rcases hterm with ⟨-, hst⟩ | ⟨-, hst⟩ | ⟨-, hst⟩ | ⟨-, hst⟩
          all_goals
            rw [hst]
            intro hh
            cases hh
        have hne' := statusOf_ne_active_run ls s₂ s hr hWF₂ hb₂ hne
        exact hne' (isActive_iff.mp hact)

/-! ### A commit inside a run bounds its csn -/

/-- If a run contains `T`'s commit step and `T` is
committed with csn `csn` at the run's end, then either
`T` was already committed with that csn at the run's
start, or the start's `commitSeq` is below `csn` (the
commit inside the run published a csn above everything
the start state had issued). -/
theorem commit_mem_csn_gt :
    ∀ (ls : List Label) (s₀ s : State) {T : TxId} {csn : Nat},
      runFrom s₀ ls = some s → (.commit T) ∈ ls →
      statusOf s T = .committed csn →
      statusOf s₀ T = .committed csn ∨ s₀.commitSeq < csn := by
  intro ls
  induction ls with
  | nil =>
    intro s₀ s T csn hr hmem h'
    cases hmem
  | cons l ls ih =>
    intro s₀ s T csn hr hmem h'
    cases hnext : nextState s₀ l with
    | none => simp only [runFrom, hnext] at hr; cases hr
    | some s₁ =>
      simp only [runFrom, hnext] at hr
      rcases List.mem_cons.mp hmem with rfl | hmem
      · rcases statusOf_committed_back_run ls s₁ s hr h' with hb | hm
        · rcases statusOf_step_back (.commit T) hnext hb with
            h1 | ⟨-, hcc⟩
          · exact Or.inl h1
          · exact Or.inr (by rw [hcc]; exact Nat.lt_succ_self _)
        · rcases ih s₁ s hr hm h' with h1 | h2
          · rcases statusOf_step_back (.commit T) hnext h1 with
              h0 | ⟨-, hcc⟩
            · exact Or.inl h0
            · exact Or.inr (by rw [hcc]; exact Nat.lt_succ_self _)
          · exact Or.inr
              (Nat.lt_of_le_of_lt (commitSeq_step_mono _ hnext) h2)
      · rcases ih s₁ s hr hmem h' with h1 | h2
        · rcases statusOf_step_back l hnext h1 with
            h0 | ⟨-, hcc⟩
          · exact Or.inl h0
          · exact Or.inr (by rw [hcc]; exact Nat.lt_succ_self _)
        · exact Or.inr
            (Nat.lt_of_le_of_lt (commitSeq_step_mono _ hnext) h2)

/-! ### Publication ordering (plan §6.1.4, item 4) -/

/-- **Joining a run at a step.** A prefix run, a step,
and a suffix run compose into a run of the joined label
list. -/
theorem runFrom_append_step {ls₁ : List Label} :
    ∀ (s₀ : State) (l : Label) (ls₂ : List Label)
      {s_b s₁ s : State},
      runFrom s₀ ls₁ = some s_b → nextState s_b l = some s₁ →
      runFrom s₁ ls₂ = some s →
      runFrom s₀ (ls₁ ++ l :: ls₂) = some s := by
  induction ls₁ with
  | nil =>
    intro s₀ l ls₂ s_b s₁ s hpre hstep hrun
    have hss : s₀ = s_b := Option.some.inj hpre
    subst hss
    show runFrom s₀ (l :: ls₂) = some s
    simp only [runFrom, hstep]
    exact hrun
  | cons l' ls₁ ih =>
    intro s₀ l ls₂ s_b s₁ s hpre hstep hrun
    cases hnext : nextState s₀ l' with
    | none => simp only [runFrom, hnext] at hpre; cases hpre
    | some s₂ =>
      simp only [runFrom, hnext] at hpre
      simp only [List.cons_append, runFrom, hnext]
      exact ih s₂ l ls₂ hpre hstep hrun

/-- **Publication ordering.** Let an execution be split
at the `begin Tj` step, with pre-begin state `s_b`,
post-begin state `s₁`, and final state `s`. If `Ti` is
committed with csn `csn` at `s`, `Tj` is still active at
`s`, and `csn ≤ snapshotOf s Tj`, then `Ti` was already
committed with the same csn at `s_b`: the commit is
already published before `Tj` begins, and `Tj`'s begin
snapshot accounts for it. (The proof: `Tj`'s snapshot
still equals `s_b.commitSeq` at `s`, so `csn ≤
s_b.commitSeq`; but a commit of `Ti` strictly inside the
post-begin run would have published a csn above
`s₁.commitSeq = s_b.commitSeq` — contradiction — so the
backward run lemma places the commit at or before
`s₁`, and one more backward step crosses the `begin`.) -/
theorem publication_ordering {ls₁ ls₂ : List Label}
    {s_b s₁ s : State} {Ti Tj : TxId} {csn : Nat}
    (hpre : runFrom initialState ls₁ = some s_b)
    (hbegin : nextState s_b (.begin Tj) = some s₁)
    (hrun : runFrom s₁ ls₂ = some s)
    (hcommit : statusOf s Ti = .committed csn)
    (hact : isActive s Tj = true)
    (hle : csn ≤ snapshotOf s Tj) :
    statusOf s_b Ti = .committed csn := by
  have hex₁ : Execution (ls₁ ++ [.begin Tj]) s₁ :=
    runFrom_append_step initialState (.begin Tj) [] hpre hbegin rfl
  have hWF₁ : WellFormed s₁ := wf_of_execution hex₁
  obtain ⟨hcs, hact₁st, hsnap₁⟩ := begin_succ_facts hbegin
  have hact₁ : isActive s₁ Tj = true := isActive_iff.mpr hact₁st
  have hsnap : snapshotOf s Tj = s_b.commitSeq :=
    (snapshotOf_frame_run_of_active ls₂ s₁ s hrun hWF₁ hact₁
      hact).trans hsnap₁
  have hcsn : csn ≤ s_b.commitSeq := by
    rw [hsnap] at hle
    exact hle
  rcases statusOf_committed_back_run ls₂ s₁ s hrun hcommit with
    hb | hm
  · rcases statusOf_step_back (.begin Tj) hbegin hb with
      h1 | ⟨hl, -⟩
    · exact h1
    · cases hl
  · rcases commit_mem_csn_gt ls₂ s₁ s hrun hm hcommit with
      h1 | hlt
    · rcases statusOf_step_back (.begin Tj) hbegin h1 with
        h0 | ⟨hl, -⟩
      · exact h0
      · cases hl
    · exfalso
      have hlt' : s_b.commitSeq < csn := by
        rw [← hcs]
        exact hlt
      exact (Nat.not_lt.mpr hcsn) hlt'

/-- **Publication ordering, list form.** In an execution
whose label list is split as `ls₁ ++ .begin Tj :: ls₂`,
if `Ti` is committed with csn `csn` at the final state,
`Tj` is still active there, and `csn ≤ Tj`'s snapshot,
then the `.commit Ti` step lies in `ls₁` — strictly
before `Tj`'s `begin` step. This is the execution-level
form plan §6.1.4 prescribes: the commit step precedes
the begin step. -/
theorem commit_precedes_begin {ls₁ ls₂ : List Label}
    {s : State} {Ti Tj : TxId} {csn : Nat}
    (hex : Execution (ls₁ ++ .begin Tj :: ls₂) s)
    (hcommit : statusOf s Ti = .committed csn)
    (hact : isActive s Tj = true)
    (hle : csn ≤ snapshotOf s Tj) :
    (.commit Ti) ∈ ls₁ := by
  have h : runFrom initialState (ls₁ ++ .begin Tj :: ls₂) =
      some s := hex
  obtain ⟨s_b, s₁, hpre, hbegin, hrun⟩ :=
    runFrom_split_cons initialState (.begin Tj) ls₂ s h
  have hb := publication_ordering hpre hbegin hrun hcommit hact hle
  rcases statusOf_committed_back_run ls₁ initialState s_b hpre hb
    with h0 | hm
  · exfalso
    have hunk : statusOf initialState Ti = .unknown := rfl
    rw [hunk] at h0
    cases h0
  · exact hm

/-! ### The horizon bound -/

/-- A fold of `min` never exceeds its initial value. -/
theorem foldl_min_le_init (l : List TxId) (f : TxId → Nat)
    (acc : Nat) :
    l.foldl (fun acc T => min acc (f T)) acc ≤ acc := by
  induction l generalizing acc with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (ih (min acc (f x))) (Nat.min_le_left _ _)

/-- A fold of `min` over a list is at most each listed
element's value. -/
theorem foldl_min_le (l : List TxId) (f : TxId → Nat)
    (acc : Nat) {A : TxId} (hA : A ∈ l) :
    l.foldl (fun acc T => min acc (f T)) acc ≤ f A := by
  induction l generalizing acc with
  | nil => cases hA
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hA with rfl | hA
    · exact Nat.le_trans (foldl_min_le_init xs f (min acc (f A)))
        (Nat.min_le_right _ _)
    · exact ih _ hA

/-- **The horizon is below every active snapshot.**
`horizon s` — the committed arm's drop bound — is at
most the snapshot of every transaction in the registry,
hence (by `WellFormed.registryActive`) of every active
transaction. -/
theorem horizon_le_snapshotOf {s : State} {A : TxId}
    (hA : A ∈ s.registry) : horizon s ≤ snapshotOf s A :=
  foldl_min_le s.registry (snapshotOf s) s.commitSeq hA

/-! ### The walk under an erased outcome -/

/-- Erasing `T`'s status entry: the lookup at `T` itself
becomes `.unknown`. -/
theorem statusOfL_aremove_self (status : List (TxId × TxStatus))
    (T : TxId) :
    statusOfL (aremove status T) T = .unknown := by
  show (alookup (aremove status T) T).getD .unknown = .unknown
  rw [alookup_aremove_self]
  rfl

/-- Erasing `T`'s status entry does not change the
lookup at any other ID. -/
theorem statusOfL_aremove_of_ne (status : List (TxId × TxStatus))
    {x T : TxId} (hx : x ≠ T) :
    statusOfL (aremove status T) x = statusOfL status x := by
  show (alookup (aremove status T) x).getD .unknown =
    (alookup status x).getD .unknown
  rw [alookup_aremove_of_ne _ hx]

/-- **Creator test under a committed erasure.** If `T`
committed at `csn₀ ≤ snap`, the creator test cannot
tell whether `T`'s outcome is remembered (`.committed
csn₀`, passes since `csn₀ ≤ snap`) or erased
(`.unknown`, passes): both pass, at `T` and everywhere
else. -/
theorem creatorVisible_aremove_committed
    {status : List (TxId × TxStatus)} {T : TxId}
    {csn₀ snap : Nat} (hT : statusOfL status T = .committed csn₀)
    (hle : csn₀ ≤ snap) (self x : TxId) :
    creatorVisible (aremove status T) snap self x =
      creatorVisible status snap self x := by
  unfold creatorVisible
  by_cases hx : x = self
  · rw [if_pos hx, if_pos hx]
  · rw [if_neg hx, if_neg hx]
    by_cases hxT : x = T
    · subst hxT
      rw [statusOfL_aremove_self, hT]
      simp [hle]
    · rw [statusOfL_aremove_of_ne _ hxT]

/-- **Deleter test under a committed erasure.** Same
agreement for the deleter test. -/
theorem deleterApplies_aremove_committed
    {status : List (TxId × TxStatus)} {T : TxId}
    {csn₀ snap : Nat} (hT : statusOfL status T = .committed csn₀)
    (hle : csn₀ ≤ snap) (d : TxId) :
    deleterApplies (aremove status T) snap d =
      deleterApplies status snap d := by
  unfold deleterApplies
  by_cases hdT : d = T
  · subst hdT
    rw [statusOfL_aremove_self, hT]
    simp [hle]
  · rw [statusOfL_aremove_of_ne _ hdT]

/-- **Walk under a committed erasure (committed arm).**
If `T` committed at `csn₀ ≤ snap`, erasing `T`'s
outcome changes no version walk at snapshot `snap`, for
any reader: every creator/deleter test the walk performs
agrees between the two status tables. -/
theorem visibleVersion_aremove_committed
    {status : List (TxId × TxStatus)} {T : TxId}
    {csn₀ snap : Nat} (hT : statusOfL status T = .committed csn₀)
    (hle : csn₀ ≤ snap) (self : TxId) :
    ∀ chain : List Version,
      visibleVersion (aremove status T) snap self chain =
        visibleVersion status snap self chain := by
  intro chain
  induction chain with
  | nil => rfl
  | cons v rest ih =>
    simp only [visibleVersion]
    by_cases hself : (v.deleter ≠ 0 ∧ v.deleter = self)
    · rw [if_pos hself, if_pos hself]
    · rw [if_neg hself, if_neg hself]
      rw [creatorVisible_aremove_committed hT hle self v.creator]
      by_cases hcr : creatorVisible status snap self v.creator
      · rw [if_pos hcr, if_pos hcr]
        by_cases hd0 : v.deleter = 0
        · rw [if_pos hd0, if_pos hd0]
        · rw [if_neg hd0, if_neg hd0]
          rw [deleterApplies_aremove_committed hT hle v.deleter]
      · rw [if_neg hcr, if_neg hcr]
        exact ih

/-- **Walk under an aborted erasure (aborted arm).** If
no version in the chain was created by `T` and no
version's delete mark names `T`, the walk never queries
`T`'s outcome at all, so erasing it changes nothing —
for any snapshot and any reader. (In a well-formed
state with `statusOf s T = .aborted` the chain condition
is exactly S2.1's `creatorNotAborted` /
`deleterNotAborted`: the abort erased `T`'s versions
and marks atomically, so an aborted creator/deleter is
invisible to every reader whether or not its outcome is
remembered.) -/
theorem visibleVersion_aremove_aborted
    {status : List (TxId × TxStatus)} {T : TxId}
    {snap self : TxId} :
    ∀ chain : List Version,
      (∀ v ∈ chain, v.creator ≠ T ∧
        (v.deleter ≠ 0 → v.deleter ≠ T)) →
      visibleVersion (aremove status T) snap self chain =
        visibleVersion status snap self chain := by
  intro chain
  induction chain with
  | nil => intro _; rfl
  | cons v rest ih =>
    intro hchain
    have hv := hchain v List.mem_cons_self
    have hrest : ∀ u ∈ rest, u.creator ≠ T ∧
        (u.deleter ≠ 0 → u.deleter ≠ T) :=
      fun u hu => hchain u (List.mem_cons_of_mem _ hu)
    simp only [visibleVersion]
    by_cases hself : (v.deleter ≠ 0 ∧ v.deleter = self)
    · rw [if_pos hself, if_pos hself]
    · rw [if_neg hself, if_neg hself]
      have hcr : creatorVisible (aremove status T) snap self
          v.creator =
          creatorVisible status snap self v.creator := by
        unfold creatorVisible
        by_cases hx : v.creator = self
        · rw [if_pos hx, if_pos hx]
        · rw [if_neg hx, if_neg hx]
          rw [statusOfL_aremove_of_ne _ hv.1]
      rw [hcr]
      by_cases hcr2 : creatorVisible status snap self v.creator
      · rw [if_pos hcr2, if_pos hcr2]
        by_cases hd0 : v.deleter = 0
        · rw [if_pos hd0, if_pos hd0]
        · rw [if_neg hd0, if_neg hd0]
          have hda : deleterApplies (aremove status T) snap
              v.deleter =
              deleterApplies status snap v.deleter := by
            unfold deleterApplies
            rw [statusOfL_aremove_of_ne _ (hv.2 hd0)]
          rw [hda]
      · rw [if_neg hcr2, if_neg hcr2]
        exact ih hrest

/-- In a well-formed state where `T` is aborted, every
version of `k`'s chain satisfies the aborted arm's
chain condition. -/
theorem chain_aborted_conditions {s : State}
    (hWF : WellFormed s) {T : TxId}
    (hT : statusOf s T = .aborted) (k : Key) :
    ∀ v ∈ chainOf s k, v.creator ≠ T ∧
      (v.deleter ≠ 0 → v.deleter ≠ T) := by
  cases hlk : alookup s.content k with
  | none =>
    intro v hv
    have hch : chainOf s k = [] := by
      show (alookup s.content k).getD [] = []
      rw [hlk]
      rfl
    rw [hch] at hv
    cases hv
  | some ch =>
    have hentry : (k, ch) ∈ s.content := mem_of_alookup hlk
    have hch : chainOf s k = ch := by
      show (alookup s.content k).getD [] = ch
      rw [hlk]
      rfl
    rw [hch]
    intro v hv
    refine ⟨?_, ?_⟩
    · intro hvc
      have hna := hWF.creatorNotAborted (k, ch) hentry v hv
      rw [hvc] at hna
      exact hna hT
    · intro hd0 hvd
      rcases hWF.deleterNotAborted (k, ch) hentry v hv with
        h0 | hna
      · exact hd0 h0
      · rw [hvd] at hna
        exact hna hT

/-! ### The horizon lemma: `dropOutcome` preserves answers -/

/-- **Horizon lemma, committed arm (`readKey`).**
Erasing the committed outcome of `T` (whose csn is at
or below the horizon) changes no active transaction's
read: the reader's snapshot is at or above the horizon,
hence at or above the erased csn, so every walk test
agrees. -/
theorem readKey_clearStatus_committed {s : State}
    (hWF : WellFormed s) {T : TxId} {csn : Nat}
    (hT : statusOf s T = .committed csn)
    (hcsn : csn ≤ horizon s) {A : TxId}
    (hA : isActive s A = true) (k : Key) :
    readKey (clearStatus s T) A k = readKey s A k := by
  have hle : csn ≤ snapshotOf s A :=
    Nat.le_trans hcsn
      (horizon_le_snapshotOf ((hWF.registryActive A).mpr hA))
  unfold readKey
  rw [infoOf_clearStatus]
  cases hst : alookup (infoOf s A).staged k with
  | some ov => rfl
  | none =>
    show visibleVersion (aremove s.status T) (snapshotOf s A) A
        (chainOf s k) =
      visibleVersion s.status (snapshotOf s A) A (chainOf s k)
    exact visibleVersion_aremove_committed hT hle A (chainOf s k)

/-- **Horizon lemma, aborted arm (`readKey`).** Erasing
the aborted outcome of `T` changes no transaction's
read at all: `T`'s versions and delete marks were
erased by the abort itself, so no walk ever queries
`T`'s outcome. -/
theorem readKey_clearStatus_aborted {s : State}
    (hWF : WellFormed s) {T : TxId}
    (hT : statusOf s T = .aborted) (A : TxId) (k : Key) :
    readKey (clearStatus s T) A k = readKey s A k := by
  unfold readKey
  rw [infoOf_clearStatus]
  cases hst : alookup (infoOf s A).staged k with
  | some ov => rfl
  | none =>
    show visibleVersion (aremove s.status T) (snapshotOf s A) A
        (chainOf s k) =
      visibleVersion s.status (snapshotOf s A) A (chainOf s k)
    exact visibleVersion_aremove_aborted (chainOf s k)
      (chain_aborted_conditions hWF hT k)

/-- **Horizon lemma, committed arm (`scanResult`).** -/
theorem scanResult_clearStatus_committed {s : State}
    (hWF : WellFormed s) {T : TxId} {csn : Nat}
    (hT : statusOf s T = .committed csn)
    (hcsn : csn ≤ horizon s) {A : TxId}
    (hA : isActive s A = true) (lo hi : Key) :
    scanResult (clearStatus s T) A lo hi =
      scanResult s A lo hi := by
  show (sortKeys (((akeys s.content ++
      akeys (infoOf s A).staged).eraseDups).filter
      (fun k => decide (lo ≤ k ∧ k < hi)))).filterMap
      (fun k => (readKey (clearStatus s T) A k).map
        (fun v => (k, v))) =
    (sortKeys (((akeys s.content ++
      akeys (infoOf s A).staged).eraseDups).filter
      (fun k => decide (lo ≤ k ∧ k < hi)))).filterMap
      (fun k => (readKey s A k).map (fun v => (k, v)))
  have hfun : (fun k => (readKey (clearStatus s T) A k).map
        (fun v => (k, v))) =
      (fun k => (readKey s A k).map (fun v => (k, v))) := by
    funext k
    rw [readKey_clearStatus_committed hWF hT hcsn hA k]
  rw [hfun]

/-- **Horizon lemma, aborted arm (`scanResult`).** -/
theorem scanResult_clearStatus_aborted {s : State}
    (hWF : WellFormed s) {T : TxId}
    (hT : statusOf s T = .aborted) (A : TxId) (lo hi : Key) :
    scanResult (clearStatus s T) A lo hi =
      scanResult s A lo hi := by
  show (sortKeys (((akeys s.content ++
      akeys (infoOf s A).staged).eraseDups).filter
      (fun k => decide (lo ≤ k ∧ k < hi)))).filterMap
      (fun k => (readKey (clearStatus s T) A k).map
        (fun v => (k, v))) =
    (sortKeys (((akeys s.content ++
      akeys (infoOf s A).staged).eraseDups).filter
      (fun k => decide (lo ≤ k ∧ k < hi)))).filterMap
      (fun k => (readKey s A k).map (fun v => (k, v)))
  have hfun : (fun k => (readKey (clearStatus s T) A k).map
        (fun v => (k, v))) =
      (fun k => (readKey s A k).map (fun v => (k, v))) := by
    funext k
    rw [readKey_clearStatus_aborted hWF hT A k]
  rw [hfun]

/-- **Horizon lemma, committed arm (bystander
content).** The `stateAtKey`/`stateAt` content at any
bound at or above the erased csn is likewise preserved
— the form the S2.3 characterisations consume. -/
theorem stateAtKey_clearStatus_committed {s : State}
    {T : TxId} {csn : Nat}
    (hT : statusOf s T = .committed csn) {snap : Nat}
    (hle : csn ≤ snap) (k : Key) :
    stateAtKey (clearStatus s T) snap k =
      stateAtKey s snap k :=
  visibleVersion_aremove_committed hT hle 0 (chainOf s k)

/-- **Horizon lemma, aborted arm (bystander content).** -/
theorem stateAtKey_clearStatus_aborted {s : State}
    (hWF : WellFormed s) {T : TxId}
    (hT : statusOf s T = .aborted) (snap : Nat) (k : Key) :
    stateAtKey (clearStatus s T) snap k =
      stateAtKey s snap k := by
  show visibleVersion (aremove s.status T) snap 0 (chainOf s k) =
    visibleVersion s.status snap 0 (chainOf s k)
  exact visibleVersion_aremove_aborted (chainOf s k)
    (chain_aborted_conditions hWF hT k)

/-- **Horizon lemma, committed arm (`stateAt`).** -/
theorem stateAt_clearStatus_committed {s : State}
    {T : TxId} {csn : Nat}
    (hT : statusOf s T = .committed csn) {snap : Nat}
    (hle : csn ≤ snap) :
    stateAt (clearStatus s T) snap = stateAt s snap := by
  show (sortKeys (akeys s.content)).filterMap
      (fun k => (stateAtKey (clearStatus s T) snap k).map
        (fun v => (k, v))) =
    (sortKeys (akeys s.content)).filterMap
      (fun k => (stateAtKey s snap k).map (fun v => (k, v)))
  have hfun : (fun k => (stateAtKey (clearStatus s T) snap k).map
        (fun v => (k, v))) =
      (fun k => (stateAtKey s snap k).map (fun v => (k, v))) := by
    funext k
    rw [stateAtKey_clearStatus_committed hT hle k]
  rw [hfun]

/-- **Horizon lemma, aborted arm (`stateAt`).** -/
theorem stateAt_clearStatus_aborted {s : State}
    (hWF : WellFormed s) {T : TxId}
    (hT : statusOf s T = .aborted) (snap : Nat) :
    stateAt (clearStatus s T) snap = stateAt s snap := by
  show (sortKeys (akeys s.content)).filterMap
      (fun k => (stateAtKey (clearStatus s T) snap k).map
        (fun v => (k, v))) =
    (sortKeys (akeys s.content)).filterMap
      (fun k => (stateAtKey s snap k).map (fun v => (k, v)))
  have hfun : (fun k => (stateAtKey (clearStatus s T) snap k).map
        (fun v => (k, v))) =
      (fun k => (stateAtKey s snap k).map (fun v => (k, v))) := by
    funext k
    rw [stateAtKey_clearStatus_aborted hWF hT snap k]
  rw [hfun]

/-! ### The `dropOutcome` step, decomposed -/

/-- A `dropOutcome T` step fires in exactly one of its
two arms, and its successor is `clearStatus s T` in
both. The aborted arm's three side conditions — the
round membership, the completed pass, the drained
deferrals — are the step's own preconditions, recorded
here as the plan prescribes. -/
theorem dropOutcome_succ {s s' : State} {T : TxId}
    (h : Step s (.dropOutcome T) s') :
    (∃ csn, statusOf s T = .committed csn ∧ csn ≤ horizon s ∧
      s' = clearStatus s T) ∨
    (statusOf s T = .aborted ∧ T ∈ s.roundAborted ∧
      s.passComplete = true ∧ deferralsDrained s T = true ∧
      s' = clearStatus s T) := by
  have h2 : nextState s (.dropOutcome T) = some s' := h
  simp only [nextState] at h2
  cases hst : statusOf s T with
  | committed csn =>
    simp only [hst] at h2
    by_cases hcond : csn ≤ horizon s
    · rw [if_pos hcond] at h2
      exact Or.inl ⟨csn, rfl, hcond, (Option.some.inj h2).symm⟩
    · rw [if_neg hcond] at h2; cases h2
  | aborted =>
    simp only [hst] at h2
    by_cases hcond : (decide (T ∈ s.roundAborted) &&
        s.passComplete && deferralsDrained s T) = true
    · rw [if_pos hcond] at h2
      have hcomp := hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomp
      exact Or.inr ⟨rfl, hcomp.1.1, hcomp.1.2, hcomp.2,
        (Option.some.inj h2).symm⟩
    · rw [if_neg hcond] at h2; cases h2
  | active => simp only [hst] at h2; cases h2
  | unknown => simp only [hst] at h2; cases h2

/-- **Horizon lemma at the step, committed arm.**
After a `dropOutcome` step that dropped a committed
outcome, every active transaction's `readKey` and
`scanResult` answers are exactly what they were before
the step. -/
theorem answers_dropOutcome_committed {s s' : State}
    (hWF : WellFormed s) {T : TxId}
    (h : Step s (.dropOutcome T) s') {csn : Nat}
    (hT : statusOf s T = .committed csn) {A : TxId}
    (hA : isActive s A = true) :
    (∀ k, readKey s' A k = readKey s A k) ∧
    (∀ lo hi, scanResult s' A lo hi = scanResult s A lo hi) := by
  rcases dropOutcome_succ h with
    ⟨csn', hT', hcsn, hs'⟩ | ⟨hT', -⟩
  · have hcc : csn' = csn := TxStatus.committed.inj (hT'.symm.trans hT)
    subst hs'
    subst hcc
    exact ⟨fun k => readKey_clearStatus_committed hWF hT hcsn hA k,
      fun lo hi => scanResult_clearStatus_committed hWF hT hcsn hA
        lo hi⟩
  · rw [hT] at hT'
    cases hT'

/-- **Horizon lemma at the step, aborted arm.** After a
`dropOutcome` step that dropped an aborted outcome
(with the round side conditions in force, per
`dropOutcome_succ`), every transaction's `readKey` and
`scanResult` answers are exactly what they were before
the step. -/
theorem answers_dropOutcome_aborted {s s' : State}
    (hWF : WellFormed s) {T : TxId}
    (h : Step s (.dropOutcome T) s')
    (hT : statusOf s T = .aborted) (A : TxId) :
    (∀ k, readKey s' A k = readKey s A k) ∧
    (∀ lo hi, scanResult s' A lo hi = scanResult s A lo hi) := by
  rcases dropOutcome_succ h with
    ⟨csn, hT', -⟩ | ⟨hT', -, -, -, hs'⟩
  · rw [hT] at hT'
    cases hT'
  · subst hs'
    exact ⟨fun k => readKey_clearStatus_aborted hWF hT A k,
      fun lo hi => scanResult_clearStatus_aborted hWF hT A lo hi⟩

/-! ### The genesis creator at reachable states -/

/-- The sentinel `0` has no status entry in any
reachable state: an entry would put `0` in the burned
set (burned coherence), but `0` is never burned
(`zero_not_burned_of_execution`). -/
theorem statusOf_zero_of_reachable {ls : List Label}
    {s : State} (h : Execution ls s) :
    statusOf s 0 = .unknown := by
  have hWF : WellFormed s := wf_of_execution h
  have h0 : 0 ∉ s.burned := zero_not_burned_of_execution h
  by_cases hunk : statusOf s 0 = .unknown
  · exact hunk
  · exfalso
    have hmem : 0 ∈ akeys s.status :=
      mem_akeys_of_statusOf_ne (s := s) (T := 0)
        (st := statusOf s 0) rfl hunk
    obtain ⟨st, hentry⟩ := exists_of_mem_akeys hmem
    exact h0 (hWF.burnedCoherence.status _ hentry)

/-- **The S2.3 side hypothesis, discharged.** The
genesis creator `0` passes the bystander creator test
at every snapshot in every reachable state — it has no
status entry, so it counts as committed at 0. -/
theorem creatorCommittedLE_zero_of_reachable
    {ls : List Label} {s : State} (h : Execution ls s)
    (snap : Nat) :
    creatorCommittedLE s.status snap 0 = true :=
  creatorCommittedLE_of_statusOfL s.status snap
    (statusOf_zero_of_reachable h)

/-- **The visibility decomposition, unconditional at
reachable states.** S2.3's `readKey_decomp` with its
genesis side hypothesis discharged by reachability:
in any state of an execution, what `T` reads at `k` is
its staged entry if it has one, else the bystander
content at `S(T)` — except when the walk reaches `T`'s
first own version past an invisible prefix, which then
decides alone. -/
theorem readKey_decomp_of_reachable {ls : List Label}
    {s : State} (h : Execution ls s) (T : TxId) (hT : T ≠ 0)
    (k : Key) :
    readKey s T k =
      match alookup (infoOf s T).staged k with
      | some ov => ov
      | none =>
        match splitOwn T (chainOf s k) with
        | (_, none) => stateAtKey s (snapshotOf s T) k
        | (pre, some v) =>
          if pre.all
              (fun u => !creatorVisible s.status (snapshotOf s T)
                T u.creator)
          then visibleVersion s.status (snapshotOf s T) T [v]
          else stateAtKey s (snapshotOf s T) k :=
  readKey_decomp s T k hT
    (creatorCommittedLE_zero_of_reachable h _)

/-- **The untouched-key reading, unconditional at
reachable states.** On a key `T` has neither staged nor
touched, its read is exactly the bystander content at
its snapshot — no side hypothesis. -/
theorem readKey_eq_stateAtKey_of_reachable
    {ls : List Label} {s : State} (h : Execution ls s)
    (T : TxId) (hT : T ≠ 0) (k : Key)
    (hstaged : alookup (infoOf s T).staged k = none)
    (hown : ∀ v ∈ chainOf s k, v.creator ≠ T ∧ v.deleter ≠ T) :
    readKey s T k = stateAtKey s (snapshotOf s T) k :=
  readKey_eq_stateAtKey s T k hT
    (creatorCommittedLE_zero_of_reachable h _) hstaged hown

end Model
