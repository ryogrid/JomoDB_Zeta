/-
  RecoveryEq — S4.6a, the composition, in the corrected
  form of OD-P8/R2: recovery = prefix-time committed
  content (`P2.P2DetStatement'`, stated in
  `Proofs/P2Corrected.lean`).

  ## The composition

  The headline's two sides are both computed from the
  prefix steps `prefixSteps ls R` (the steps of `ls`
  producing the durable prefix `R`'s runtime records):

  - LHS (`recoveredContent`): replay the prefix steps to
    the **prefix state** `sR`, then erase each prefix
    loser by the model's undo (`abortEffect`), and read
    at the post-recovery `commitSeq`.
  - RHS (`committedContentOfPrefix'`): read `sR` itself
    through the §3.2 visibility function at the prefix
    cut `commitCut R`.

  The proof is the fold at the heart of this module:
  erasing a loser does not change the bystander reading
  of any key, at any snapshot. For an **active** loser
  this is the content-level undo clause deferred by
  S4.5, at the model's semantic level (the model
  collapses ARIES undo to `abortEffect`, plan §3.1): the
  loser's versions fail the creator test and its delete
  marks fail the deleter test in the prefix state
  already, so physically removing the versions and
  clearing the marks — the CLR-compensated replay's net
  effect — leaves every walk's answer unchanged
  (`visibleVersion_abortEffect_active`). For a loser
  whose outcome is already **aborted** in the prefix
  state, well-formedness says no chain mentions it at
  all (its abort erased it atomically), and for one
  whose outcome was **dropped** inside the prefix, the
  drop was necessarily the aborted arm — a committed-arm
  drop would put a Commit record in the prefix and the
  transaction would not be a loser — so again no chain
  mentions it (`unknown_mention_commit`); erasure is then
  a walk congruence
  (`visibleVersion_abortEffect_unmentioned`). The
  byte-level passes of S4.3–S4.5 (analysis over the
  implementation's decoded records, the pageLSN-gated
  redo fold, the prev-LSN/CLR walk) are the refinement
  of this same route over real segments and pages — the
  statement they refine is the one proved here, per
  `Proofs/P2Statement.lean`'s own framing ("Stage 4's
  refinement of this route, not a different statement");
  their composition into the byte-level `recover` is the
  correspondence inventory's business (S5.2), not this
  headline's.

  Supporting facts: the prefix steps are an initial
  segment of the execution and produce exactly the
  prefix's records (`takeStepsFor_spec`), so the prefix
  state exists and its `commitSeq` is the prefix cut
  (`prefixState_commitSeq`); the fold preserves
  `commitSeq`, so both sides are read at the same
  snapshot; and the content listings agree because their
  per-key readings agree (`contentAt_congr_of_walks`).

  ## Witnesses re-run

  The falsification witnesses of `Proofs/Recovery.lean`
  are re-run against the corrected RHS at the end of
  this module: creator arm, deleter arm, and the
  no-drop control all agree — the phantom is excluded
  exactly where the repair said it would be.
-/

import Proofs.P2Corrected
import Proofs.Publication
import Proofs.Recovery

namespace RecoveryEq

open Model Durable P2

/-! ### The prefix steps: initial segment, exact records -/

/-- Each label produces at most one durable record. -/
theorem recsOfLabel_length_le (l : Label) :
    (recsOfLabel l).length ≤ 1 := by
  cases l <;> simp [recsOfLabel]

/-- The two facts about `takeStepsFor` everything below
uses: it returns an initial segment of the label list,
and the records of that segment are exactly the first
`n` records of the whole list's log. -/
theorem takeStepsFor_spec :
    ∀ (ls : List Label) (n : Nat),
      (∃ rest, ls = takeStepsFor ls n ++ rest) ∧
      logOf (takeStepsFor ls n) = (logOf ls).take n := by
  intro ls
  induction ls with
  | nil =>
    intro n
    cases n with
    | zero =>
      exact ⟨⟨[], by simp [takeStepsFor, takeStepsFor.go]⟩,
        by simp [takeStepsFor, takeStepsFor.go, logOf]⟩
    | succ m =>
      exact ⟨⟨[], by simp [takeStepsFor, takeStepsFor.go]⟩,
        by simp [takeStepsFor, takeStepsFor.go, logOf]⟩
  | cons l ls ih =>
    intro n
    cases n with
    | zero =>
      exact ⟨⟨l :: ls, by simp [takeStepsFor, takeStepsFor.go]⟩,
        by simp [takeStepsFor, takeStepsFor.go, logOf]⟩
    | succ m =>
      have hstep : takeStepsFor (l :: ls) (m + 1)
          = l :: takeStepsFor ls (m + 1 - (recsOfLabel l).length) := by
        simp only [takeStepsFor, takeStepsFor.go]
      obtain ⟨rest, hpre⟩ := (ih (m + 1 - (recsOfLabel l).length)).1
      obtain hlog := (ih (m + 1 - (recsOfLabel l).length)).2
      refine ⟨⟨rest, ?_⟩, ?_⟩
      · rw [hstep, List.cons_append, ← hpre]
      · rw [hstep,
          show logOf (l :: takeStepsFor ls
                (m + 1 - (recsOfLabel l).length))
              = recsOfLabel l
                ++ logOf (takeStepsFor ls
                    (m + 1 - (recsOfLabel l).length))
            from rfl,
          hlog,
          show logOf (l :: ls) = recsOfLabel l ++ logOf ls from rfl]
        cases hrec : recsOfLabel l with
        | nil =>
          simp
        | cons r rs =>
          have hlen := recsOfLabel_length_le l
          rw [hrec] at hlen
          simp only [List.length_cons] at hlen
          have hrs : rs = [] := by
            cases rs with
            | nil => rfl
            | cons r' rs' => simp at hlen
          subst hrs
          simp [List.take_succ_cons]

/-- The prefix steps are an initial segment of `ls`. -/
theorem prefixSteps_prefix (ls : List Label) (R : List LogRec) :
    ∃ rest, ls = prefixSteps ls R ++ rest :=
  (takeStepsFor_spec ls (runtimeRecs R).length).1

/-- The prefix steps produce exactly the prefix's
runtime records, when the durable log is linked. -/
theorem logOf_prefixSteps {ls : List Label} {d : DurableState}
    (hlink : Linked ls d) :
    logOf (prefixSteps ls (validPrefix d))
      = runtimeRecs (validPrefix d) := by
  obtain ⟨rest, hrest⟩ := hlink
  have h := (takeStepsFor_spec ls
    (runtimeRecs (validPrefix d)).length).2
  rw [hrest] at h
  show logOf (takeStepsFor ls (runtimeRecs (validPrefix d)).length)
    = runtimeRecs (validPrefix d)
  rw [h]
  exact List.take_left

/-- A run over a list runs over any initial segment:
the intermediate state exists. -/
theorem runFrom_of_prefix :
    ∀ (ls₁ : List Label) (s₀ : State) (ls₂ : List Label)
      (s : State),
      runFrom s₀ (ls₁ ++ ls₂) = some s →
      ∃ s₁, runFrom s₀ ls₁ = some s₁ := by
  intro ls₁
  induction ls₁ with
  | nil => intro s₀ ls₂ s h; exact ⟨s₀, rfl⟩
  | cons l ls₁ ih =>
    intro s₀ ls₂ s h
    cases hnext : nextState s₀ l with
    | none =>
      simp only [List.cons_append, runFrom, hnext] at h
      cases h
    | some s₁ =>
      simp only [List.cons_append, runFrom, hnext] at h
      obtain ⟨s₂, hs₂⟩ := ih s₁ ls₂ s h
      exact ⟨s₂, by simp only [runFrom, hnext]; exact hs₂⟩

/-- The prefix state exists for a linked execution, and
the prefix steps are an execution to it. -/
theorem prefixState_of_execution {ls : List Label}
    {s : State} {d : DurableState} (hex : Execution ls s)
    (hlink : Linked ls d) :
    ∃ sR, prefixState ls (validPrefix d) = some sR
      ∧ Execution (prefixSteps ls (validPrefix d)) sR := by
  obtain ⟨rest, hrest⟩ := prefixSteps_prefix ls (validPrefix d)
  have hrun : runFrom initialState
      (prefixSteps ls (validPrefix d) ++ rest) = some s := by
    rw [← hrest]; exact hex
  obtain ⟨sR, hsR⟩ := runFrom_of_prefix _ _ _ _ hrun
  exact ⟨sR, hsR, hsR⟩

/-! ### Counting commits: the prefix state's `commitSeq`
is the prefix cut -/

/-- The `commitSeq` increment of a label: 1 for a commit
step, 0 otherwise. -/
def commitInc : Label → Nat
  | .commit _ => 1
  | _ => 0

/-- A step increments `commitSeq` by exactly
`commitInc`. (Per-label, following `nextState`'s branch
structure, as in `statusOf_step_spec`.) -/
theorem commitSeq_step {s s' : State} {l : Label}
    (h : nextState s l = some s') :
    s'.commitSeq = s.commitSeq + commitInc l := by
  have h2 : nextState s l = some s' := h
  cases l with
  | begin U =>
    simp only [nextState] at h2
    by_cases hcond : U ≠ 0 ∧ U ∉ s.burned ∧ U ∉ akeys s.status
        ∧ U ∉ akeys s.infos
        ∧ U ∉ s.registry ∧ s.registry.length < 1000
    · rw [if_pos hcond] at h2
      have hs' : s' = setInfo
          (setStatus { { s with registry := U :: s.registry } with
            burned := U :: s.burned } U .active)
          U ⟨s.commitSeq, [], 0, 0, 0⟩ := (Option.some.inj h2).symm
      subst hs'
      rfl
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
      rfl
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
      rfl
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
      rfl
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
      rfl
    · rw [if_neg hcond] at h2; cases h2
  | acquire U k =>
    simp only [nextState] at h2
    repeat' split at h2
    all_goals
      first
      | rfl
      | (cases h2 <;> rfl)
      | (have hs' := (Option.some.inj h2).symm; subst hs'; rfl)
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
          rfl
      | none =>
        dsimp only at h2
        cases hch : chainOf s k with
        | nil =>
          simp only [hch] at h2
          have hs' : s' = consumeStaged s U k :=
            (Option.some.inj h2).symm
          subst hs'
          rfl
        | cons v rest =>
          simp only [hch] at h2
          by_cases hcond4 : v.deleter ≠ 0 ∧ v.deleter ≠ U
          · rw [if_pos hcond4] at h2; cases h2
          · rw [if_neg hcond4] at h2
            have hs' : s' = consumeStaged
                (setChain s k ({ v with deleter := U } :: rest)) U k :=
              (Option.some.inj h2).symm
            subst hs'
            rfl
  | commit U =>
    simp only [nextState] at h2
    by_cases hcond : (!isActive s U || isWaiting s U) = true
    · rw [if_pos hcond] at h2; cases h2
    · rw [if_neg hcond] at h2
      by_cases hcond2 : (!(infoOf s U).staged.isEmpty) = true
      · rw [if_pos hcond2] at h2; cases h2
      · rw [if_neg hcond2] at h2
        have hs' : s' = terminate
            { s with commitSeq := s.commitSeq + 1 } U
            (.committed (s.commitSeq + 1)) :=
          (Option.some.inj h2).symm
        subst hs'
        rfl
  | abort U =>
    simp only [nextState] at h2
    by_cases hcond : (!isActive s U) = true
    · rw [if_pos hcond] at h2; cases h2
    · rw [if_neg hcond] at h2
      have hs' : s' = abortEffect s U := (Option.some.inj h2).symm
      subst hs'
      rfl
  | timeoutAbort U =>
    simp only [nextState] at h2
    by_cases hcond : (!isActive s U || !isWaiting s U) = true
    · rw [if_pos hcond] at h2; cases h2
    · rw [if_neg hcond] at h2
      have hs' : s' = abortEffect s U := (Option.some.inj h2).symm
      subst hs'
      rfl
  | deadlockAbort U =>
    simp only [nextState] at h2
    by_cases hcond : (!isActive s U || !victimOk s U) = true
    · rw [if_pos hcond] at h2; cases h2
    · rw [if_neg hcond] at h2
      have hs' : s' = abortEffect s U := (Option.some.inj h2).symm
      subst hs'
      rfl
  | dropOutcome U =>
    simp only [nextState] at h2
    cases hst : statusOf s U with
    | committed csn =>
      simp only [hst] at h2
      by_cases hcond : csn ≤ horizon s
      · rw [if_pos hcond] at h2
        have hs' : s' = clearStatus s U := (Option.some.inj h2).symm
        subst hs'
        rfl
      · rw [if_neg hcond] at h2; cases h2
    | aborted =>
      simp only [hst] at h2
      by_cases hcond : (decide (U ∈ s.roundAborted) && s.passComplete
          && deferralsDrained s U) = true
      · rw [if_pos hcond] at h2
        have hs' : s' = clearStatus s U := (Option.some.inj h2).symm
        subst hs'
        rfl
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
    rfl
  | completeCollectionPass =>
    simp only [nextState] at h2
    have hs' : s' = { s with passComplete := true } :=
      (Option.some.inj h2).symm
    subst hs'
    rfl
  | recordDeferral U n =>
    simp only [nextState] at h2
    by_cases hcond : (decide (U ∈ s.roundAborted) &&
        decide (n ∈ s.tickets)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = { s with deferrals := s.deferrals ++ [(U, n)] } :=
        (Option.some.inj h2).symm
      subst hs'
      rfl
    · rw [if_neg hcond] at h2; cases h2
  | issueTicket n =>
    simp only [nextState] at h2
    by_cases hcond : (decide (n ∉ s.tickets)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = { s with tickets := n :: s.tickets } :=
        (Option.some.inj h2).symm
      subst hs'
      rfl
    · rw [if_neg hcond] at h2; cases h2
  | retireTicket n =>
    simp only [nextState] at h2
    by_cases hcond : (decide (n ∈ s.tickets)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = { s with
          tickets := s.tickets.filter (fun m => m != n) } :=
        (Option.some.inj h2).symm
      subst hs'
      rfl
    · rw [if_neg hcond] at h2; cases h2

/-- A step that is neither a write nor an abort leaves
the content — hence every chain — untouched. (The
branch analysis follows `nextState`, as in
`commitSeq_step`; every successor form here preserves
the `content` field definitionally.) -/
theorem content_step_of_not_write {s s' : State} {l : Label}
    (h : nextState s l = some s')
    (hAW : ∀ U k, l ≠ .applyWrite U k)
    (hAB : ∀ U, l ≠ .abort U)
    (hTO : ∀ U, l ≠ .timeoutAbort U)
    (hDA : ∀ U, l ≠ .deadlockAbort U) :
    s'.content = s.content := by
  have h2 : nextState s l = some s' := h
  cases l with
  | begin U =>
    simp only [nextState] at h2
    by_cases hcond : U ≠ 0 ∧ U ∉ s.burned ∧ U ∉ akeys s.status
        ∧ U ∉ akeys s.infos
        ∧ U ∉ s.registry ∧ s.registry.length < 1000
    · rw [if_pos hcond] at h2
      have hs' : s' = setInfo
          (setStatus { { s with registry := U :: s.registry } with
            burned := U :: s.burned } U .active)
          U ⟨s.commitSeq, [], 0, 0, 0⟩ := (Option.some.inj h2).symm
      subst hs'
      rfl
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
      rfl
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
      rfl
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
      rfl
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
      rfl
    · rw [if_neg hcond] at h2; cases h2
  | acquire U k =>
    simp only [nextState] at h2
    repeat' split at h2
    all_goals
      first
      | rfl
      | (cases h2 <;> rfl)
      | (have hs' := (Option.some.inj h2).symm; subst hs'; rfl)
  | applyWrite U k =>
    exact absurd rfl (hAW U k)
  | commit U =>
    simp only [nextState] at h2
    by_cases hcond : (!isActive s U || isWaiting s U) = true
    · rw [if_pos hcond] at h2; cases h2
    · rw [if_neg hcond] at h2
      by_cases hcond2 : (!(infoOf s U).staged.isEmpty) = true
      · rw [if_pos hcond2] at h2; cases h2
      · rw [if_neg hcond2] at h2
        have hs' : s' = terminate
            { s with commitSeq := s.commitSeq + 1 } U
            (.committed (s.commitSeq + 1)) :=
          (Option.some.inj h2).symm
        subst hs'
        rfl
  | abort U =>
    exact absurd rfl (hAB U)
  | timeoutAbort U =>
    exact absurd rfl (hTO U)
  | deadlockAbort U =>
    exact absurd rfl (hDA U)
  | dropOutcome U =>
    simp only [nextState] at h2
    cases hst : statusOf s U with
    | committed csn =>
      simp only [hst] at h2
      by_cases hcond : csn ≤ horizon s
      · rw [if_pos hcond] at h2
        have hs' : s' = clearStatus s U := (Option.some.inj h2).symm
        subst hs'
        rfl
      · rw [if_neg hcond] at h2; cases h2
    | aborted =>
      simp only [hst] at h2
      by_cases hcond : (decide (U ∈ s.roundAborted) && s.passComplete
          && deferralsDrained s U) = true
      · rw [if_pos hcond] at h2
        have hs' : s' = clearStatus s U := (Option.some.inj h2).symm
        subst hs'
        rfl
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
    rfl
  | completeCollectionPass =>
    simp only [nextState] at h2
    have hs' : s' = { s with passComplete := true } :=
      (Option.some.inj h2).symm
    subst hs'
    rfl
  | recordDeferral U n =>
    simp only [nextState] at h2
    by_cases hcond : (decide (U ∈ s.roundAborted) &&
        decide (n ∈ s.tickets)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = { s with deferrals := s.deferrals ++ [(U, n)] } :=
        (Option.some.inj h2).symm
      subst hs'
      rfl
    · rw [if_neg hcond] at h2; cases h2
  | issueTicket n =>
    simp only [nextState] at h2
    by_cases hcond : (decide (n ∉ s.tickets)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = { s with tickets := n :: s.tickets } :=
        (Option.some.inj h2).symm
      subst hs'
      rfl
    · rw [if_neg hcond] at h2; cases h2
  | retireTicket n =>
    simp only [nextState] at h2
    by_cases hcond : (decide (n ∈ s.tickets)) = true
    · rw [if_pos hcond] at h2
      have hs' : s' = { s with
          tickets := s.tickets.filter (fun m => m != n) } :=
        (Option.some.inj h2).symm
      subst hs'
      rfl
    · rw [if_neg hcond] at h2; cases h2


/-- A run's final `commitSeq` is the initial one plus
the run's commit-step count. -/
theorem commitSeq_run :
    ∀ (ls : List Label) (s₀ s : State),
      runFrom s₀ ls = some s →
      s.commitSeq = s₀.commitSeq + (ls.map commitInc).sum := by
  intro ls
  induction ls with
  | nil =>
    intro s₀ s h
    have hss : s₀ = s := Option.some.inj h
    subst hss
    simp
  | cons l ls ih =>
    intro s₀ s h
    cases hnext : nextState s₀ l with
    | none => simp only [runFrom, hnext] at h; cases h
    | some s₁ =>
      simp only [runFrom, hnext] at h
      have h1 := commitSeq_step hnext
      have h2 := ih s₁ s h
      simp only [List.map_cons, List.sum_cons]
      omega

/-- The commit-record count of a log is its commit-step
count. -/
theorem commitCount_logOf :
    ∀ (ls : List Label),
      commitCount (logOf ls) = (ls.map commitInc).sum := by
  intro ls
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have hcc : ∀ (a b : List LogRec),
        commitCount (a ++ b) = commitCount a + commitCount b := by
      intro a b
      simp [commitCount, List.filter_append]
    rw [show logOf (l :: ls) = recsOfLabel l ++ logOf ls from rfl,
      hcc, ih]
    simp only [List.map_cons, List.sum_cons]
    congr 1
    cases l <;> rfl

/-- Filtering a record list to its runtime records does
not change the commit count: Commit records are
runtime records. -/
theorem commitCount_runtimeRecs (R : List LogRec) :
    commitCount (runtimeRecs R) = commitCount R := by
  unfold commitCount runtimeRecs
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro r _
  cases hr : r.kind <;> simp [isRuntimeRec, isCommitRec, hr]

/-- **The prefix state's `commitSeq` is the prefix
cut**: the prefix steps contain exactly the prefix's
Commit records' worth of commit steps. -/
theorem prefixState_commitSeq {ls : List Label}
    {s : State} {d : DurableState} (hex : Execution ls s)
    (hlink : Linked ls d) :
    ∀ sR, prefixState ls (validPrefix d) = some sR →
      sR.commitSeq = commitCut (validPrefix d) := by
  intro sR hsR
  have h1 := commitSeq_run (prefixSteps ls (validPrefix d))
    initialState sR hsR
  have h2 := commitCount_logOf (prefixSteps ls (validPrefix d))
  have h3 := logOf_prefixSteps hlink
  rw [h3, commitCount_runtimeRecs] at h2
  unfold commitCut
  rw [h1, ← h2]
  simp [initialState]


/-! ### Erasure at the chain level -/

/-- One chain under `eraseTxEffects` for `T`: `T`'s
versions removed, `T`'s deleter marks cleared. This is
exactly the inner `filterMap` of `Model.eraseTxEffects`,
named so the walk lemmas can speak about it. -/
def eraseChain (T : TxId) (ch : List Version) : List Version :=
  ch.filterMap (fun v => if v.creator = T then none
    else some (if v.deleter = T then { v with deleter := 0 }
      else v))

/-- **The chain after an abort** is the erased chain:
recovery's undo at the model's semantic level. (Key
uniqueness of `content` is what makes the erased lookup
agree with the erasure of the lookup.) -/
theorem chainOf_abortEffect {s : State} (hWF : WellFormed s)
    (T : TxId) (k : Key) :
    chainOf (abortEffect s T) k = eraseChain T (chainOf s k) := by
  have hcontent : (abortEffect s T).content
      = (eraseTxEffects s T).content := rfl
  by_cases hE : eraseChain T (chainOf s k) = []
  · have hnone : alookup (eraseTxEffects s T).content k
        = none := by
      cases hal : alookup (eraseTxEffects s T).content k with
      | none => rfl
      | some c =>
        exfalso
        have hmem : (k, c) ∈ (eraseTxEffects s T).content :=
          mem_of_alookup hal
        obtain ⟨ch, hch, hceq, hcne⟩ := mem_eraseTxEffects.mp hmem
        have hceq' : c = eraseChain T ch := hceq
        have hal2 : alookup s.content k = some ch :=
          alookup_of_mem hWF.contentNodup hch
        have hchain : chainOf s k = ch := by simp [chainOf, hal2]
        rw [hchain] at hE
        rw [hE] at hceq'
        exact hcne hceq'
    have hL : chainOf (abortEffect s T) k = [] := by
      show (alookup (abortEffect s T).content k).getD [] = []
      rw [hcontent, hnone]
      rfl
    rw [hL, hE]
  · have hmem0 : (k, chainOf s k) ∈ s.content := by
      cases hal : alookup s.content k with
      | none =>
        exfalso
        have hch0 : chainOf s k = [] := by simp [chainOf, hal]
        rw [hch0] at hE
        exact hE rfl
      | some ch =>
        have h1 : (k, ch) ∈ s.content := mem_of_alookup hal
        have h2 : chainOf s k = ch := by simp [chainOf, hal]
        rw [h2]
        exact h1
    have hmem : (k, eraseChain T (chainOf s k))
        ∈ (eraseTxEffects s T).content :=
      mem_eraseTxEffects.mpr ⟨chainOf s k, hmem0, rfl, hE⟩
    have hal : alookup (eraseTxEffects s T).content k
        = some (eraseChain T (chainOf s k)) :=
      alookup_of_mem (wf_eraseTxEffects hWF T).contentNodup hmem
    simp [chainOf, hcontent, hal]

/-- The status table after an abort, at the list level
the visibility tests consume. -/
theorem statusOfL_abortEffect (s : State) (T x : TxId) :
    statusOfL (abortEffect s T).status x
      = if x = T then .aborted else statusOfL s.status x := by
  show statusOf (abortEffect s T) x
    = if x = T then .aborted else statusOf s x
  rw [abortEffect, statusOf_terminate, statusOf_eraseTxEffects]

/-! ### The walk lemmas: erasure is invisible to
bystander readers -/

/-- The creator test only reads the status of the
creator in question. -/
theorem creatorVisible_congr {st st' : List (TxId × TxStatus)}
    {snap self x : Nat}
    (h : statusOfL st' x = statusOfL st x) :
    creatorVisible st' snap self x = creatorVisible st snap self x := by
  unfold creatorVisible
  rw [h]

/-- The deleter test only reads the status of the
deleter in question. -/
theorem deleterApplies_congr {st st' : List (TxId × TxStatus)}
    {snap x : Nat}
    (h : statusOfL st' x = statusOfL st x) :
    deleterApplies st' snap x = deleterApplies st snap x := by
  unfold deleterApplies
  rw [h]

/-- **Content-level undo, active loser.** If `T`'s
outcome in `st` makes its versions fail the creator
test and its delete marks fail the deleter test (the
active case), then erasing `T` from a chain changes no
bystander's walk over it — under the post-abort status
table `st'`, which differs from `st` only at `T`. -/
theorem visibleVersion_eraseChain_active {st st' : List (TxId × TxStatus)}
    {snap : Nat} {T : TxId} (hT0 : T ≠ 0)
    (hst : ∀ x, statusOfL st' x
      = if x = T then .aborted else statusOfL st x)
    (hcv : creatorVisible st snap 0 T = false)
    (hda : deleterApplies st snap T = false) :
    ∀ ch, visibleVersion st' snap 0 (eraseChain T ch)
      = visibleVersion st snap 0 ch := by
  intro ch
  induction ch with
  | nil => rfl
  | cons v ch ih =>
    by_cases hc : v.creator = T
    · have herase : eraseChain T (v :: ch) = eraseChain T ch := by
        unfold eraseChain
        simp only [List.filterMap_cons, if_pos hc]
      rw [herase, ih]
      show visibleVersion st snap 0 ch
        = visibleVersion st snap 0 (v :: ch)
      rw [visibleVersion]
      by_cases hd0 : v.deleter = 0
      · rw [if_neg (by simp [hd0] : ¬ (v.deleter ≠ 0 ∧ v.deleter = 0))]
        rw [← hc] at hcv
        rw [if_neg (by simp [hcv] : ¬ (creatorVisible st snap 0 v.creator = true))]
      · rw [if_neg (by simp [hd0] : ¬ (v.deleter ≠ 0 ∧ v.deleter = 0))]
        rw [← hc] at hcv
        rw [if_neg (by simp [hcv] : ¬ (creatorVisible st snap 0 v.creator = true))]
    · have hcv' : creatorVisible st' snap 0 v.creator
          = creatorVisible st snap 0 v.creator :=
        creatorVisible_congr (by rw [hst v.creator, if_neg hc])
      have herase : eraseChain T (v :: ch)
          = (if v.deleter = T then { v with deleter := 0 } else v)
            :: eraseChain T ch := by
        unfold eraseChain
        simp only [List.filterMap_cons, if_neg hc]
      rw [herase]
      rw [visibleVersion, visibleVersion]
      by_cases hd0 : v.deleter = 0
      · have hv'1 : (if v.deleter = T then { v with deleter := 0 }
            else v).deleter = 0 := by
          rw [if_neg (by rw [hd0]; exact Ne.symm hT0 : ¬ v.deleter = T)]
          exact hd0
        have hv'2 : (if v.deleter = T then { v with deleter := 0 }
            else v).creator = v.creator := by
          by_cases hdt : v.deleter = T
          · rw [if_pos hdt]
          · rw [if_neg hdt]
        have hv'3 : (if v.deleter = T then { v with deleter := 0 }
            else v).value = v.value := by
          by_cases hdt : v.deleter = T
          · rw [if_pos hdt]
          · rw [if_neg hdt]
        rw [if_neg (by simp [hv'1] : ¬ ((if v.deleter = T
              then { v with deleter := 0 } else v).deleter ≠ 0
            ∧ (if v.deleter = T then { v with deleter := 0 }
              else v).deleter = 0)),
          if_neg (by simp [hd0] : ¬ (v.deleter ≠ 0 ∧ v.deleter = 0))]
        rw [hv'2, hcv']
        by_cases hcvv : creatorVisible st snap 0 v.creator = true
        · rw [if_pos hcvv, if_pos hcvv]
          rw [if_pos (by simp [hv'1] : (if v.deleter = T
                then { v with deleter := 0 } else v).deleter = 0),
            if_pos hd0, hv'3]
        · rw [if_neg (by simp [hcvv] : ¬ (creatorVisible st snap 0 v.creator = true)),
            if_neg (by simp [hcvv] : ¬ (creatorVisible st snap 0 v.creator = true))]
          exact ih
      · by_cases hdt : v.deleter = T
        · have hv'1 : (if v.deleter = T then { v with deleter := 0 }
              else v).deleter = 0 := by rw [if_pos hdt]
          have hv'2 : (if v.deleter = T then { v with deleter := 0 }
              else v).creator = v.creator := by rw [if_pos hdt]
          have hv'3 : (if v.deleter = T then { v with deleter := 0 }
              else v).value = v.value := by rw [if_pos hdt]
          rw [if_neg (by simp [hv'1] : ¬ ((if v.deleter = T
                then { v with deleter := 0 } else v).deleter ≠ 0
              ∧ (if v.deleter = T then { v with deleter := 0 }
                else v).deleter = 0)),
            if_neg (by simp [hd0] : ¬ (v.deleter ≠ 0 ∧ v.deleter = 0))]
          rw [hv'2, hcv']
          by_cases hcvv : creatorVisible st snap 0 v.creator = true
          · rw [if_pos hcvv, if_pos hcvv]
            rw [if_pos (by simp [hv'1] : (if v.deleter = T
                  then { v with deleter := 0 } else v).deleter = 0)]
            rw [if_neg (by simp [hdt, hda] : ¬ (deleterApplies st snap v.deleter = true)),
              hv'3]
            rw [if_neg (by rw [hdt]; exact hT0 : ¬ v.deleter = 0)]
          · rw [if_neg (by simp [hcvv] : ¬ (creatorVisible st snap 0 v.creator = true)),
              if_neg (by simp [hcvv] : ¬ (creatorVisible st snap 0 v.creator = true))]
            exact ih
        · have hv'1 : (if v.deleter = T then { v with deleter := 0 }
              else v).deleter = v.deleter := by rw [if_neg hdt]
          have hv'2 : (if v.deleter = T then { v with deleter := 0 }
              else v).creator = v.creator := by rw [if_neg hdt]
          have hv'3 : (if v.deleter = T then { v with deleter := 0 }
              else v).value = v.value := by rw [if_neg hdt]
          have hda' : deleterApplies st' snap v.deleter
              = deleterApplies st snap v.deleter :=
            deleterApplies_congr (by rw [hst v.deleter, if_neg hdt])
          rw [if_neg (by simp [hv'1, hd0] : ¬ ((if v.deleter = T
                then { v with deleter := 0 } else v).deleter ≠ 0
              ∧ (if v.deleter = T then { v with deleter := 0 }
                else v).deleter = 0)),
            if_neg (by simp [hd0] : ¬ (v.deleter ≠ 0 ∧ v.deleter = 0))]
          rw [hv'2, hcv']
          by_cases hcvv : creatorVisible st snap 0 v.creator = true
          · rw [if_pos hcvv, if_pos hcvv]
            rw [if_neg (by simp [hv'1, hd0] : ¬ (if v.deleter = T
                  then { v with deleter := 0 } else v).deleter = 0),
              if_neg hd0, hv'1, hda']
            by_cases hdav : deleterApplies st snap v.deleter = true
            · rw [if_pos hdav, if_pos hdav]
            · rw [if_neg (by simp [hdav] : ¬ (deleterApplies st snap v.deleter = true)),
                if_neg (by simp [hdav] : ¬ (deleterApplies st snap v.deleter = true)),
                hv'3]
          · rw [if_neg (by simp [hcvv] : ¬ (creatorVisible st snap 0 v.creator = true)),
              if_neg (by simp [hcvv] : ¬ (creatorVisible st snap 0 v.creator = true))]
            exact ih

/-- **Content-level undo, unmentioned loser.** If no
version in a chain mentions `T` at all, erasure leaves
the chain untouched, and the walk only ever consults
statuses other than `T`'s. -/
theorem visibleVersion_eraseChain_unmentioned
    {st st' : List (TxId × TxStatus)}
    {snap : Nat} {T : TxId}
    (hst : ∀ x, x ≠ T → statusOfL st' x = statusOfL st x) :
    ∀ ch, (∀ v ∈ ch, v.creator ≠ T ∧ v.deleter ≠ T) →
      visibleVersion st' snap 0 (eraseChain T ch)
        = visibleVersion st snap 0 ch := by
  intro ch
  induction ch with
  | nil => intro _; rfl
  | cons v ch ih =>
    intro hnm
    have hv := hnm v (by simp)
    have hch : ∀ v ∈ ch, v.creator ≠ T ∧ v.deleter ≠ T :=
      fun w hw => hnm w (by simp [hw])
    have herase : eraseChain T (v :: ch) = v :: eraseChain T ch := by
      unfold eraseChain
      simp only [List.filterMap_cons, if_neg hv.1, if_neg hv.2]
    rw [herase]
    have hcv' : creatorVisible st' snap 0 v.creator
        = creatorVisible st snap 0 v.creator :=
      creatorVisible_congr (hst v.creator hv.1)
    have hda' : deleterApplies st' snap v.deleter
        = deleterApplies st snap v.deleter :=
      deleterApplies_congr (hst v.deleter hv.2)
    rw [visibleVersion, visibleVersion]
    by_cases hd0 : v.deleter = 0
    · rw [if_neg (by simp [hd0] : ¬ (v.deleter ≠ 0 ∧ v.deleter = 0)),
        if_neg (by simp [hd0] : ¬ (v.deleter ≠ 0 ∧ v.deleter = 0)),
        hcv']
      by_cases hcvv : creatorVisible st snap 0 v.creator = true
      · rw [if_pos hcvv, if_pos hcvv, if_pos hd0, if_pos hd0]
      · rw [if_neg (by simp [hcvv] : ¬ (creatorVisible st snap 0 v.creator = true)),
          if_neg (by simp [hcvv] : ¬ (creatorVisible st snap 0 v.creator = true))]
        exact ih hch
    · rw [if_neg (by simp [hd0] : ¬ (v.deleter ≠ 0 ∧ v.deleter = 0)),
        if_neg (by simp [hd0] : ¬ (v.deleter ≠ 0 ∧ v.deleter = 0)),
        hcv']
      by_cases hcvv : creatorVisible st snap 0 v.creator = true
      · rw [if_pos hcvv, if_pos hcvv, if_neg hd0, if_neg hd0, hda']
      · rw [if_neg (by simp [hcvv] : ¬ (creatorVisible st snap 0 v.creator = true)),
          if_neg (by simp [hcvv] : ¬ (creatorVisible st snap 0 v.creator = true))]
        exact ih hch


/-! ### Mention: where a transaction's effects live -/

/-- `T` is mentioned in `s`: some chain holds a version
`T` created, or a version carrying `T`'s delete mark. -/
def Mention (s : State) (T : TxId) : Prop :=
  ∃ k, ∃ v ∈ chainOf s k, v.creator = T ∨ v.deleter = T

/-- Well-formedness is preserved by every step. -/
theorem wf_step_all {s s' : State} {l : Label}
    (hWF : WellFormed s) (h : nextState s l = some s') :
    WellFormed s' := by
  cases l with
  | begin U => exact wf_step_begin hWF h
  | get U k v => exact wf_step_get hWF h
  | scan U lo hi result => exact wf_step_scan hWF h
  | stage U k v => exact wf_step_stage hWF h
  | stageDelete U k => exact wf_step_stageDelete hWF h
  | acquire U k => exact wf_step_acquire hWF h
  | applyWrite U k => exact wf_step_applyWrite hWF h
  | commit U => exact wf_step_commit hWF h
  | abort U => exact wf_step_abort hWF h
  | timeoutAbort U => exact wf_step_timeoutAbort hWF h
  | deadlockAbort U => exact wf_step_deadlockAbort hWF h
  | dropOutcome U => exact wf_step_dropOutcome hWF h
  | beginCollectionRound => exact wf_step_beginCollectionRound hWF h
  | completeCollectionPass => exact wf_step_completeCollectionPass hWF h
  | recordDeferral U n => exact wf_step_recordDeferral hWF h
  | issueTicket n => exact wf_step_issueTicket hWF h
  | retireTicket n => exact wf_step_retireTicket hWF h

/-- A successful write step's transaction was active. -/
theorem applyWrite_some_active {s s' : State} {T : TxId}
    {k : Key} (h : nextState s (.applyWrite T k) = some s') :
    statusOf s T = .active := by
  by_cases hia : isActive s T = true
  · cases hst : statusOf s T with
    | active => rfl
    | committed c => simp [isActive, hst] at hia
    | aborted => simp [isActive, hst] at hia
    | unknown => simp [isActive, hst] at hia
  · exfalso
    have hia' : isActive s T = false := by
      cases hia2 : isActive s T with
      | false => rfl
      | true => exact absurd hia2 hia
    simp only [nextState, hia', Bool.not_false, Bool.true_or,
      if_true] at h
    cases h

/-- A successful outcome-drop's transaction was
committed or aborted. -/
theorem dropOutcome_some_status {s s' : State} {T : TxId}
    (h : nextState s (.dropOutcome T) = some s') :
    (∃ c, statusOf s T = .committed c)
      ∨ statusOf s T = .aborted := by
  have h2 : nextState s (.dropOutcome T) = some s' := h
  simp only [nextState] at h2
  cases hst : statusOf s T with
  | committed csn =>
    simp only [hst] at h2
    exact Or.inl ⟨csn, rfl⟩
  | aborted =>
    simp only [hst] at h2
    exact Or.inr rfl
  | active => simp only [hst] at h2; cases h2
  | unknown => simp only [hst] at h2; cases h2

/-- Chains are untouched by consuming a staged write. -/
theorem chainOf_consumeStaged (s : State) (U : TxId) (k k' : Key) :
    chainOf (consumeStaged s U k) k' = chainOf s k' := rfl

/-- **Mention pushes back over a step** that is not the
mentioned transaction's own write: the version witnessing
the mention afterwards already witnessed it before. -/
theorem mention_step_back {s s' : State} {l : Label}
    (hWF : WellFormed s) (h : nextState s l = some s')
    {T : TxId} (hT0 : T ≠ 0) (hna : ∀ k, l ≠ .applyWrite T k)
    (hM : Mention s' T) : Mention s T := by
  obtain ⟨k', v, hv, hmen⟩ := hM
  have h2 : nextState s l = some s' := h
  cases l with
  | applyWrite U k =>
    have hUT : U ≠ T := fun hUT => hna k (by rw [hUT])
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
      | some val =>
        dsimp only at h2
        by_cases hcond4 : (!fcwDeleterOk s U (chainOf s k)) = true
        · rw [if_pos hcond4] at h2; cases h2
        · rw [if_neg hcond4] at h2
          have hs' : s' = consumeStaged
              (setChain s k (⟨U, 0, val⟩ :: chainOf s k)) U k :=
            (Option.some.inj h2).symm
          subst hs'
          rw [chainOf_consumeStaged] at hv
          by_cases hk' : k' = k
          · rw [hk'] at hv
            rw [chainOf_setChain] at hv
            cases hv with
            | head =>
              exfalso
              cases hmen with
              | inl hc => exact hUT hc
              | inr hd => exact hT0 hd.symm
            | tail _ hv' => exact ⟨k, v, hv', hmen⟩
          · rw [chainOf_setChain_of_ne _ _ hk'] at hv
            exact ⟨k', v, hv, hmen⟩
      | none =>
        dsimp only at h2
        cases hch : chainOf s k with
        | nil =>
          simp only [hch] at h2
          have hs' : s' = consumeStaged s U k :=
            (Option.some.inj h2).symm
          subst hs'
          rw [chainOf_consumeStaged] at hv
          exact ⟨k', v, hv, hmen⟩
        | cons w rest =>
          simp only [hch] at h2
          by_cases hcond4 : w.deleter ≠ 0 ∧ w.deleter ≠ U
          · rw [if_pos hcond4] at h2; cases h2
          · rw [if_neg hcond4] at h2
            have hs' : s' = consumeStaged
                (setChain s k ({ w with deleter := U } :: rest)) U k :=
              (Option.some.inj h2).symm
            subst hs'
            rw [chainOf_consumeStaged] at hv
            by_cases hk' : k' = k
            · rw [hk'] at hv
              rw [chainOf_setChain] at hv
              cases hv with
              | head =>
                cases hmen with
                | inl hc =>
                  have hwmem : w ∈ chainOf s k := by
                    rw [hch]
                    exact List.mem_cons_self
                  exact ⟨k, w, hwmem, Or.inl hc⟩
                | inr hd => exact absurd hd hUT
              | tail _ hv' =>
                have hvmem : v ∈ chainOf s k := by
                  rw [hch]
                  exact List.mem_cons_of_mem w hv'
                exact ⟨k, v, hvmem, hmen⟩
            · rw [chainOf_setChain_of_ne _ _ hk'] at hv
              exact ⟨k', v, hv, hmen⟩
  | abort U =>
    by_cases hcond : (!isActive s U) = true
    · simp only [nextState, if_pos hcond] at h2; cases h2
    · simp only [nextState, if_neg hcond] at h2
      have hs' : s' = abortEffect s U := (Option.some.inj h2).symm
      subst hs'
      rw [chainOf_abortEffect hWF] at hv
      obtain ⟨w, hw, hwne, hweq⟩ := mem_filterMap_erase.mp hv
      have hvc : v.creator = w.creator := by
        rw [hweq]
        by_cases hwd : w.deleter = U
        · rw [if_pos hwd]
        · rw [if_neg hwd]
      have hvd : v.deleter
          = if w.deleter = U then 0 else w.deleter := by
        rw [hweq]
        by_cases hwd : w.deleter = U
        · rw [if_pos hwd, if_pos hwd]
        · rw [if_neg hwd, if_neg hwd]
      by_cases hUT : U = T
      · exfalso
        subst hUT
        cases hmen with
        | inl hc => exact hwne (hvc.symm.trans hc)
        | inr hd =>
          by_cases hwd : w.deleter = U
          · rw [if_pos hwd] at hvd
            exact hT0 (hvd.symm.trans hd).symm
          · rw [if_neg hwd] at hvd
            exact hwd (hvd.symm.trans hd)
      · refine ⟨k', w, hw, ?_⟩
        cases hmen with
        | inl hc => exact Or.inl (hvc.symm.trans hc)
        | inr hd =>
          by_cases hwd : w.deleter = U
          · rw [if_pos hwd] at hvd
            exfalso
            exact hT0 (hvd.symm.trans hd).symm
          · rw [if_neg hwd] at hvd
            exact Or.inr (hvd.symm.trans hd)
  | timeoutAbort U =>
    by_cases hcond : (!isActive s U || !isWaiting s U) = true
    · simp only [nextState, if_pos hcond] at h2; cases h2
    · simp only [nextState, if_neg hcond] at h2
      have hs' : s' = abortEffect s U := (Option.some.inj h2).symm
      subst hs'
      rw [chainOf_abortEffect hWF] at hv
      obtain ⟨w, hw, hwne, hweq⟩ := mem_filterMap_erase.mp hv
      have hvc : v.creator = w.creator := by
        rw [hweq]
        by_cases hwd : w.deleter = U
        · rw [if_pos hwd]
        · rw [if_neg hwd]
      have hvd : v.deleter
          = if w.deleter = U then 0 else w.deleter := by
        rw [hweq]
        by_cases hwd : w.deleter = U
        · rw [if_pos hwd, if_pos hwd]
        · rw [if_neg hwd, if_neg hwd]
      by_cases hUT : U = T
      · exfalso
        subst hUT
        cases hmen with
        | inl hc => exact hwne (hvc.symm.trans hc)
        | inr hd =>
          by_cases hwd : w.deleter = U
          · rw [if_pos hwd] at hvd
            exact hT0 (hvd.symm.trans hd).symm
          · rw [if_neg hwd] at hvd
            exact hwd (hvd.symm.trans hd)
      · refine ⟨k', w, hw, ?_⟩
        cases hmen with
        | inl hc => exact Or.inl (hvc.symm.trans hc)
        | inr hd =>
          by_cases hwd : w.deleter = U
          · rw [if_pos hwd] at hvd
            exfalso
            exact hT0 (hvd.symm.trans hd).symm
          · rw [if_neg hwd] at hvd
            exact Or.inr (hvd.symm.trans hd)
  | deadlockAbort U =>
    by_cases hcond : (!isActive s U || !victimOk s U) = true
    · simp only [nextState, if_pos hcond] at h2; cases h2
    · simp only [nextState, if_neg hcond] at h2
      have hs' : s' = abortEffect s U := (Option.some.inj h2).symm
      subst hs'
      rw [chainOf_abortEffect hWF] at hv
      obtain ⟨w, hw, hwne, hweq⟩ := mem_filterMap_erase.mp hv
      have hvc : v.creator = w.creator := by
        rw [hweq]
        by_cases hwd : w.deleter = U
        · rw [if_pos hwd]
        · rw [if_neg hwd]
      have hvd : v.deleter
          = if w.deleter = U then 0 else w.deleter := by
        rw [hweq]
        by_cases hwd : w.deleter = U
        · rw [if_pos hwd, if_pos hwd]
        · rw [if_neg hwd, if_neg hwd]
      by_cases hUT : U = T
      · exfalso
        subst hUT
        cases hmen with
        | inl hc => exact hwne (hvc.symm.trans hc)
        | inr hd =>
          by_cases hwd : w.deleter = U
          · rw [if_pos hwd] at hvd
            exact hT0 (hvd.symm.trans hd).symm
          · rw [if_neg hwd] at hvd
            exact hwd (hvd.symm.trans hd)
      · refine ⟨k', w, hw, ?_⟩
        cases hmen with
        | inl hc => exact Or.inl (hvc.symm.trans hc)
        | inr hd =>
          by_cases hwd : w.deleter = U
          · rw [if_pos hwd] at hvd
            exfalso
            exact hT0 (hvd.symm.trans hd).symm
          · rw [if_neg hwd] at hvd
            exact Or.inr (hvd.symm.trans hd)
  | _ =>
    have hcont : s'.content = s.content :=
      content_step_of_not_write h
        (fun U k hcon => by cases hcon)
        (fun U hcon => by cases hcon)
        (fun U hcon => by cases hcon)
        (fun U hcon => by cases hcon)
    have hch : chainOf s' k' = chainOf s k' := by
      unfold chainOf
      rw [hcont]
    rw [hch] at hv
    exact ⟨k', v, hv, hmen⟩

/-- **A mentioned transaction with unknown outcome was
once committed, commits in the run, or was mentioned
with unknown outcome from the start.** (The
prefix-time status reading of §4.1: a transaction whose
outcome was dropped inside the prefix and that still
has effects there must have been dropped by the
committed arm — its Commit record is in the prefix.) -/
theorem unknown_mention_commit {T : TxId} (hT0 : T ≠ 0) :
    ∀ (ls' : List Label) (s₀ s : State), WellFormed s₀ →
      runFrom s₀ ls' = some s → statusOf s T = .unknown →
      Mention s T →
      (∃ c, statusOf s₀ T = .committed c) ∨ (.commit T) ∈ ls'
        ∨ (statusOf s₀ T = .unknown ∧ Mention s₀ T) := by
  intro ls'
  induction ls' with
  | nil =>
    intro s₀ s hWF hr hst hM
    have hss : s₀ = s := Option.some.inj hr
    subst hss
    exact Or.inr (Or.inr ⟨hst, hM⟩)
  | cons l ls' ih =>
    intro s₀ s hWF hr hst hM
    cases hnext : nextState s₀ l with
    | none =>
      simp only [runFrom, hnext] at hr
      cases hr
    | some s₁ =>
      simp only [runFrom, hnext] at hr
      have hWF₁ : WellFormed s₁ := wf_step_all hWF hnext
      rcases ih s₁ s hWF₁ hr hst hM with hcom | hmem | ⟨hunk, hM₁⟩
      · -- committed at s₁: one more step back
        obtain ⟨c, hc⟩ := hcom
        rcases statusOf_step_back l hnext hc with hback | ⟨hl, -⟩
        · exact Or.inl ⟨c, hback⟩
        · exact Or.inr (Or.inl (by rw [hl]; exact List.mem_cons_self))
      · exact Or.inr (Or.inl (List.mem_cons_of_mem l hmem))
      · -- unknown and mentioned at s₁: push over the first step
        have hna : ∀ k, l ≠ .applyWrite T k := by
          intro k hlk
          rw [hlk] at hnext
          have hact := applyWrite_some_active hnext
          rcases statusOf_step_spec _ hnext with hsp
            | ⟨U, hl, -, -, -⟩ | ⟨U, hl, -, -⟩
            | ⟨U, hl, -, -⟩ | ⟨U, hl, -⟩
          · rw [hsp T, hact] at hunk
            cases hunk
          · cases hl
          · cases hl
          · rcases hl with h1 | h1 | h1
            · cases h1
            · cases h1
            · cases h1
          · cases hl
        have hM₀ : Mention s₀ T :=
          mention_step_back hWF hnext hT0 hna hM₁
        cases hst₀ : statusOf s₀ T with
        | committed c => exact Or.inl ⟨c, rfl⟩
        | unknown => exact Or.inr (Or.inr ⟨rfl, hM₀⟩)
        | aborted =>
          exfalso
          obtain ⟨k', v, hv, hmen⟩ := hM₀
          have hcc := (chain_aborted_conditions hWF hst₀ k') v hv
          cases hmen with
          | inl hc => exact hcc.1 hc
          | inr hd => exact hcc.2 (by rw [hd]; exact hT0) hd
        | active =>
          exfalso
          rcases statusOf_step_spec l hnext with hsp
            | ⟨U, -, -, -, hsp⟩ | ⟨U, -, -, hsp⟩
            | ⟨U, -, -, hsp⟩ | ⟨U, hl, hsp⟩
          · rw [hsp T, hst₀] at hunk
            cases hunk
          · have hT := hsp T
            by_cases hUT : T = U
            · subst hUT
              rw [if_pos rfl] at hT
              rw [hT] at hunk
              cases hunk
            · rw [if_neg hUT, hst₀] at hT
              rw [hT] at hunk
              cases hunk
          · have hT := hsp T
            by_cases hUT : T = U
            · subst hUT
              rw [if_pos rfl] at hT
              rw [hT] at hunk
              cases hunk
            · rw [if_neg hUT, hst₀] at hT
              rw [hT] at hunk
              cases hunk
          · have hT := hsp T
            by_cases hUT : T = U
            · subst hUT
              rw [if_pos rfl] at hT
              rw [hT] at hunk
              cases hunk
            · rw [if_neg hUT, hst₀] at hT
              rw [hT] at hunk
              cases hunk
          · have hT := hsp T
            by_cases hUT : T = U
            · subst hUT
              have hl' : l = .dropOutcome T := hl
              rw [hl'] at hnext
              rcases dropOutcome_some_status hnext with ⟨c, hc⟩ | hab
              · rw [hc] at hst₀
                cases hst₀
              · rw [hab] at hst₀
                cases hst₀
            · rw [if_neg hUT, hst₀] at hT
              rw [hT] at hunk
              cases hunk



/-! ### The loser-erasure fold -/

/-- Mention pushes back over one erasure: a version
mentioning `U` after `T`'s erasure already mentioned
`U` before it (for `U ≠ T`, `U ≠ 0`). -/
theorem mention_erase_back {s : State} {T U : TxId}
    (hUT : U ≠ T) (hU0 : U ≠ 0) {k : Key} {v : Version}
    (hv : v ∈ eraseChain T (chainOf s k))
    (hmen : v.creator = U ∨ v.deleter = U) :
    Mention s U := by
  obtain ⟨w, hw, hwne, hweq⟩ := mem_filterMap_erase.mp hv
  have hvc : v.creator = w.creator := by
    rw [hweq]
    by_cases hwd : w.deleter = T
    · rw [if_pos hwd]
    · rw [if_neg hwd]
  have hvd : v.deleter
      = if w.deleter = T then 0 else w.deleter := by
    rw [hweq]
    by_cases hwd : w.deleter = T
    · rw [if_pos hwd, if_pos hwd]
    · rw [if_neg hwd, if_neg hwd]
  refine ⟨k, w, hw, ?_⟩
  cases hmen with
  | inl hc => exact Or.inl (hvc.symm.trans hc)
  | inr hd =>
    by_cases hwd : w.deleter = T
    · rw [if_pos hwd] at hvd
      exfalso
      exact hU0 (hvd.symm.trans hd).symm
    · rw [if_neg hwd] at hvd
      exact Or.inr (hvd.symm.trans hd)

/-- Erasure does not move `commitSeq`. -/
theorem commitSeq_abortEffect (s : State) (T : TxId) :
    (abortEffect s T).commitSeq = s.commitSeq := by
  rw [abortEffect, commitSeq_terminate, commitSeq_eraseTxEffects]

/-- Nor does the whole loser fold. -/
theorem commitSeq_foldl_abortEffect :
    ∀ (L : List TxId) (s : State),
      (L.foldl (fun st T => abortEffect st T) s).commitSeq
        = s.commitSeq := by
  intro L
  induction L with
  | nil => intro s; rfl
  | cons T L ih =>
    intro s
    show (L.foldl (fun st T => abortEffect st T)
      (abortEffect s T)).commitSeq = s.commitSeq
    rw [ih, commitSeq_abortEffect]

/-- Well-formedness survives the loser fold, while the
fold's transactions stay burned. -/
theorem foldl_abortEffect_wf :
    ∀ (L : List TxId) (s : State), WellFormed s →
      (∀ T ∈ L, T ∈ s.burned) →
      WellFormed (L.foldl (fun st T => abortEffect st T) s)
      ∧ ∀ T ∈ L, T ∈ (L.foldl (fun st T => abortEffect st T) s).burned := by
  intro L
  induction L with
  | nil => intro s hWF _; exact ⟨hWF, fun _ h => by cases h⟩
  | cons T L ih =>
    intro s hWF hb
    have hT : T ∈ s.burned := hb T (List.mem_cons_self)
    have hL : ∀ U ∈ L, U ∈ s.burned :=
      fun U hU => hb U (List.mem_cons_of_mem T hU)
    have hWF' : WellFormed (abortEffect s T) :=
      wf_abortEffect hWF T hT
    have hb' : ∀ U ∈ L, U ∈ (abortEffect s T).burned := by
      intro U hU
      have h1 : (abortEffect s T).burned = s.burned := by
        rw [abortEffect, burned_terminate, burned_eraseTxEffects]
      rw [h1]
      exact hL U hU
    show WellFormed (L.foldl (fun st T => abortEffect st T)
        (abortEffect s T))
      ∧ ∀ U ∈ (T :: L), U ∈ (L.foldl (fun st T => abortEffect st T)
        (abortEffect s T)).burned
    obtain ⟨hWF2, hb2⟩ := ih (abortEffect s T) hWF' hb'
    refine ⟨hWF2, ?_⟩
    intro U hU
    cases hU with
    | head =>
      have h1 : ∀ (L : List TxId) (s : State) (U : TxId),
          U ∈ s.burned →
          U ∈ (L.foldl (fun st T => abortEffect st T) s).burned := by
        intro L
        induction L with
        | nil => intro s U hU; exact hU
        | cons T' L ih' =>
          intro s U hU
          show U ∈ (L.foldl (fun st T => abortEffect st T)
            (abortEffect s T')).burned
          apply ih'
          have h2 : (abortEffect s T').burned = s.burned := by
            rw [abortEffect, burned_terminate, burned_eraseTxEffects]
          rw [h2]
          exact hU
      apply h1
      have h2 : (abortEffect s T).burned = s.burned := by
        rw [abortEffect, burned_terminate, burned_eraseTxEffects]
      rw [h2]
      exact hT
    | tail _ hU' => exact hb2 U hU'

/-- The fold invariant: a loser that recovery may erase
without changing any bystander reading — nonzero, and
either still active (its versions fail the creator
test, its marks the deleter test) or mentioned nowhere
(its own abort, or the aborted-arm outcome drop,
already erased it). -/
def LoserOk (s : State) (T : TxId) : Prop :=
  T ≠ 0 ∧ (statusOf s T = .active ∨ ¬ Mention s T)

/-- LoserOk survives erasing a *different* loser. -/
theorem loserOk_abortEffect {s : State} (hWF : WellFormed s)
    {T U : TxId} (hUT : U ≠ T) (hU : LoserOk s U)
    (hburned : U ∈ (abortEffect s T).burned) :
    LoserOk (abortEffect s T) U := by
  refine ⟨hU.1, ?_⟩
  have hst : statusOf (abortEffect s T) U = statusOf s U := by
    rw [abortEffect, statusOf_terminate, statusOf_eraseTxEffects]
    exact if_neg hUT
  rw [hst]
  cases hU.2 with
  | inl hact => exact Or.inl hact
  | inr hnm =>
    refine Or.inr (fun hM => ?_)
    obtain ⟨k, v, hv, hmen⟩ := hM
    rw [chainOf_abortEffect hWF] at hv
    exact hnm (mention_erase_back hUT hU.1 hv hmen)

/-- **The fold**: erasing losers one by one, in list
order, changes no key's bystander reading at the
post-recovery snapshot. -/
theorem fold_erasure_walks :
    ∀ (L : List TxId) (s : State), WellFormed s →
      L.Nodup → (∀ T ∈ L, LoserOk s T) →
      (∀ T ∈ L, T ∈ s.burned) →
      ∀ k, visibleVersion
          (L.foldl (fun st T => abortEffect st T) s).status
          s.commitSeq 0
          (chainOf (L.foldl (fun st T => abortEffect st T) s) k)
        = visibleVersion s.status s.commitSeq 0 (chainOf s k) := by
  intro L
  induction L with
  | nil => intro s _ _ _ _ k; rfl
  | cons T L ih =>
    intro s hWF hnd hok hb k
    have hT : LoserOk s T := hok T (List.mem_cons_self)
    have hTb : T ∈ s.burned := hb T (List.mem_cons_self)
    have hnd' : L.Nodup := (List.nodup_cons.mp hnd).2
    have hTnin : T ∉ L := (List.nodup_cons.mp hnd).1
    have hWF' : WellFormed (abortEffect s T) :=
      wf_abortEffect hWF T hTb
    have hbL : ∀ U ∈ L, U ∈ s.burned :=
      fun U hU => hb U (List.mem_cons_of_mem T hU)
    have hb' : ∀ U ∈ L, U ∈ (abortEffect s T).burned := by
      intro U hU
      have h1 : (abortEffect s T).burned = s.burned := by
        rw [abortEffect, burned_terminate, burned_eraseTxEffects]
      rw [h1]
      exact hbL U hU
    have hok' : ∀ U ∈ L, LoserOk (abortEffect s T) U := by
      intro U hU
      have hUT : U ≠ T := fun h => hTnin (h ▸ hU)
      exact loserOk_abortEffect hWF hUT (hok U (List.mem_cons_of_mem T hU))
        (hb' U hU)
    have hstep : visibleVersion (abortEffect s T).status
        s.commitSeq 0 (chainOf (abortEffect s T) k)
        = visibleVersion s.status s.commitSeq 0 (chainOf s k) := by
      rw [chainOf_abortEffect hWF]
      cases hT.2 with
      | inl hact =>
        have hactL : statusOfL s.status T = .active := hact
        have hcv : creatorVisible s.status s.commitSeq 0 T
            = false := by
          unfold creatorVisible
          rw [if_neg hT.1, hactL]
        have hda : deleterApplies s.status s.commitSeq T
            = false := by
          unfold deleterApplies
          rw [hactL]
        exact visibleVersion_eraseChain_active hT.1
          (fun x => statusOfL_abortEffect s T x) hcv hda _
      | inr hnm =>
        refine visibleVersion_eraseChain_unmentioned
          (st := s.status) (st' := (abortEffect s T).status)
          ?_ _ ?_
        · intro x hx
          rw [statusOfL_abortEffect, if_neg hx]
        · intro v hv
          constructor
          · intro hc
            exact hnm ⟨k, v, hv, Or.inl hc⟩
          · intro hd
            exact hnm ⟨k, v, hv, Or.inr hd⟩
    show visibleVersion
        (L.foldl (fun st T => abortEffect st T)
          (abortEffect s T)).status
        s.commitSeq 0
        (chainOf (L.foldl (fun st T => abortEffect st T)
          (abortEffect s T)) k)
      = visibleVersion s.status s.commitSeq 0 (chainOf s k)
    have hcs : (abortEffect s T).commitSeq = s.commitSeq :=
      commitSeq_abortEffect s T
    rw [← hcs]
    exact (ih (abortEffect s T) hWF' hnd' hok' hb' k).trans hstep

/-! ### Content congruence from walk agreement -/

theorem mem_insertKey {k x : Key} {l : List Key} :
    x ∈ insertKey k l ↔ x = k ∨ x ∈ l := by
  induction l with
  | nil => simp [insertKey]
  | cons a l ih =>
    unfold insertKey
    by_cases h : k ≤ a
    · rw [if_pos h]
      simp [List.mem_cons]
    · rw [if_neg h]
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h')
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h')
      · rintro (rfl | rfl | h')
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h')

theorem mem_sortKeys {x : Key} {l : List Key} :
    x ∈ sortKeys l ↔ x ∈ l := by
  induction l with
  | nil => simp [sortKeys]
  | cons a l ih =>
    show x ∈ insertKey a (sortKeys l) ↔ x ∈ a :: l
    rw [mem_insertKey, ih]
    simp only [List.mem_cons]

theorem insertKey_pairwise {k : Key} {l : List Key} :
    List.Pairwise (· < ·) l → k ∉ l →
    List.Pairwise (· < ·) (insertKey k l) := by
  induction l with
  | nil =>
    intro _ _
    simp [insertKey]
  | cons a l ih =>
    intro hp hk
    have ha : ∀ x ∈ l, a < x := (List.pairwise_cons.mp hp).1
    have hp' : List.Pairwise (· < ·) l :=
      (List.pairwise_cons.mp hp).2
    have hk' : k ∉ l := fun h => hk (List.mem_cons_of_mem a h)
    have hka : k ≠ a :=
      fun h => hk (by rw [h]; exact List.mem_cons_self)
    unfold insertKey
    by_cases hle : k ≤ a
    · rw [if_pos hle]
      refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ hp')
      · intro x hx
        cases hx with
        | head => exact Nat.lt_of_le_of_ne hle hka
        | tail _ hx' =>
          exact Nat.lt_trans (Nat.lt_of_le_of_ne hle hka) (ha x hx')
      · exact ha
    · rw [if_neg hle]
      refine List.Pairwise.cons ?_ (ih hp' hk')
      intro x hx
      rw [mem_insertKey] at hx
      cases hx with
      | inl hxk =>
        rw [hxk]
        exact Nat.lt_of_not_ge hle
      | inr hx' => exact ha x hx'

theorem sortKeys_pairwise {l : List Key} (hnd : l.Nodup) :
    List.Pairwise (· < ·) (sortKeys l) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    have hnd' := (List.nodup_cons.mp hnd).2
    have ha : a ∉ l := (List.nodup_cons.mp hnd).1
    have ha' : a ∉ sortKeys l := fun h => ha (mem_sortKeys.mp h)
    exact insertKey_pairwise (ih hnd') ha'

/-- The content listing is strictly sorted by key. -/
theorem contentAt_pairwise {s : State} (hWF : WellFormed s)
    (snap : Nat) :
    List.Pairwise (fun a b : Key × Value => a.1 < b.1)
      (contentAt s snap) := by
  have key : ∀ (ks : List Key), List.Pairwise (· < ·) ks →
      List.Pairwise (fun a b : Key × Value => a.1 < b.1)
        (ks.filterMap (fun k =>
          (visibleVersion s.status snap 0 (chainOf s k)).map
            (fun v => (k, v)))) := by
    intro ks
    induction ks with
    | nil => intro _; exact List.Pairwise.nil
    | cons k ks ih =>
      intro hp
      have hk : ∀ x ∈ ks, k < x := (List.pairwise_cons.mp hp).1
      have hp' : List.Pairwise (· < ·) ks :=
        (List.pairwise_cons.mp hp).2
      cases hv : visibleVersion s.status snap 0 (chainOf s k) with
      | none =>
        have : (k :: ks).filterMap (fun k =>
            (visibleVersion s.status snap 0 (chainOf s k)).map
              (fun v => (k, v)))
          = ks.filterMap (fun k =>
            (visibleVersion s.status snap 0 (chainOf s k)).map
              (fun v => (k, v))) := by
          simp [hv]
        rw [this]
        exact ih hp'
      | some v =>
        have hstep : (k :: ks).filterMap (fun k =>
            (visibleVersion s.status snap 0 (chainOf s k)).map
              (fun v => (k, v)))
          = (k, v) :: ks.filterMap (fun k =>
            (visibleVersion s.status snap 0 (chainOf s k)).map
              (fun v => (k, v))) := by
          simp [hv]
        rw [hstep]
        refine List.Pairwise.cons ?_ (ih hp')
        intro kv hkv
        obtain ⟨k₂, hk₂, hkv2⟩ := List.mem_filterMap.mp hkv
        cases hvv : visibleVersion s.status snap 0 (chainOf s k₂) with
        | none => simp [hvv] at hkv2
        | some v₂ =>
          simp only [hvv, Option.map_some, Option.some.injEq] at hkv2
          have h1 : kv.1 = k₂ := by
            rw [← hkv2]
          rw [h1]
          exact hk k₂ hk₂
  unfold contentAt
  exact key _ (sortKeys_pairwise hWF.contentNodup)

/-- Two strictly-key-sorted listings with the same
members are equal. -/
theorem pairwise_fst_eq_of_mem_eq {l₁ l₂ : List (Key × Value)}
    (h₁ : List.Pairwise (fun a b : Key × Value => a.1 < b.1) l₁)
    (h₂ : List.Pairwise (fun a b : Key × Value => a.1 < b.1) l₂)
    (hmem : ∀ kv, kv ∈ l₁ ↔ kv ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b l₂ =>
      exfalso
      have hb : b ∈ ([] : List (Key × Value)) :=
        (hmem b).mpr (List.mem_cons_self)
      cases hb
  | cons a l₁ ih =>
    cases l₂ with
    | nil =>
      exfalso
      have ha : a ∈ ([] : List (Key × Value)) :=
        (hmem a).mp (List.mem_cons_self)
      cases ha
    | cons b l₂ =>
      have ha₁ : ∀ kv ∈ l₁, a.1 < kv.1 :=
        (List.pairwise_cons.mp h₁).1
      have hb₂ : ∀ kv ∈ l₂, b.1 < kv.1 :=
        (List.pairwise_cons.mp h₂).1
      have hp₁ := (List.pairwise_cons.mp h₁).2
      have hp₂ := (List.pairwise_cons.mp h₂).2
      have hab : a = b := by
        have hain : a ∈ b :: l₂ := (hmem a).mp (List.mem_cons_self)
        have hbin : b ∈ a :: l₁ := (hmem b).mpr (List.mem_cons_self)
        cases hain with
        | head => rfl
        | tail _ hain' =>
          cases hbin with
          | head => rfl
          | tail _ hbin' =>
            exact (Nat.lt_asymm (ha₁ b hbin') (hb₂ a hain')).elim
      subst hab
      congr 1
      apply ih hp₁ hp₂
      intro kv
      constructor
      · intro hkv
        have h2 := (hmem kv).mp (List.mem_cons_of_mem a hkv)
        cases h2 with
        | head =>
          exfalso
          have hlt := ha₁ a hkv
          exact Nat.lt_irrefl _ hlt
        | tail _ h2' => exact h2'
      · intro hkv
        have h2 := (hmem kv).mpr (List.mem_cons_of_mem a hkv)
        cases h2 with
        | head =>
          exfalso
          have hlt := hb₂ a hkv
          exact Nat.lt_irrefl _ hlt
        | tail _ h2' => exact h2'

/-- Membership in an association list projects to
membership in its key list. -/
theorem mem_akeys_of_mem {α β : Type} {k : α} {v : β} :
    ∀ {l : List (α × β)}, (k, v) ∈ l → k ∈ akeys l := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons e l ih =>
    intro h
    cases e with
    | mk a b =>
      cases h with
      | head => exact List.mem_cons_self
      | tail _ h' => exact List.mem_cons_of_mem a (ih h')

/-- **Content congruence**: if two states' walks agree
at every key, their content listings agree. -/
theorem contentAt_congr_of_walks {s₁ s₂ : State}
    (hWF₁ : WellFormed s₁) (hWF₂ : WellFormed s₂) {snap : Nat}
    (h : ∀ k, visibleVersion s₁.status snap 0 (chainOf s₁ k)
              = visibleVersion s₂.status snap 0 (chainOf s₂ k)) :
    contentAt s₁ snap = contentAt s₂ snap := by
  apply pairwise_fst_eq_of_mem_eq (contentAt_pairwise hWF₁ snap)
    (contentAt_pairwise hWF₂ snap)
  intro kv
  obtain ⟨k, v⟩ := kv
  have hmem : ∀ (s : State), (k, v) ∈ contentAt s snap ↔
      k ∈ sortKeys (akeys s.content) ∧
        visibleVersion s.status snap 0 (chainOf s k) = some v := by
    intro s
    unfold contentAt
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨a, ha, hsome⟩
      cases hv : visibleVersion s.status snap 0 (chainOf s a) with
      | none => simp [hv] at hsome
      | some v' =>
        simp only [hv, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hsome
        obtain ⟨rfl, rfl⟩ := hsome
        exact ⟨ha, hv⟩
    · rintro ⟨hk, hv⟩
      exact ⟨k, hk, by simp [hv]⟩
  rw [hmem s₁, hmem s₂]
  have hv₁₂ : ∀ (sₐ s_b : State),
      visibleVersion sₐ.status snap 0 (chainOf sₐ k) = some v →
      k ∈ sortKeys (akeys s_b.content) →
      visibleVersion s_b.status snap 0 (chainOf s_b k) = some v →
      k ∈ sortKeys (akeys sₐ.content) := by
    intro sₐ s_b hvₐ _ hv_b
    have hne : chainOf sₐ k ≠ [] := by
      intro h0
      have hnone : visibleVersion sₐ.status snap 0 (chainOf sₐ k)
          = none := by
        rw [h0]
        rfl
      rw [hvₐ] at hnone
      cases hnone
    have hmem2 : (k, chainOf sₐ k) ∈ sₐ.content :=
      mem_of_chainOf_ne hne
    have hkak : k ∈ akeys sₐ.content := mem_akeys_of_mem hmem2
    exact mem_sortKeys.mpr hkak
  constructor
  · rintro ⟨hk₁, hv⟩
    have hv₂ : visibleVersion s₂.status snap 0 (chainOf s₂ k)
        = some v := by rw [← h k]; exact hv
    exact ⟨hv₁₂ s₂ s₁ hv₂ hk₁ hv, hv₂⟩
  · rintro ⟨hk₂, hv⟩
    have hv₁ : visibleVersion s₁.status snap 0 (chainOf s₁ k)
        = some v := by rw [h k]; exact hv
    exact ⟨hv₁₂ s₁ s₂ hv₁ hk₂ hv, hv₁⟩



/-! ### Loser facts at the prefix state -/

/-- A member of a list splits it there. -/
theorem mem_split {α : Type} {a : α} :
    ∀ {l : List α}, a ∈ l → ∃ pre post, l = pre ++ a :: post := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons x l ih =>
    intro h
    cases h with
    | head => exact ⟨[], l, rfl⟩
    | tail _ h' =>
      obtain ⟨pre, post, rfl⟩ := ih h'
      exact ⟨x :: pre, post, rfl⟩

/-- A run over an append, split at the append point
(from the tail side). -/
theorem runFrom_append_tail :
    ∀ (l₁ l₂ : List Label) (s₀ s₁ s : State),
      runFrom s₀ l₁ = some s₁ → runFrom s₀ (l₁ ++ l₂) = some s →
      runFrom s₁ l₂ = some s := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ s₀ s₁ s h₁ h
    have hss : s₀ = s₁ := Option.some.inj h₁
    subst hss
    exact h
  | cons l l₁ ih =>
    intro l₂ s₀ s₁ s h₁ h
    cases hnx : nextState s₀ l with
    | none =>
      simp only [runFrom, hnx] at h₁
      cases h₁
    | some s₂ =>
      simp only [runFrom, hnx] at h₁
      simp only [List.cons_append, runFrom, hnx] at h
      exact ih l₂ s₂ s₁ s h₁ h

/-- One step out of a run. -/
theorem runFrom_cons_step {s s' : State} {l : Label}
    {ls : List Label} (h : runFrom s (l :: ls) = some s') :
    ∃ s₁, nextState s l = some s₁ ∧ runFrom s₁ ls = some s' := by
  cases hnx : nextState s l with
  | none =>
    simp only [runFrom, hnx] at h
    cases h
  | some s₁ =>
    refine ⟨s₁, rfl, ?_⟩
    simp only [runFrom, hnx] at h
    exact h

/-- What membership in `losersOf` says: a prefix writer
with no Commit record among the prefix steps. -/
theorem loser_filter_facts {ls : List Label} {R : List LogRec}
    {T : TxId} (hT : T ∈ losersOf ls R) :
    T ∈ prefixWriters ls R
      ∧ hasCommit (prefixSteps ls R) T = false := by
  have h : T ∈ (prefixWriters ls R).filter
      (fun T => !hasCommit (prefixSteps ls R) T) := hT
  rw [List.mem_filter] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  cases hbc : hasCommit (prefixSteps ls R) T with
  | false => rfl
  | true => simp [hbc] at h2

/-- A loser's write step inside the prefix, with the
state just before it: the loser was active there, and
already burned. -/
theorem loser_decomp {ls : List Label} {R : List LogRec}
    {sR : State} (hsR : prefixState ls R = some sR)
    {T : TxId} (hT : T ∈ losersOf ls R) :
    ∃ pre post k s₁, prefixSteps ls R
        = pre ++ .applyWrite T k :: post
      ∧ runFrom initialState pre = some s₁
      ∧ statusOf s₁ T = .active ∧ T ∈ s₁.burned
      ∧ runFrom s₁ (.applyWrite T k :: post) = some sR := by
  have hfw : T ∈ (prefixSteps ls R).filterMap labelWriter := by
    have h1 := (loser_filter_facts hT).1
    unfold prefixWriters at h1
    exact List.mem_eraseDups.mp h1
  obtain ⟨l, hl, hlab⟩ := List.mem_filterMap.mp hfw
  have hrun : runFrom initialState (prefixSteps ls R)
      = some sR := hsR
  cases l with
  | applyWrite U k =>
    simp only [labelWriter, Option.some.injEq] at hlab
    obtain rfl : T = U := hlab.symm
    obtain ⟨pre, post, hsplit⟩ := mem_split hl
    rw [hsplit] at hrun
    obtain ⟨s₁, hs₁⟩ := runFrom_of_prefix pre initialState
      (.applyWrite T k :: post) sR hrun
    have htail : runFrom s₁ (.applyWrite T k :: post)
        = some sR :=
      runFrom_append_tail pre (.applyWrite T k :: post)
        initialState s₁ sR hs₁ hrun
    obtain ⟨s₂, hs₂, -⟩ := runFrom_cons_step htail
    have hact : statusOf s₁ T = .active :=
      applyWrite_some_active hs₂
    have hWF₁ : WellFormed s₁ := wellFormed_of_execution hs₁
    have his : isActive s₁ T = true := by
      simp [isActive, hact]
    have hreg : T ∈ s₁.registry := (hWF₁.registryActive T).mpr his
    have hburned : T ∈ s₁.burned :=
      hWF₁.burnedCoherence.registry T hreg
    exact ⟨pre, post, k, s₁, hsplit, hs₁, hact, hburned, htail⟩
  | _ => simp [labelWriter] at hlab

/-- A loser is a real (nonzero) transaction. -/
theorem loser_nonzero {ls : List Label} {R : List LogRec}
    {sR : State} (hsR : prefixState ls R = some sR)
    {T : TxId} (hT : T ∈ losersOf ls R) : T ≠ 0 := by
  obtain ⟨pre, post, k, s₁, -, hs₁, hact, -, -⟩ :=
    loser_decomp hsR hT
  have hWF₁ : WellFormed s₁ := wellFormed_of_execution hs₁
  intro h0
  subst h0
  exact hWF₁.zeroNotActive hact

/-- A loser is burned at the prefix state (it began
inside the prefix, and burned only grows). -/
theorem loser_burned {ls : List Label} {R : List LogRec}
    {sR : State} (hsR : prefixState ls R = some sR)
    {T : TxId} (hT : T ∈ losersOf ls R) : T ∈ sR.burned := by
  obtain ⟨pre, post, k, s₁, -, -, -, hb₁, htail⟩ :=
    loser_decomp hsR hT
  exact burned_mono_run _ _ _ hb₁ htail

/-- A loser has no Commit record in the prefix: its
prefix-state outcome is never `committed`. -/
theorem loser_not_committed {ls : List Label} {R : List LogRec}
    {sR : State} (hsR : prefixState ls R = some sR)
    {T : TxId} (hT : T ∈ losersOf ls R) :
    ∀ c, statusOf sR T ≠ .committed c := by
  intro c hc
  have hhc : hasCommit (prefixSteps ls R) T = false :=
    (loser_filter_facts hT).2
  have hrun : runFrom initialState (prefixSteps ls R)
      = some sR := hsR
  rcases statusOf_committed_back_run (prefixSteps ls R)
      initialState sR hrun hc with h0 | hmem
  · have hunk : statusOf initialState T = .unknown := rfl
    rw [hunk] at h0
    cases h0
  · have htrue : hasCommit (prefixSteps ls R) T = true := by
      rw [hasCommit, List.any_eq_true]
      exact ⟨.commit T, hmem, by simp [labelCommitter]⟩
    rw [htrue] at hhc
    cases hhc

/-- **Every loser is erasable** (`LoserOk`): nonzero,
and at the prefix state either still active or
mentioned nowhere. The unknown case is
`unknown_mention_commit`: a mentioned loser with a
dropped outcome was dropped by the committed arm, so
its Commit record lies in the prefix — contradicting
loserhood. -/
theorem loser_ok {ls : List Label} {R : List LogRec}
    {sR : State} (hsR : prefixState ls R = some sR)
    (hWF : WellFormed sR)
    {T : TxId} (hT : T ∈ losersOf ls R) : LoserOk sR T := by
  refine ⟨loser_nonzero hsR hT, ?_⟩
  cases hst : statusOf sR T with
  | active => exact Or.inl rfl
  | committed c =>
    exact absurd hst (loser_not_committed hsR hT c)
  | aborted =>
    refine Or.inr (fun hM => ?_)
    obtain ⟨k, v, hv, hmen⟩ := hM
    have hcc := (chain_aborted_conditions hWF hst k) v hv
    cases hmen with
    | inl hc => exact hcc.1 hc
    | inr hd =>
      exact hcc.2 (by rw [hd]; exact loser_nonzero hsR hT) hd
  | unknown =>
    refine Or.inr (fun hM => ?_)
    have hhc : hasCommit (prefixSteps ls R) T = false :=
      (loser_filter_facts hT).2
    have hrun : runFrom initialState (prefixSteps ls R)
        = some sR := hsR
    rcases unknown_mention_commit (loser_nonzero hsR hT)
        (prefixSteps ls R) initialState sR wellFormed_initial
        hrun hst hM with hcom | hmem | ⟨-, hMi⟩
    · obtain ⟨c, hc⟩ := hcom
      have hunk : statusOf initialState T = .unknown := rfl
      rw [hunk] at hc
      cases hc
    · have htrue : hasCommit (prefixSteps ls R) T = true := by
        rw [hasCommit, List.any_eq_true]
        exact ⟨.commit T, hmem, by simp [labelCommitter]⟩
      rw [htrue] at hhc
      cases hhc
    · obtain ⟨k, v, hv, -⟩ := hMi
      have hempty : chainOf initialState k = [] := rfl
      rw [hempty] at hv
      cases hv

/-- `eraseDups` output has no duplicates (by length
induction: `eraseDups_cons` filters before recursing). -/
theorem nodup_eraseDups_local (l : List TxId) :
    l.eraseDups.Nodup := by
  have key : ∀ (n : Nat) (l : List TxId), l.length ≤ n →
      l.eraseDups.Nodup := by
    intro n
    induction n with
    | zero =>
      intro l hl
      cases l with
      | nil =>
        rw [List.eraseDups_nil]
        exact List.Pairwise.nil
      | cons a l => simp at hl
    | succ n ih =>
      intro l hl
      cases l with
      | nil =>
        rw [List.eraseDups_nil]
        exact List.Pairwise.nil
      | cons a l =>
        rw [List.eraseDups_cons]
        refine List.Pairwise.cons ?_ (ih _ ?_)
        · intro x hx
          have hx2 : (x != a) = true :=
            (List.mem_filter.mp (List.mem_eraseDups.mp hx)).2
          intro hcon
          rw [← hcon] at hx2
          simp at hx2
        · have hfl : (l.filter (fun b => !b == a)).length
              ≤ l.length := List.length_filter_le _ _
          have hl2 : l.length ≤ n :=
            Nat.le_of_succ_le_succ hl
          exact Nat.le_trans hfl hl2
  exact key l.length l (Nat.le_refl _)

/-! ### The composition -/

/-- **Recovery = prefix-time committed content.** For a
linked execution, the recovered content of the durable
valid prefix equals the corrected RHS. Only the
execution and the link are needed: both sides are
computed from `ls` and `validPrefix d`. -/
theorem recovered_eq {ls : List Label} {s : State}
    {d : DurableState} (hExec : Execution ls s)
    (hLink : Linked ls d) :
    recoveredContent ls (validPrefix d)
      = committedContentOfPrefix' ls (validPrefix d) := by
  obtain ⟨sR, hsR, hExecR⟩ := prefixState_of_execution hExec hLink
  have hWF : WellFormed sR := wellFormed_of_execution hExecR
  have hcut : sR.commitSeq = commitCut (validPrefix d) :=
    prefixState_commitSeq hExec hLink sR hsR
  have hsR' : runFrom initialState (prefixSteps ls (validPrefix d))
      = some sR := hsR
  have hrec : recoverState ls (validPrefix d)
      = (losersOf ls (validPrefix d)).foldl
        (fun st T => abortEffect st T) sR := by
    simp only [recoverState, hsR']
  have hnd : (losersOf ls (validPrefix d)).Nodup := by
    unfold losersOf prefixWriters
    exact List.Pairwise.filter _ (nodup_eraseDups_local _)
  have hok : ∀ T ∈ losersOf ls (validPrefix d), LoserOk sR T :=
    fun T hT => loser_ok hsR hWF hT
  have hb : ∀ T ∈ losersOf ls (validPrefix d), T ∈ sR.burned :=
    fun T hT => loser_burned hsR hT
  obtain ⟨hWFrec, -⟩ := foldl_abortEffect_wf _ _ hWF hb
  have hcsrec : (recoverState ls (validPrefix d)).commitSeq
      = sR.commitSeq := by
    rw [hrec, commitSeq_foldl_abortEffect]
  have hwalks : ∀ k, visibleVersion
        ((losersOf ls (validPrefix d)).foldl
          (fun st T => abortEffect st T) sR).status
        sR.commitSeq 0
        (chainOf ((losersOf ls (validPrefix d)).foldl
          (fun st T => abortEffect st T) sR) k)
      = visibleVersion sR.status sR.commitSeq 0 (chainOf sR k) :=
    fun k => fold_erasure_walks _ _ hWF hnd hok hb k
  have hcontent : contentAt (recoverState ls (validPrefix d))
        (recoverState ls (validPrefix d)).commitSeq
      = contentAt sR sR.commitSeq := by
    rw [hrec, commitSeq_foldl_abortEffect]
    exact contentAt_congr_of_walks hWFrec hWF hwalks
  unfold recoveredContent
  rw [hcontent, hcut]
  simp only [committedContentOfPrefix', hsR]

/-- **Theorem P2-det, corrected form (OD-P8/R2) —
proved.** The recovered content of the full durable
valid prefix equals the prefix-time committed content:
the writes of exactly the transactions with a Commit
record in the prefix. -/
theorem p2Det_corrected : P2DetStatement' := by
  intro ls s dls d hExec _ _ hLink _
  exact recovered_eq hExec hLink

/-! ### The falsification witnesses, re-run

The two kernel-checked counterexamples of
`Proofs/Recovery.lean`, and its no-drop control, against
the corrected RHS: all three now AGREE. The phantom is
excluded exactly where the repair said it would be —
the dropped post-prefix committer (creator arm) and the
dropped post-prefix deleter (deleter arm) no longer
contribute, because the prefix-time status table never
saw their commits. -/

/-- Creator arm: agreement under the corrected RHS. -/
theorem cex_agrees' :
    recoveredContent Recovery.cexLs Recovery.cexR
      = committedContentOfPrefix' Recovery.cexLs Recovery.cexR := by
  decide

/-- Deleter arm: agreement under the corrected RHS. -/
theorem del_agrees' :
    recoveredContent Recovery.delLs Recovery.delR
      = committedContentOfPrefix' Recovery.delLs Recovery.delR := by
  decide

/-- No-drop control: agreement, as before. -/
theorem nd_agrees' :
    recoveredContent Recovery.ndLs Recovery.cexR
      = committedContentOfPrefix' Recovery.ndLs Recovery.cexR := by
  decide


end RecoveryEq
