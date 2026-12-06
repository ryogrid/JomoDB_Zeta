/-
  NoLoss — the no-loss corollary, corrected form
  (PROOF-PLAN.md §4.3, §6.2.7; TODO-PROOF.md S4.6c).

  The target is `P2.NoLossStatement'` (stated in
  `Proofs/P2Corrected.lean` under OD-P8/R2): every
  key/value of the committed content at the last
  completed checkpoint of the valid prefix — read
  against the **prefix-time** status table — survives
  in the recovered content, unless superseded by a
  later transaction also committed in the prefix. The
  original `P2.NoLossStatement` was falsified by the
  S4.6a witness (`Recovery.noLoss_falsified`: the
  final-state reading counted the dropped post-prefix
  committer's phantom write in the checkpoint content,
  and the supersession escape could not fire); it stays
  frozen in `Proofs/P2Statement.lean` as the
  falsification record and is not touched here.

  ## Derivation route

  The corollary follows from the corrected headline
  `RecoveryEq.p2Det_corrected` plus one visibility fact
  about a *single* state read at two snapshot cuts.
  The three corrected readings — `checkpointContent'`,
  `committedContentOfPrefix'`, `SupersededInPrefix'` —
  all read the same prefix-time state `prefixState ls R`
  (at `checkpointCut R`, at `commitCut R`, and in the
  supersession predicate respectively), so once the
  prefix state is known to exist
  (`RecoveryEq.prefixState_of_execution`) there is no
  definitional mismatch to bridge: the readings unfold
  at `prefixState ls R = some sR`, the headline turns
  the recovered content into the committed content at
  the higher cut, and what remains is the two-cut lemma
  below. The only bridge lemmas needed are therefore
  the unfolding of the corrected readings at the
  prefix state, the cut order
  `checkpointCut R ≤ commitCut R`, and a membership
  characterisation of `contentAt`.

  **Two-cut lemma** (`walk_supersede`). Fix a status
  table and cuts `lo ≤ hi`. If the §3.2 walk for a
  bystander (self `0`) over a chain returns value `v`
  at `lo` but not at `hi`, then the difference is
  explained inside the window `(lo, hi]`: either some
  version of the chain was created by a transaction
  committed with csn in `(lo, hi]` (at `lo` the walk
  skipped it, at `hi` it stops the walk — the first
  disjunct of `SupersededInPrefix`), or the version
  visible at `lo` carries a delete mark by a
  transaction committed with csn in `(lo, hi]` (the
  mark did not apply at `lo` and applies at `hi` — the
  second disjunct). The reason no other explanation is
  possible: creator visibility and deleter application
  are monotone in the snapshot, and a test can only
  flip between `lo` and `hi` by passing a commit csn
  strictly inside the window (`unknown` counts at 0,
  hence at both cuts; active/aborted count at neither).
-/

import Proofs.RecoveryEq

namespace NoLoss

open Model Durable P2

/-! ### The cut order -/

/-- Commits counted up to an index are among the
prefix's commits. -/
theorem commitCountUpTo_le (R : List LogRec) (E : Nat) :
    commitCountUpTo R E ≤ commitCount R := by
  unfold commitCountUpTo commitCount
  exact List.Sublist.length_le
    (List.Sublist.filter _ (List.take_sublist _ _))

/-- The checkpoint cut never exceeds the commit cut:
the transactions committed at or before the last
completed checkpoint are a sub-family of the
prefix-committed ones. -/
theorem checkpointCut_le_commitCut (R : List LogRec) :
    checkpointCut R ≤ commitCut R := by
  unfold checkpointCut commitCut
  cases h : lastEndIdx R with
  | none => exact Nat.zero_le _
  | some E => exact commitCountUpTo_le R E

/-! ### Membership in a content reading -/

/-- Membership in `contentAt` is the §3.2 walk, key by
key: `(k, v)` is in the content of `σ` at `snap` iff
the walk over `k`'s chain returns `v` (and `k` is a
key of the state at all). -/
theorem mem_contentAt {σ : State} {snap : Nat}
    {k : Key} {v : Value} :
    (k, v) ∈ contentAt σ snap ↔
      visibleVersion σ.status snap 0 (chainOf σ k) = some v
        ∧ k ∈ akeys σ.content := by
  unfold contentAt
  constructor
  · intro h
    rw [List.mem_filterMap] at h
    obtain ⟨a, ha, hfa⟩ := h
    cases hv : visibleVersion σ.status snap 0 (chainOf σ a) with
    | none => simp [hv] at hfa
    | some w =>
      simp only [hv, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hfa
      obtain ⟨rfl, rfl⟩ := hfa
      exact ⟨hv, RecoveryEq.mem_sortKeys.mp ha⟩
  · rintro ⟨hw, hk⟩
    rw [List.mem_filterMap]
    exact ⟨k, RecoveryEq.mem_sortKeys.mpr hk,
      by rw [hw, Option.map_some]⟩

/-! ### Snapshot monotonicity and the flip window

A visibility test (`creatorCommittedLE`,
`deleterApplies`, and the creator test at self `0`)
is monotone in the snapshot; and when such a test is
false at `lo` and true at `hi`, the only possible
reason is a commit csn strictly inside `(lo, hi]`. -/

theorem creatorCommittedLE_mono {status : List (TxId × TxStatus)}
    {lo hi : Nat} (hle : lo ≤ hi) {x : TxId}
    (h : creatorCommittedLE status lo x = true) :
    creatorCommittedLE status hi x = true := by
  unfold creatorCommittedLE at h ⊢
  cases hst : statusOfL status x with
  | unknown => rfl
  | committed c =>
    rw [hst] at h
    show decide (c ≤ hi) = true
    rw [decide_eq_true_eq]
    exact Nat.le_trans (of_decide_eq_true h) hle
  | active => rw [hst] at h; exact Bool.noConfusion h
  | aborted => rw [hst] at h; exact Bool.noConfusion h

theorem creatorVisible_mono {status : List (TxId × TxStatus)}
    {lo hi : Nat} (hle : lo ≤ hi) {x : TxId}
    (h : creatorVisible status lo 0 x = true) :
    creatorVisible status hi 0 x = true := by
  rw [creatorVisible_eq] at h ⊢
  cases hd : decide (x = 0) with
  | true => rfl
  | false =>
    rw [hd, Bool.false_or] at h
    exact creatorCommittedLE_mono hle h

/-- The creator test at self `0` flips from false at
`lo` to true at `hi` only through a commit inside the
window: the creator is neither the reader (`0` passes
at both cuts) nor `unknown` (committed at 0, passes at
both), so it is committed, its csn is above `lo`, and
at most `hi`. -/
theorem creatorVisible_false_true
    {status : List (TxId × TxStatus)} {lo hi : Nat}
    {x : TxId}
    (hlo : creatorVisible status lo 0 x = false)
    (hhi : creatorVisible status hi 0 x = true) :
    ∃ c, statusOfL status x = .committed c
      ∧ lo < c ∧ c ≤ hi := by
  rw [creatorVisible_eq] at hlo hhi
  have hx : decide (x = 0) = false := by
    cases hd : decide (x = 0) with
    | false => rfl
    | true => rw [hd] at hlo; exact Bool.noConfusion hlo
  rw [hx, Bool.false_or] at hlo hhi
  unfold creatorCommittedLE at hlo hhi
  cases hst : statusOfL status x with
  | unknown => rw [hst] at hlo; exact Bool.noConfusion hlo
  | committed c =>
    rw [hst] at hlo hhi
    exact ⟨c, rfl, Nat.lt_of_not_ge (of_decide_eq_false hlo),
      of_decide_eq_true hhi⟩
  | active => rw [hst] at hhi; exact Bool.noConfusion hhi
  | aborted => rw [hst] at hhi; exact Bool.noConfusion hhi

/-- The deleter test flips from false at `lo` to true
at `hi` only through a commit inside the window (an
`unknown` deleter applies at both cuts; an active or
aborted one at neither). -/
theorem deleterApplies_false_true
    {status : List (TxId × TxStatus)} {lo hi : Nat}
    {d : TxId}
    (hlo : deleterApplies status lo d = false)
    (hhi : deleterApplies status hi d = true) :
    ∃ c, statusOfL status d = .committed c
      ∧ lo < c ∧ c ≤ hi := by
  unfold deleterApplies at hlo hhi
  cases hst : statusOfL status d with
  | unknown => rw [hst] at hlo; exact Bool.noConfusion hlo
  | committed c =>
    rw [hst] at hlo hhi
    exact ⟨c, rfl, Nat.lt_of_not_ge (of_decide_eq_false hlo),
      of_decide_eq_true hhi⟩
  | active => rw [hst] at hhi; exact Bool.noConfusion hhi
  | aborted => rw [hst] at hhi; exact Bool.noConfusion hhi

/-! ### The two-cut walk lemma -/

/-- **Two-cut walk lemma.** If the bystander walk over
`ch` returns `v` at cut `lo` but not at cut `hi ≥ lo`,
the change is explained inside `(lo, hi]`: some
version of the chain has a creator committed in the
window, or the version visible at `lo` has a deleter
committed in the window. (The conclusions are the two
disjuncts of `P2.SupersededInPrefix`, over
`statusOfL`.) -/
theorem walk_supersede {status : List (TxId × TxStatus)}
    {lo hi : Nat} (hle : lo ≤ hi) :
    ∀ (ch : List Version) (v : Value),
      visibleVersion status lo 0 ch = some v →
      visibleVersion status hi 0 ch ≠ some v →
      (∃ ver ∈ ch, ∃ c,
        statusOfL status ver.creator = .committed c
          ∧ lo < c ∧ c ≤ hi)
      ∨ (∃ ver, visibleVersionV status lo 0 ch = some ver
          ∧ ver.deleter ≠ 0
          ∧ ∃ c, statusOfL status ver.deleter = .committed c
            ∧ lo < c ∧ c ≤ hi) := by
  intro ch
  induction ch with
  | nil =>
    intro v hlo
    simp only [visibleVersion] at hlo
    cases hlo
  | cons u rest ih =>
    intro v hlo hhi
    have hnsd : ¬ (u.deleter ≠ 0 ∧ u.deleter = 0) :=
      fun h => h.1 h.2
    by_cases hcv : creatorVisible status lo 0 u.creator = true
    · -- The `lo` walk stops at the head `u`.
      have hcvhi : creatorVisible status hi 0 u.creator = true :=
        creatorVisible_mono hle hcv
      have hstop : visibleVersion status lo 0 (u :: rest) =
          if u.deleter = 0 then some u.value
          else if deleterApplies status lo u.deleter then none
          else some u.value := by
        simp only [visibleVersion]
        rw [if_neg hnsd, if_pos hcv]
      have hstopV : visibleVersionV status lo 0 (u :: rest) =
          if u.deleter = 0 then some u
          else if deleterApplies status lo u.deleter then none
          else some u := by
        simp only [visibleVersionV]
        rw [if_neg hnsd, if_pos hcv]
      have hstopHi : visibleVersion status hi 0 (u :: rest) =
          if u.deleter = 0 then some u.value
          else if deleterApplies status hi u.deleter then none
          else some u.value := by
        simp only [visibleVersion]
        rw [if_neg hnsd, if_pos hcvhi]
      rw [hstop] at hlo
      by_cases hd0 : u.deleter = 0
      · -- No mark: the `hi` walk stops at `u` too, with
        -- the same value — contradicting `hhi`.
        rw [if_pos hd0] at hlo
        exfalso
        apply hhi
        rw [hstopHi, if_pos hd0]
        exact hlo
      · rw [if_neg hd0] at hlo hstopV
        by_cases hda : deleterApplies status lo u.deleter = true
        · -- The mark applied already at `lo`: the `lo`
          -- walk was absent, contradicting `hlo`.
          rw [if_pos hda] at hlo
          cases hlo
        · have hdaF : deleterApplies status lo u.deleter
              = false := by
            cases hb : deleterApplies status lo u.deleter with
            | false => rfl
            | true => exact absurd hb hda
          rw [if_neg hda] at hlo hstopV
          by_cases hdaHi :
              deleterApplies status hi u.deleter = true
          · -- The mark flips inside the window: the
            -- second disjunct, at the head itself.
            obtain ⟨c, hc, h1, h2⟩ :=
              deleterApplies_false_true hdaF hdaHi
            exact Or.inr ⟨u, hstopV, hd0, c, hc, h1, h2⟩
          · -- The mark applies at neither cut: the `hi`
            -- walk also returns `u`'s value.
            exfalso
            apply hhi
            rw [hstopHi, if_neg hd0, if_neg hdaHi]
            exact hlo
    · -- The `lo` walk skips the head `u`.
      have hcvF : creatorVisible status lo 0 u.creator
          = false := by
        cases hb : creatorVisible status lo 0 u.creator with
        | false => rfl
        | true => exact absurd hb hcv
      have hskip : visibleVersion status lo 0 (u :: rest)
          = visibleVersion status lo 0 rest := by
        simp only [visibleVersion]
        rw [if_neg hnsd, if_neg hcv]
      have hskipV : visibleVersionV status lo 0 (u :: rest)
          = visibleVersionV status lo 0 rest := by
        simp only [visibleVersionV]
        rw [if_neg hnsd, if_neg hcv]
      rw [hskip] at hlo
      by_cases hcvhi : creatorVisible status hi 0 u.creator
          = true
      · -- The head's creator flips inside the window:
        -- the first disjunct, at the head itself.
        obtain ⟨c, hc, h1, h2⟩ :=
          creatorVisible_false_true hcvF hcvhi
        exact Or.inl ⟨u, List.mem_cons_self, c, hc, h1, h2⟩
      · have hskipHi : visibleVersion status hi 0 (u :: rest)
            = visibleVersion status hi 0 rest := by
          simp only [visibleVersion]
          rw [if_neg hnsd, if_neg hcvhi]
        rw [hskipHi] at hhi
        rcases ih v hlo hhi with
          ⟨ver, hver, c, hc, h1, h2⟩ |
          ⟨ver, hver, hd, c, hc, h1, h2⟩
        · exact Or.inl ⟨ver, List.mem_cons_of_mem u hver,
            c, hc, h1, h2⟩
        · exact Or.inr ⟨ver, hskipV ▸ hver, hd, c, hc, h1, h2⟩

/-! ### The corollary -/

/-- **No-loss corollary, corrected form (OD-P8/R2) —
proved.** Every key/value of the committed content at
the last completed checkpoint of the valid prefix,
read against the prefix-time status table, survives
in the recovered content, unless superseded by a
later transaction also committed in the valid prefix:
no checkpoint-committed work is lost. From
`RecoveryEq.p2Det_corrected` (the recovered content
*is* the prefix-time committed content) and the
two-cut walk lemma applied to the prefix state at the
checkpoint and commit cuts. -/
theorem noLoss_corrected : NoLossStatement' := by
  intro ls s dls d hex hdex hok hlink hF k v hmem
  have hdet : recoveredContent ls (validPrefix d)
      = committedContentOfPrefix' ls (validPrefix d) :=
    RecoveryEq.p2Det_corrected ls s dls d hex hdex hok
      hlink hF
  obtain ⟨sR, hsR, -⟩ :=
    RecoveryEq.prefixState_of_execution hex hlink
  by_cases hcom :
      (k, v) ∈ committedContentOfPrefix' ls (validPrefix d)
  · exact Or.inl (hdet ▸ hcom)
  · refine Or.inr ⟨hcom, ?_⟩
    have hck : (k, v) ∈ contentAt sR
        (checkpointCut (validPrefix d)) := by
      have h := hmem
      simp only [checkpointContent', hsR] at h
      exact h
    have hcm : (k, v) ∉ contentAt sR
        (commitCut (validPrefix d)) := by
      intro h
      apply hcom
      simp only [committedContentOfPrefix', hsR]
      exact h
    obtain ⟨hloV, hkak⟩ := mem_contentAt.mp hck
    have hhiV : visibleVersion sR.status
          (commitCut (validPrefix d)) 0 (chainOf sR k)
        ≠ some v := by
      intro hh
      exact hcm (mem_contentAt.mpr ⟨hh, hkak⟩)
    have hsup := walk_supersede
      (checkpointCut_le_commitCut (validPrefix d))
      (chainOf sR k) v hloV hhiV
    show SupersededInPrefix' ls (validPrefix d)
      (checkpointCut (validPrefix d))
      (commitCut (validPrefix d)) k
    simp only [SupersededInPrefix', hsR]
    rcases hsup with ⟨ver, hver, c, hc, h1, h2⟩ |
      ⟨ver, hver, hd, c, hc, h1, h2⟩
    · exact Or.inl ⟨ver, hver, c, hc, h1, h2⟩
    · exact Or.inr ⟨ver, hver, hd, c, hc, h1, h2⟩

end NoLoss
