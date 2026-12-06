/-
  FailureChar — the failure characterisation of `open`
  (PROOF-PLAN.md §6.2 item 8, §4.1; TODO-PROOF.md S4.7).

  §6.2 item 8 asks: model `open` fails on a durable state
  `d` **iff** event F (§4.1) — both meta copies invalid
  *and* a segment needed for the reconstruction scan
  missing, in that conjunction form. The §6.5 ladder:
  rung 1 loads the selected valid meta copy; rung 2, with
  both copies invalid, reconstructs from the retained log
  (from its last EndCheckpoint, or by the empty-snapshot
  scan when there is none — the no-EndCheckpoint case is
  *not* a failure); rung 3 is `Error::Corrupt`, i.e. F.

  ## How "open fails" is formalised here

  There is no `open` *function* in the tree: S0.6/S0.7
  carry the durable-state vocabulary (`selectedMeta`, and
  `openFails`/`FailureEventF` in `P2Statement`), and S4.1
  carries the open *steps* over the extended writer state
  (`WLabel.openRung1`, `WLabel.openRung2`, and
  `WLabel.republishRung2`, the rung-2 republish). So the
  characterisation is proved at both levels and the two
  are tied together:

  - At the durable-state level, `LadderSucceeds d` is the
    ladder's own reading (rung 1 available, or rung 2
    available), and `ladderSucceeds_iff` states
    `LadderSucceeds d ↔ ¬ FailureEventF d` for every
    `d : DurableState`, unconditionally.
  - At the step level, `OpenBegins w` says an open step
    (rung 1 or rung 2) is enabled at `w : WState`, and
    `OpenFailsW w := ¬ OpenBegins w` is "open fails":
    the ladder cannot begin. `republishRung2` is *not*
    an entry point — it is rung 2's second half (its own
    guard omits the log-presence condition), so failure
    is stated over the two entry steps.

  ## The one side condition, and why it is honest

  The rung-2 and republish steps carry a
  no-publish-in-flight guard (a mid-publish copy is
  volatile state; `open` is attempted after a crash has
  resolved it). At the bare step level the direction
  `¬ F → open begins` therefore needs
  `isPublishing = false` for both copies — and the
  hypothesis cannot be dropped: `pubWitness` below is a
  kernel-checked state with a nonempty retained log and
  no valid meta copy (so `¬ F`) at which *no* open step
  is enabled, because copy A is mid-publish. The
  condition is exactly "the state is at an open-attempt
  point": `isPublishing_of_crash` discharges it for the
  successor of any crash step from shallow copies
  (shallowness is an F8 component), since a crash
  resolves every in-flight publish. The other direction,
  `F → open fails`, is unconditional
  (`open_fails_of_F`).

  Under the writer invariant the question is moot —
  F8's `validMeta` gives rung 1 at every reachable
  state (`open_begins_of_F8`) — which is why F's
  unreachability is S5.1's corollary; this item
  characterises the ladder on *arbitrary* durable
  states, reachable or not.
-/

import Proofs.DurableInv
import Proofs.P2Statement

namespace FailureChar

open Model Durable P2

/-! ### Boolean conversions -/

theorem isNone_iff_eq_none {α : Type _} (o : Option α) :
    o.isNone = true ↔ o = none := by
  cases o <;> simp

theorem isEmpty_iff {α : Type _} (l : List α) :
    l.isEmpty = true ↔ l = [] := by
  cases l with
  | nil =>
    constructor
    · intro _
      rfl
    · intro _
      rfl
  | cons a l =>
    constructor
    · intro h
      have hf : (a :: l).isEmpty = false := rfl
      rw [hf] at h
      cases h
    · intro h
      cases h

theorem eq_false_of_not_eq_true {b : Bool} (h : (!b) = true) :
    b = false := by
  cases b with
  | false => rfl
  | true => simp at h

theorem not_eq_true_iff {b : Bool} : (!b) = true ↔ b = false :=
  ⟨eq_false_of_not_eq_true, fun h => by simp [h]⟩

theorem and5_eq_true {a b c d e : Bool} :
    (a && b && c && d && e) = true ↔
      a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp

theorem isEmpty_eq_false_of_ne {α : Type _} (l : List α)
    (h : l ≠ []) : l.isEmpty = false := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => rfl

/-! ### Event F and meta selection, unfolded -/

/-- **Event F, unfolded** (§4.1's conjunction form):
both meta copies invalid and no retained segment. -/
theorem failureEventF_iff (d : DurableState) :
    FailureEventF d ↔
      intactMeta d.metaA = none ∧ intactMeta d.metaB = none ∧
        d.segs = [] := by
  unfold FailureEventF openFails
  rw [Bool.and_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hA, hB⟩, hs⟩
    exact ⟨(isNone_iff_eq_none _).1 hA, (isNone_iff_eq_none _).1 hB,
      (isEmpty_iff _).1 hs⟩
  · rintro ⟨hA, hB, hs⟩
    exact ⟨⟨(isNone_iff_eq_none _).2 hA, (isNone_iff_eq_none _).2 hB⟩,
      (isEmpty_iff _).2 hs⟩

/-- Meta selection fails exactly when both copies are
invalid. -/
theorem selectedMeta_eq_none_iff (d : DurableState) :
    selectedMeta d = none ↔
      intactMeta d.metaA = none ∧ intactMeta d.metaB = none := by
  constructor
  · intro h
    cases hA : intactMeta d.metaA with
    | none =>
      cases hB : intactMeta d.metaB with
      | none => exact ⟨rfl, rfl⟩
      | some b => simp [selectedMeta, hA, hB] at h
    | some a =>
      cases hB : intactMeta d.metaB with
      | none => simp [selectedMeta, hA, hB] at h
      | some b =>
        by_cases hg : a.gen ≥ b.gen <;>
          simp [selectedMeta, hA, hB, hg] at h
  · rintro ⟨hA, hB⟩
    simp [selectedMeta, hA, hB]

/-- The same for the copy index selection picks. -/
theorem selCopy_eq_none_iff (d : DurableState) :
    DurableInv.selCopy d = none ↔
      intactMeta d.metaA = none ∧ intactMeta d.metaB = none := by
  constructor
  · intro h
    cases hA : intactMeta d.metaA with
    | none =>
      cases hB : intactMeta d.metaB with
      | none => exact ⟨rfl, rfl⟩
      | some b => simp [DurableInv.selCopy, hA, hB] at h
    | some a =>
      cases hB : intactMeta d.metaB with
      | none => simp [DurableInv.selCopy, hA, hB] at h
      | some b =>
        by_cases hg : a.gen ≥ b.gen <;>
          simp [DurableInv.selCopy, hA, hB, hg] at h
  · rintro ⟨hA, hB⟩
    simp [DurableInv.selCopy, hA, hB]

/-- Copy selection succeeds iff meta selection does. -/
theorem selCopy_isSome_iff (d : DurableState) :
    (DurableInv.selCopy d).isSome ↔ (selectedMeta d).isSome := by
  constructor
  · intro h
    cases hs : selectedMeta d with
    | some m => simp
    | none =>
      exfalso
      have hsc : DurableInv.selCopy d = none :=
        (selCopy_eq_none_iff d).2 ((selectedMeta_eq_none_iff d).1 hs)
      rw [hsc] at h
      simp at h
  · intro h
    cases hs : DurableInv.selCopy d with
    | some c => simp
    | none =>
      exfalso
      have hsm : selectedMeta d = none :=
        (selectedMeta_eq_none_iff d).2 ((selCopy_eq_none_iff d).1 hs)
      rw [hsm] at h
      simp at h

/-! ### The ladder at the durable-state level -/

/-- Rung 2 of the §6.5 ladder is available: both meta
copies invalid, but at least one retained segment for
the reconstruction scan to read. (The scan needs no
EndCheckpoint — the empty-snapshot worst case is still
rung 2.) -/
def Rung2Available (d : DurableState) : Prop :=
  intactMeta d.metaA = none ∧ intactMeta d.metaB = none ∧
    d.segs.isEmpty = false

/-- The §6.5 ladder succeeds on `d`: rung 1 (a valid
meta copy loads) or rung 2 (reconstruction from the
retained log). -/
def LadderSucceeds (d : DurableState) : Prop :=
  (selectedMeta d).isSome ∨ Rung2Available d

/-- **The ladder succeeds iff F does not hold** — the
§6.2 item 8 characterisation at the durable-state
level, for every durable state, unconditionally. -/
theorem ladderSucceeds_iff (d : DurableState) :
    LadderSucceeds d ↔ ¬ FailureEventF d := by
  constructor
  · intro h hF
    have hF' := (failureEventF_iff d).1 hF
    cases h with
    | inl hs =>
      have hsel : selectedMeta d = none :=
        (selectedMeta_eq_none_iff d).2 ⟨hF'.1, hF'.2.1⟩
      rw [hsel] at hs
      simp at hs
    | inr h2 =>
      have hcontra : d.segs.isEmpty = false := h2.2.2
      rw [hF'.2.2] at hcontra
      simp at hcontra
  · intro h
    cases hA : intactMeta d.metaA with
    | some a =>
      left
      cases hB : intactMeta d.metaB with
      | none => simp [selectedMeta, hA, hB]
      | some b =>
        by_cases hg : a.gen ≥ b.gen <;>
          simp [selectedMeta, hA, hB, hg]
    | none =>
      cases hB : intactMeta d.metaB with
      | some b =>
        left
        simp [selectedMeta, hA, hB]
      | none =>
        right
        have hne : d.segs ≠ [] := by
          intro hs
          exact h ((failureEventF_iff d).2 ⟨hA, hB, hs⟩)
        exact ⟨hA, hB, isEmpty_eq_false_of_ne _ hne⟩

/-! ### The open steps at the extended-model level -/

/-- The rung-2 guard of `wnext`, as a boolean. -/
def rung2Guard (w : DurableInv.WState) : Bool :=
  (intactMeta w.d.metaA).isNone && (intactMeta w.d.metaB).isNone &&
    !w.d.segs.isEmpty && !isPublishing w.d.metaA &&
    !isPublishing w.d.metaB

theorem wnext_openRung2 (w : DurableInv.WState) :
    DurableInv.wnext w .openRung2 =
      if rung2Guard w then some w else none := rfl

theorem rung2Guard_eq_true (w : DurableInv.WState) :
    rung2Guard w = true ↔
      intactMeta w.d.metaA = none ∧ intactMeta w.d.metaB = none ∧
        w.d.segs.isEmpty = false ∧
        isPublishing w.d.metaA = false ∧
        isPublishing w.d.metaB = false := by
  unfold rung2Guard
  rw [and5_eq_true]
  constructor
  · rintro ⟨hA, hB, hs, hpA, hpB⟩
    exact ⟨(isNone_iff_eq_none _).1 hA, (isNone_iff_eq_none _).1 hB,
      not_eq_true_iff.1 hs, not_eq_true_iff.1 hpA,
      not_eq_true_iff.1 hpB⟩
  · rintro ⟨hA, hB, hs, hpA, hpB⟩
    exact ⟨(isNone_iff_eq_none _).2 hA, (isNone_iff_eq_none _).2 hB,
      not_eq_true_iff.2 hs, not_eq_true_iff.2 hpA,
      not_eq_true_iff.2 hpB⟩

/-- An open step — rung 1 or rung 2 — is enabled at `w`:
`open` begins. (`republishRung2` is rung 2's second
half, not an entry point; see the header.) -/
def OpenBegins (w : DurableInv.WState) : Prop :=
  (∃ w', DurableInv.wnext w .openRung1 = some w') ∨
    (∃ w', DurableInv.wnext w .openRung2 = some w')

/-- `open` fails at `w` (rung 3): no open step is
enabled — the ladder cannot begin. -/
def OpenFailsW (w : DurableInv.WState) : Prop :=
  ¬ OpenBegins w

/-- Rung 1 is enabled iff copy selection succeeds: the
selected meta loads, and recovery starts from it. -/
theorem openRung1_enabled (w : DurableInv.WState) :
    (∃ w', DurableInv.wnext w .openRung1 = some w') ↔
      (DurableInv.selCopy w.d).isSome := by
  constructor
  · intro h
    obtain ⟨w', hw⟩ := h
    cases hsc : DurableInv.selCopy w.d with
    | none =>
      exfalso
      have hwn : DurableInv.wnext w .openRung1 = none := by
        simp [DurableInv.wnext, hsc]
      rw [hwn] at hw
      cases hw
    | some c => simp
  · intro h
    cases hsc : DurableInv.selCopy w.d with
    | none =>
      rw [hsc] at h
      simp at h
    | some c =>
      exact ⟨{ w with loadedFrom := some c }, by
        simp [DurableInv.wnext, hsc]⟩

/-- Rung 2 is enabled iff its guard holds. -/
theorem openRung2_enabled (w : DurableInv.WState) :
    (∃ w', DurableInv.wnext w .openRung2 = some w') ↔
      rung2Guard w = true := by
  constructor
  · intro h
    obtain ⟨w', hw⟩ := h
    rw [wnext_openRung2] at hw
    by_cases hg : rung2Guard w = true
    · exact hg
    · exfalso
      have hgf : rung2Guard w = false := Bool.eq_false_of_ne_true hg
      rw [hgf] at hw
      simp at hw
  · intro hg
    exact ⟨w, by rw [wnext_openRung2]; exact ite_eq_left hg⟩

/-- **F → open fails** (the `←` direction of §6.2
item 8 at the step level), unconditionally: with both
copies invalid there is no meta to load (rung 1), and
with no retained segment there is nothing to
reconstruct from (rung 2). -/
theorem open_fails_of_F (w : DurableInv.WState) :
    FailureEventF w.d → OpenFailsW w := by
  intro hF hbeg
  have hF' := (failureEventF_iff w.d).1 hF
  cases hbeg with
  | inl h1 =>
    have hsc : (DurableInv.selCopy w.d).isSome :=
      (openRung1_enabled w).1 h1
    have hnone : DurableInv.selCopy w.d = none :=
      (selCopy_eq_none_iff w.d).2 ⟨hF'.1, hF'.2.1⟩
    rw [hnone] at hsc
    simp at hsc
  | inr h2 =>
    have hg : rung2Guard w = true := (openRung2_enabled w).1 h2
    have hcontra : w.d.segs.isEmpty = false :=
      ((rung2Guard_eq_true w).1 hg).2.2.1
    rw [hF'.2.2] at hcontra
    simp at hcontra

/-- **¬ F → open begins** (the `→` direction), under
the no-publish-in-flight condition of the header: a
valid copy gives rung 1; otherwise the retained log
gives rung 2. -/
theorem open_begins_of_not_F (w : DurableInv.WState)
    (hA : isPublishing w.d.metaA = false)
    (hB : isPublishing w.d.metaB = false)
    (hF : ¬ FailureEventF w.d) : OpenBegins w := by
  cases hA' : intactMeta w.d.metaA with
  | some a =>
    left
    apply (openRung1_enabled w).2
    cases hB' : intactMeta w.d.metaB with
    | none => simp [DurableInv.selCopy, hA', hB']
    | some b =>
      by_cases hg : a.gen ≥ b.gen <;>
        simp [DurableInv.selCopy, hA', hB', hg]
  | none =>
    cases hB' : intactMeta w.d.metaB with
    | some b =>
      left
      apply (openRung1_enabled w).2
      simp [DurableInv.selCopy, hA', hB']
    | none =>
      right
      apply (openRung2_enabled w).2
      apply (rung2Guard_eq_true w).2
      have hne : w.d.segs ≠ [] := by
        intro hs
        exact hF ((failureEventF_iff w.d).2 ⟨hA', hB', hs⟩)
      exact ⟨hA', hB', isEmpty_eq_false_of_ne _ hne, hA, hB⟩

/-- **Failure characterisation** (§6.2 item 8) at the
step level: at any state with no publish in flight —
in particular at any post-crash state, by
`isPublishing_of_crash` — `open` fails iff event F. -/
theorem open_fails_iff (w : DurableInv.WState)
    (hA : isPublishing w.d.metaA = false)
    (hB : isPublishing w.d.metaB = false) :
    OpenFailsW w ↔ FailureEventF w.d := by
  constructor
  · intro hf
    cases hF : openFails w.d with
    | true =>
      show openFails w.d = true
      exact hF
    | false =>
      exfalso
      apply hf
      apply open_begins_of_not_F w hA hB
      intro hF'
      have hF'' : openFails w.d = true := hF'
      rw [hF] at hF''
      cases hF''
  · exact open_fails_of_F w

/-- The two levels agree: under the same condition, an
open step is enabled iff the durable-state ladder
succeeds. -/
theorem open_begins_iff_ladder (w : DurableInv.WState)
    (hA : isPublishing w.d.metaA = false)
    (hB : isPublishing w.d.metaB = false) :
    OpenBegins w ↔ LadderSucceeds w.d := by
  constructor
  · intro h
    cases h with
    | inl h1 =>
      left
      exact (selCopy_isSome_iff w.d).1 ((openRung1_enabled w).1 h1)
    | inr h2 =>
      right
      have hg := (rung2Guard_eq_true w).1
        ((openRung2_enabled w).1 h2)
      exact ⟨hg.1, hg.2.1, hg.2.2.1⟩
  · intro h
    cases h with
    | inl hs =>
      left
      exact (openRung1_enabled w).2 ((selCopy_isSome_iff w.d).2 hs)
    | inr h2 =>
      right
      exact (openRung2_enabled w).2 ((rung2Guard_eq_true w).2
        ⟨h2.1, h2.2.1, h2.2.2, hA, hB⟩)

/-! ### Rung 2, constructively -/

/-- After the rung-2 republish, selection picks the
fresh copy A. -/
theorem selCopy_both_intact (d : DurableState) (m : Meta) :
    DurableInv.selCopy
        { { d with metaA := .intact m } with metaB := .intact m }
      = some 0 := by
  have hA' : intactMeta
      ({ { d with metaA := .intact m } with metaB := .intact m }).metaA
      = some m := rfl
  simp [DurableInv.selCopy, hA']

/-- The republished durable state selects the fresh
meta. -/
theorem selectedMeta_both_intact (d : DurableState) (m : Meta) :
    selectedMeta
        { { d with metaA := .intact m } with metaB := .intact m }
      = some m := by
  have hA' : intactMeta
      ({ { d with metaA := .intact m } with metaB := .intact m }).metaA
      = some m := rfl
  simp [selectedMeta, hA']

/-- The rung-2 republish step, when enabled, installs
fresh generation-1 copies naming the retained log's
last EndCheckpoint (or none) and loads from copy A. -/
theorem republish_successor (w : DurableInv.WState)
    (hA0 : intactMeta w.d.metaA = none)
    (hB0 : intactMeta w.d.metaB = none)
    (hA : isPublishing w.d.metaA = false)
    (hB : isPublishing w.d.metaB = false) :
    ∃ w₁, DurableInv.wnext w .republishRung2 = some w₁ ∧
      w₁.d = { { w.d with
          metaA := .intact ⟨1, P2.lastEndIdx (P2.validPrefix w.d)⟩ }
        with metaB := .intact ⟨1, P2.lastEndIdx (P2.validPrefix w.d)⟩ } ∧
      w₁.loadedFrom = some 0 := by
  refine ⟨{ { w with
      d := { { w.d with
          metaA := .intact ⟨1, P2.lastEndIdx (P2.validPrefix w.d)⟩ }
        with metaB := .intact ⟨1, P2.lastEndIdx (P2.validPrefix w.d)⟩ } }
      with loadedFrom := some 0 }, ?_, rfl, rfl⟩
  simp [DurableInv.wnext, hA0, hB0, hA, hB]

/-- **Rung 2 succeeds, constructively**: from any
both-copies-invalid state with a retained log and no
publish in flight, the open execution
`openRung2 → republishRung2 → openRung1` runs to a
state loaded from the fresh copy, whose selected meta
exists — recovery has begun. This includes the
no-EndCheckpoint worst case: the fresh meta then names
`none`, and the reconstruction is the empty-snapshot
scan (the scan's correctness is S4.3's, not this
item's). -/
theorem rung2_recovery_execution (w : DurableInv.WState)
    (h2 : Rung2Available w.d)
    (hA : isPublishing w.d.metaA = false)
    (hB : isPublishing w.d.metaB = false) :
    ∃ w', DurableInv.wrunFrom w
        [.openRung2, .republishRung2, .openRung1] = some w' ∧
      w'.loadedFrom = some 0 ∧ (selectedMeta w'.d).isSome := by
  have hg : rung2Guard w = true :=
    (rung2Guard_eq_true w).2 ⟨h2.1, h2.2.1, h2.2.2, hA, hB⟩
  have hstep1 : DurableInv.wnext w .openRung2 = some w := by
    rw [wnext_openRung2]
    exact ite_eq_left hg
  obtain ⟨w₁, hstep2, hw₁d, -⟩ :=
    republish_successor w h2.1 h2.2.1 hA hB
  have hsel : DurableInv.selCopy w₁.d = some 0 := by
    rw [hw₁d]
    exact selCopy_both_intact _ _
  have hstep3 : DurableInv.wnext w₁ .openRung1
      = some { w₁ with loadedFrom := some 0 } := by
    simp [DurableInv.wnext, hsel]
  refine ⟨{ w₁ with loadedFrom := some 0 }, ?_, rfl, ?_⟩
  · simp [DurableInv.wrunFrom, hstep1, hstep2, hstep3]
  · have hsm : selectedMeta w₁.d
        = some ⟨1, P2.lastEndIdx (P2.validPrefix w.d)⟩ := by
      rw [hw₁d]
      exact selectedMeta_both_intact _ _
    show (selectedMeta w₁.d).isSome
    rw [hsm]
    rfl

/-- A rung-2 witness with **no EndCheckpoint** in the
retained log: both copies invalid, one segment holding
a single update record. -/
def rung2Witness : DurableInv.WState :=
  { d := { segs := [[⟨.update, 7⟩]], pending := [], metaA := .torn,
           metaB := .absent, pages := [] },
    loadedFrom := none, inflight := none, named := none,
    namedStart := 0, deleted := 0, lastTrunc := none,
    truncBound := none }

theorem rung2Witness_not_F : ¬ FailureEventF rung2Witness.d := by
  intro h
  have h2 : openFails rung2Witness.d = false := rfl
  have h' : openFails rung2Witness.d = true := h
  rw [h2] at h'
  cases h'

/-- The witness indeed has no EndCheckpoint to name. -/
theorem rung2Witness_no_ckpt :
    P2.lastEndIdx (P2.validPrefix rung2Witness.d) = none := rfl

/-- The witness's full rung-2 open execution, decided
by the kernel. -/
theorem rung2Witness_execution :
    (DurableInv.wrunFrom rung2Witness
      [.openRung2, .republishRung2, .openRung1]).map
      (fun w => w.loadedFrom) = some (some 0) := rfl

/-! ### The side condition: necessity and discharge -/

/-- A mid-publish state: copy A is publishing (its old
content torn), copy B is torn, and the retained log is
nonempty. -/
def pubWitness : DurableInv.WState :=
  { d := { segs := [[⟨.other, 0⟩]], pending := [],
           metaA := .publishing .torn ⟨1, none⟩, metaB := .torn,
           pages := [] },
    loadedFrom := none, inflight := some (0, none), named := none,
    namedStart := 0, deleted := 0, lastTrunc := none,
    truncBound := none }

/-- **The no-publish-in-flight condition cannot be
dropped** at the bare step level: `pubWitness` satisfies
`¬ F` (a retained segment exists), yet no open step is
enabled — rung 1 has no valid copy to load, and rung 2
is blocked by the in-flight publish on copy A. Open is
not attempted at such a state: a crash resolves the
publish first (`isPublishing_of_crash`). -/
theorem pubWitness_counterexample :
    ¬ FailureEventF pubWitness.d ∧ OpenFailsW pubWitness := by
  constructor
  · intro h
    have h2 : openFails pubWitness.d = false := rfl
    have h' : openFails pubWitness.d = true := h
    rw [h2] at h'
    cases h'
  · intro hbeg
    have h1 : DurableInv.wnext pubWitness .openRung1 = none := rfl
    have h2 : DurableInv.wnext pubWitness .openRung2 = none := rfl
    cases hbeg with
    | inl h =>
      obtain ⟨w', hw⟩ := h
      rw [h1] at hw
      cases hw
    | inr h =>
      obtain ⟨w', hw⟩ := h
      rw [h2] at hw
      cases hw

/-- A crash resolution never leaves a copy mid-publish,
provided the copy was shallow (not a publish of a
publish — an F8 component). -/
theorem isPublishing_resolveMeta (r : MetaRes) {c : MetaCopy}
    (h : DurableInv.shallowCopy c = true) :
    isPublishing (resolveMeta r c) = false := by
  cases c with
  | absent => rfl
  | intact m => rfl
  | torn => rfl
  | publishing old new =>
    cases r with
    | landed => rfl
    | torn => rfl
    | reverted =>
      cases old with
      | absent => rfl
      | intact m => rfl
      | torn => rfl
      | publishing o n =>
        exfalso
        have hcontra : DurableInv.shallowCopy
            (MetaCopy.publishing (MetaCopy.publishing o n) new)
            = false := rfl
        rw [hcontra] at h
        cases h

/-- **The side condition is discharged at every
open-attempt point**: the successor of a crash step,
from shallow copies, has no publish in flight on
either copy. -/
theorem isPublishing_of_crash {w w' : DurableInv.WState}
    {mr : MetaRes} {pr : List (Nat × PageRes)}
    (hA : DurableInv.shallowCopy w.d.metaA = true)
    (hB : DurableInv.shallowCopy w.d.metaB = true)
    (hs : DurableInv.wnext w (.crash mr pr) = some w') :
    isPublishing w'.d.metaA = false ∧
      isPublishing w'.d.metaB = false := by
  have hd : dnext w.d (.crash mr pr) = some { w.d with
      pending := [], metaA := resolveMeta mr w.d.metaA,
      metaB := resolveMeta mr w.d.metaB,
      pages := resolvePages pr w.d.pages } := rfl
  cases hinfl : w.inflight with
  | none =>
    have hw' : w' = { w with d := { w.d with
        pending := [], metaA := resolveMeta mr w.d.metaA,
        metaB := resolveMeta mr w.d.metaB,
        pages := resolvePages pr w.d.pages } } := by
      have h3 : DurableInv.wnext w (.crash mr pr) = some { w with
          d := { w.d with
            pending := [], metaA := resolveMeta mr w.d.metaA,
            metaB := resolveMeta mr w.d.metaB,
            pages := resolvePages pr w.d.pages } } := by
        simp [DurableInv.wnext, hd, hinfl]
      rw [h3] at hs
      exact (Option.some.inj hs).symm
    subst hw'
    exact ⟨isPublishing_resolveMeta mr hA,
      isPublishing_resolveMeta mr hB⟩
  | some tr =>
    obtain ⟨t, role⟩ := tr
    cases mr with
    | landed =>
      have hw' : w' = { DurableInv.landPublish w t role with
          d := { w.d with
            pending := [], metaA := resolveMeta .landed w.d.metaA,
            metaB := resolveMeta .landed w.d.metaB,
            pages := resolvePages pr w.d.pages } } := by
        have h3 : DurableInv.wnext w (.crash .landed pr) = some
            { DurableInv.landPublish w t role with
              d := { w.d with
                pending := [],
                metaA := resolveMeta .landed w.d.metaA,
                metaB := resolveMeta .landed w.d.metaB,
                pages := resolvePages pr w.d.pages } } := by
          simp [DurableInv.wnext, hd, hinfl]
        rw [h3] at hs
        exact (Option.some.inj hs).symm
      subst hw'
      exact ⟨isPublishing_resolveMeta .landed hA,
        isPublishing_resolveMeta .landed hB⟩
    | torn =>
      have hw' : w' = { { w with d := { w.d with
          pending := [], metaA := resolveMeta .torn w.d.metaA,
          metaB := resolveMeta .torn w.d.metaB,
          pages := resolvePages pr w.d.pages } }
          with inflight := none } := by
        have h3 : DurableInv.wnext w (.crash .torn pr) = some
            { { w with d := { w.d with
              pending := [], metaA := resolveMeta .torn w.d.metaA,
              metaB := resolveMeta .torn w.d.metaB,
              pages := resolvePages pr w.d.pages } }
              with inflight := none } := by
          simp [DurableInv.wnext, hd, hinfl]
        rw [h3] at hs
        exact (Option.some.inj hs).symm
      subst hw'
      exact ⟨isPublishing_resolveMeta .torn hA,
        isPublishing_resolveMeta .torn hB⟩
    | reverted =>
      have hw' : w' = { { w with d := { w.d with
          pending := [], metaA := resolveMeta .reverted w.d.metaA,
          metaB := resolveMeta .reverted w.d.metaB,
          pages := resolvePages pr w.d.pages } }
          with inflight := none } := by
        have h3 : DurableInv.wnext w (.crash .reverted pr) = some
            { { w with d := { w.d with
              pending := [],
              metaA := resolveMeta .reverted w.d.metaA,
              metaB := resolveMeta .reverted w.d.metaB,
              pages := resolvePages pr w.d.pages } }
              with inflight := none } := by
          simp [DurableInv.wnext, hd, hinfl]
        rw [h3] at hs
        exact (Option.some.inj hs).symm
      subst hw'
      exact ⟨isPublishing_resolveMeta .reverted hA,
        isPublishing_resolveMeta .reverted hB⟩

/-- Under the writer invariant, open always begins —
at rung 1, by F8's `validMeta`. (F's unreachability
proper is S5.1's corollary; this is the one-step
content it rests on.) -/
theorem open_begins_of_F8 {w : DurableInv.WState}
    (hf : DurableInv.F8 w) : OpenBegins w := by
  left
  apply (openRung1_enabled w).2
  apply (selCopy_isSome_iff w.d).2
  obtain ⟨m, hm⟩ := hf.validMeta
  simp [hm]

end FailureChar
