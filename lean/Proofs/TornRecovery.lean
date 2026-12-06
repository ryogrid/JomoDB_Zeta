/-
# Recovery with torn pages (Stage 6, S6.2)

`Proofs/TornPages.lean` (S6.1) admitted torn data pages,
proved the FPI discipline and the retention law, and
falsified the commissioned coverage invariant in shapes
(α) and (γ): a torn page whose rebuilt `recLSN` carries a
**span** record, so redo fetches the torn page for a
physiological apply and fails.  S6.1 closed with one
antecedent open: `covered` is **vacuously true** for a
page absent from the rebuilt DPT (`anaRecLsn tw p =
none`), and whether a *torn* page can be absent that way
was not settled.  This module settles it, states the
restricted P2-det headline against S6.1's
`anaRecLsn`/`covered`, and characterises the failure
side.  Purely additive, like S6.1: no existing file is
modified; registration is the import in `Proofs.lean` and
the audit lines in `Proofs/AxiomAudit.lean`.

## Case 1 is REACHABLE in the model — pinned witness

`deltaFinal` (kernel-checked by `decide`, below): page 7
is modified (FPI at `0`, span at `1`), written back, and
torn by a crash.  At that first crash the page is present
and covered (`deltaMid`: rebuilt recLSN `0`, the FPI).
The execution continues: a checkpoint begins with an
empty frame — the crash reset it, and the model has **no
recovery step** that would re-seed the runtime DPT from
the rebuilt one — and completes with an empty snapshot
and `snapBegin = 2`.  A second crash leaves page 7 torn
with `anaRecLsn = none`: `covered` holds vacuously, event
F does not hold, yet no pass of the model's recovery ever
installs an image for page 7 — analysis does not know it
is dirty, redo never fetches it, and its durable bytes
remain the torn ones.  Open *succeeds*; the corruption
is silent.

Two design mechanisms not represented in the torn model
argue (design `04` §5 item 3 and §7 — **argued bridge,
not machine-checked**) that the implementation excludes
this interleaving: redo marks every page it applies to
dirty ("pages it dirties are ordinary dirty pages"), so
the FPI-repaired page re-enters the runtime DPT at its
FPI recLSN, and the recovery-end checkpoint writes back
all dirty pages before opening for business, landing a
whole image over the tear.  The model has neither a
recovery step nor a redo-dirtying ghost — `crash` resets
`frame` to `[]` and no label rebuilds it — so the
witness is a fact about the model as defined, and the
headline below is therefore stated with the
**non-vacuous** coverage condition (`fpiAtRecLsn`: a
rebuilt recLSN exists and its record is a PageImage),
which is also the literal reading of the re-scoped
commission ("the record at its rebuilt recLSN is a
PageImage").  `naive_restricted_condition_insufficient`
pins that S6.1's `covered` alone does not suffice:
`deltaFinal` satisfies `∀ p ∈ torn, covered p = true`
and `¬ F` while carrying an unrepaired torn page.

## The trichotomy and the failure characterisation

For every page of a `TInv` state exactly one of three
cases holds (`torn_cases`): absent from the rebuilt DPT,
an FPI at its rebuilt recLSN, or a span at its rebuilt
recLSN.  Under `TInv`, `covered tw p = false` is
*exactly* the span case (`covered_false_iff_span`, via
S6.1's `anaRecLsn_retained` / `firstTouchFrom_at` /
`coverage_of_fpi_at_recLsn`): the `firstTouchFrom = none`
sub-case of `covered`'s definition cannot arise, because
the record at the rebuilt recLSN is itself a retained
touching record.

`openFailsT` is this module's outcome predicate for the
torn model: event F on the underlying durable state, or
a torn page with a span at its rebuilt recLSN.
`openFailsT_iff_covered_form` restates it with S6.1's
`covered`; `openFailsT_iff_F_of_all_fpi` shows that when
every torn page is FPI-covered the torn disjunct is
empty.  The identification of `openFailsT` with the
implementation's `open` failure is an **argued bridge**:
design `04` §5 (redo fetches a torn page for a span
apply and fails; an FPI at/after the recLSN installs
wholesale and repairs it) and the `recovery.cpp` fetch
analysis recorded in `Proofs/Durable.lean`'s F-11 note.
At the byte level, `Proofs/RedoHistory.lean`
machine-checks the gated redo for *intact* tracked pages
under its durable-cut package and names the torn page as
its store's `none` case, whose FPI-install rescue is
stated there but not modelled — the same argued seam.

## The restricted headline

`p2Det_torn_restricted`: for a runtime execution and a
durable execution ending in the torn state's underlying
durable state, **if** every torn page is FPI-covered at
its rebuilt recLSN and `open` does not fail in the torn
sense (`¬ openFailsT`), **then** the recovered content
equals the corrected committed content of the valid
prefix (the S4.6a / OD-P8-R2 notion,
`P2.committedContentOfPrefix'`).  The proof is one
application of `RecoveryEq.p2Det_corrected`: under full
FPI coverage `openFailsT` collapses to event F, whose
negation is the semantic headline's only failure
hypothesis.  The bridge is named, not hidden: the
theorem is *conditional* on `Execution` / `DExecution` /
`DurableStateOk` / `Linked` for `tw.w.d` — discharging
that package for the torn writer model is the Stage 5
two-route seam (argued in `Proofs/Correspondence.md`),
not reproved here.  The semantic route's content is
log-defined, so torn pages enter it only through the
failure hypothesis; the pipeline reading of "recovery
yields" is the argued bridge of the previous section.
-/

import Proofs.TornPages
import Proofs.RecoveryEq
import Proofs.FailureChar

namespace TornRecovery

open Model Durable DurableInv TornPages

/-! ### The three cases at a rebuilt recLSN -/

/-- The record at the rebuilt recLSN of `p` is a span
(Update): redo's first touch of `p` is a physiological
apply, which fetches the page.  Shapes (α)/(γ) end here. -/
def spanAtRecLsn (tw : TState) (p : Nat) : Prop :=
  ∃ q r, anaRecLsn tw p = some q ∧ (hist tw)[q]? = some r
    ∧ r.kind = .update

/-- The record at the rebuilt recLSN of `p` is a
PageImage: redo's first touch of `p` installs it
wholesale — the non-vacuous form of S6.1's `covered`. -/
def fpiAtRecLsn (tw : TState) (p : Nat) : Prop :=
  ∃ q r, anaRecLsn tw p = some q ∧ (hist tw)[q]? = some r
    ∧ r.kind = .pageImage

/-- Case 1: `p` is torn and absent from the rebuilt DPT
entirely.  `covered` is vacuous here; nothing in the
model's recovery repairs the page. -/
def absentTorn (tw : TState) (p : Nat) : Prop :=
  p ∈ tw.torn ∧ anaRecLsn tw p = none

/-! ### The pinned case-1 witness

Positions: FPI for page 7 at `0`, Update at `1`; flush;
write-back at stamp `1`; **crash 1** tears page 7 (at
this point its rebuilt recLSN is `0`, the FPI — present
and covered, see `deltaMid`); Begin at `2` with the
post-crash empty frame, so the snapshot is empty; End
completes the checkpoint (`snapDpt = []`,
`snapBegin = 2`); **crash 2**: page 7 is still torn —
nothing landed over the tear — and the rebuilt scan from
`2` never touches it. -/

/-- The case-1 execution up to the tearing crash. -/
def deltaMidLabels : List TLabel :=
  [ .append ⟨.pageImage, 7⟩,
    .append ⟨.update, 7⟩,
    .flushLog,
    .writeBack 7 1,
    .crash .landed [] [7] ]

/-- The full case-1 execution: a checkpoint with an
empty snapshot intervenes, then a second crash. -/
def deltaLabels : List TLabel :=
  deltaMidLabels ++
  [ .beginCkpt,
    .endCkpt 0,
    .crash .landed [] [] ]

/-- The state at the tearing crash. -/
def deltaMid : TState := (runT deltaMidLabels initialT).getD initialT

/-- The final state of the case-1 execution. -/
def deltaFinal : TState := (runT deltaLabels initialT).getD initialT

theorem deltaMid_run : runT deltaMidLabels initialT = some deltaMid := by
  decide

theorem delta_run : runT deltaLabels initialT = some deltaFinal := by
  decide

theorem delta_reachable : TReachable deltaFinal :=
  ⟨deltaLabels, delta_run⟩

/-- At the tearing crash, page 7 is torn, present in the
rebuilt DPT, and covered: its rebuilt recLSN is the FPI
at `0`.  The absence is created later, by the
checkpoint — not by the tear. -/
theorem deltaMid_torn_covered :
    7 ∈ deltaMid.torn ∧ anaRecLsn deltaMid 7 = some 0
      ∧ covered deltaMid 7 = true := by
  decide

/-- **Case 1 is reachable**: a reachable state whose
page 7 is torn, absent from the rebuilt DPT, and
vacuously covered. -/
theorem delta_torn_absent :
    7 ∈ deltaFinal.torn ∧ anaRecLsn deltaFinal 7 = none
      ∧ covered deltaFinal 7 = true := by
  decide

/-- Event F does not hold at `deltaFinal` (the log is
present; only the meta copies are invalid, which rung 2
absorbs). -/
theorem delta_notF : ¬ P2.FailureEventF deltaFinal.w.d := by
  intro hF
  have hseg := (FailureChar.failureEventF_iff deltaFinal.w.d).mp hF
  have hne : deltaFinal.w.d.segs ≠ [] := by decide
  exact hne hseg.2.2

/-- The torn set of `deltaFinal` is exactly `[7]`. -/
theorem delta_torn_eq : deltaFinal.torn = [7] := by decide

/-! ### Coverage, exactly

Under `TInv` the `firstTouchFrom = none` sub-case of
`covered`'s definition is impossible when a rebuilt
recLSN exists: the record at the recLSN is a retained
touching record (S6.1's `anaRecLsn_retained`), so the
first touch from the recLSN is that record itself. -/

/-- `covered = false` is exactly the span case. -/
theorem covered_false_iff_span {tw : TState} (h : TInv tw)
    {p : Nat} :
    covered tw p = false ↔ spanAtRecLsn tw p := by
  constructor
  · intro hcov
    cases hq : anaRecLsn tw p with
    | none =>
      exfalso
      have htrue : covered tw p = true := by
        unfold covered
        rw [hq]
      rw [htrue] at hcov
      exact Bool.noConfusion hcov
    | some q =>
      obtain ⟨r₀, hr₀, ht₀, hd₀, hlt₀, -⟩ :=
        anaRecLsn_retained h hq
      have hd : (durableRecs tw.w.d)[q - tw.w.deleted]?
          = some r₀ :=
        durable_at_of_hist h hr₀ hd₀ hlt₀
      have hft : firstTouchFrom p q (durableRecs tw.w.d)
            tw.w.deleted = some (q, r₀) :=
        firstTouchFrom_at hd ht₀ (by omega)
      have hdec : decide (r₀.kind = .pageImage) = false := by
        have hcov2 : covered tw p
            = decide (r₀.kind = .pageImage) := by
          unfold covered
          rw [hq]
          show (match firstTouchFrom p q (durableRecs tw.w.d)
                tw.w.deleted with
              | some (_, r') => decide (r'.kind = .pageImage)
              | none => false)
            = decide (r₀.kind = .pageImage)
          rw [hft]
        rw [hcov2] at hcov
        exact hcov
      have hne : r₀.kind ≠ .pageImage := by
        intro hkk
        rw [hkk] at hdec
        exact Bool.noConfusion hdec
      have hk : r₀.kind = .update := by
        cases ht₀.1 with
        | inl hu => exact hu
        | inr hf => exact absurd hf hne
      exact ⟨q, r₀, hq, hr₀, hk⟩
  · intro hspan
    obtain ⟨q, r, hq, hr, hk⟩ := hspan
    obtain ⟨r₀, hr₀, ht₀, hd₀, hlt₀, -⟩ :=
      anaRecLsn_retained h hq
    have hrr : r₀ = r := by
      rw [hr] at hr₀
      exact (Option.some.inj hr₀).symm
    rw [hrr] at hr₀ ht₀
    have hd : (durableRecs tw.w.d)[q - tw.w.deleted]?
        = some r :=
      durable_at_of_hist h hr₀ hd₀ hlt₀
    have hft : firstTouchFrom p q (durableRecs tw.w.d)
          tw.w.deleted = some (q, r) :=
      firstTouchFrom_at hd ht₀ (by omega)
    unfold covered
    rw [hq]
    show (match firstTouchFrom p q (durableRecs tw.w.d)
          tw.w.deleted with
        | some (_, r') => decide (r'.kind = .pageImage)
        | none => false) = false
    rw [hft]
    show decide (r.kind = .pageImage) = false
    rw [hk]
    rfl

/-- An FPI at the rebuilt recLSN is covered (S6.1's
`coverage_of_fpi_at_recLsn`, restated). -/
theorem covered_of_fpi {tw : TState} (h : TInv tw)
    {p : Nat} (hf : fpiAtRecLsn tw p) :
    covered tw p = true := by
  obtain ⟨q, r, hq, hr, hk⟩ := hf
  exact coverage_of_fpi_at_recLsn h hq hr hk

/-- **Trichotomy**: every page of a `TInv` state is
absent from the rebuilt DPT, FPI-covered at its rebuilt
recLSN, or span-exposed at its rebuilt recLSN. -/
theorem torn_cases {tw : TState} (h : TInv tw) (p : Nat) :
    anaRecLsn tw p = none ∨ fpiAtRecLsn tw p
      ∨ spanAtRecLsn tw p := by
  cases hq : anaRecLsn tw p with
  | none => exact Or.inl rfl
  | some q =>
    obtain ⟨r, hr, ht, -, -, -⟩ := anaRecLsn_retained h hq
    cases ht.1 with
    | inl hu => exact Or.inr (Or.inr ⟨q, r, hq, hr, hu⟩)
    | inr hf => exact Or.inr (Or.inl ⟨q, r, hq, hr, hf⟩)

/-- An absent torn page is not repaired by redo — the
rebuilt-DPT pass installs nothing for it — although
`covered` holds vacuously. -/
theorem absent_torn_not_repaired {tw : TState} {p : Nat}
    (h : absentTorn tw p) :
    ¬ fpiAtRecLsn tw p ∧ covered tw p = true := by
  refine ⟨fun hf => ?_, ?_⟩
  · obtain ⟨q, r, hq, -, -⟩ := hf
    rw [h.2] at hq
    cases hq
  · unfold covered
    rw [h.2]

/-! ### The failure characterisation -/

/-- Model `open` failure at a torn state: event F on the
underlying durable state (the meta/segment side,
`Proofs/FailureChar.lean`), or a torn page whose rebuilt
recLSN carries a span — redo fetches the torn page for a
physiological apply and `open` fails with the Corrupt
case of design `04` §5.  A torn page *absent* from the
rebuilt DPT does not fail `open`; see the header. -/
def openFailsT (tw : TState) : Prop :=
  P2.FailureEventF tw.w.d ∨ ∃ p ∈ tw.torn, spanAtRecLsn tw p

/-- The failure characterisation in S6.1's vocabulary:
`open` fails iff event F holds or some torn page is
uncovered. -/
theorem openFailsT_iff_covered_form {tw : TState}
    (h : TInv tw) :
    openFailsT tw ↔ P2.FailureEventF tw.w.d
      ∨ ∃ p ∈ tw.torn, covered tw p = false := by
  unfold openFailsT
  constructor
  · rintro (hF | ⟨p, hp, hspan⟩)
    · exact Or.inl hF
    · exact Or.inr ⟨p, hp,
        (covered_false_iff_span h).mpr hspan⟩
  · rintro (hF | ⟨p, hp, hcov⟩)
    · exact Or.inl hF
    · exact Or.inr ⟨p, hp,
        (covered_false_iff_span h).mp hcov⟩

/-- Under full FPI coverage the torn disjunct is empty:
`open` failure is event F alone. -/
theorem openFailsT_iff_F_of_all_fpi {tw : TState}
    (h : TInv tw)
    (hCov : ∀ p ∈ tw.torn, fpiAtRecLsn tw p) :
    openFailsT tw ↔ P2.FailureEventF tw.w.d := by
  constructor
  · rintro (hF | ⟨p, hp, hspan⟩)
    · exact hF
    · exfalso
      obtain ⟨q, r, hq, hr, hk⟩ := hCov p hp
      obtain ⟨q', r', hq', hr', hk'⟩ := hspan
      rw [hq] at hq'
      have hqq : q = q' := Option.some.inj hq'
      subst hqq
      rw [hr] at hr'
      have hrr : r = r' := Option.some.inj hr'
      rw [hrr] at hk
      rw [hk] at hk'
      cases hk'
  · intro hF
    exact Or.inl hF

/-- **The naive restricted condition is insufficient**:
there is a reachable, invariant-carrying state with no
event F, every torn page `covered` in S6.1's sense, and
yet a torn page absent from the rebuilt DPT that no
recovery pass repairs.  The restricted headline must
use `fpiAtRecLsn`, not `covered`. -/
theorem naive_restricted_condition_insufficient :
    ∃ tw : TState, TReachable tw ∧ TInv tw
      ∧ ¬ P2.FailureEventF tw.w.d
      ∧ (∀ p ∈ tw.torn, covered tw p = true)
      ∧ ∃ p, absentTorn tw p := by
  refine ⟨deltaFinal, delta_reachable,
    t_inv_of_execution delta_reachable, delta_notF, ?_, ?_⟩
  · intro p hp
    rw [delta_torn_eq] at hp
    have hp7 : p = 7 := List.mem_singleton.mp hp
    subst hp7
    exact delta_torn_absent.2.2
  · exact ⟨7, delta_torn_absent.1, delta_torn_absent.2.1⟩

/-! ### The restricted headline -/

/-- **Restricted P2-det with torn pages.**  For a
runtime execution `ls` and a durable execution ending
in the torn state's underlying durable state, linked as
in `P2.P2DetStatement'`: if every torn page is
FPI-covered at its rebuilt recLSN (non-vacuously) and
`open` does not fail in the torn sense, the recovered
content equals the corrected committed content of the
full durable valid prefix.  The torn-side hypotheses
collapse `openFailsT` to event F
(`openFailsT_iff_F_of_all_fpi`), whose negation is the
only failure hypothesis of
`RecoveryEq.p2Det_corrected`; the `Execution` /
`DExecution` / `DurableStateOk` / `Linked` package for
`tw.w.d` is the stated bridge (the Stage 5 two-route
seam), not discharged here. -/
theorem p2Det_torn_restricted
    (ls : List Label) (s : State) (dls : List DLabel)
    (tw : TState) (hT : TInv tw)
    (hExec : Execution ls s) (hD : DExecution dls tw.w.d)
    (hOk : DurableStateOk tw.w.d) (hLink : P2.Linked ls tw.w.d)
    (hCov : ∀ p ∈ tw.torn, fpiAtRecLsn tw p)
    (hNoFail : ¬ openFailsT tw) :
    P2.recoveredContent ls (P2.validPrefix tw.w.d)
      = P2.committedContentOfPrefix' ls (P2.validPrefix tw.w.d) := by
  have hF : ¬ P2.FailureEventF tw.w.d := by
    intro hF
    exact hNoFail
      ((openFailsT_iff_F_of_all_fpi hT hCov).mpr hF)
  exact RecoveryEq.p2Det_corrected ls s dls tw.w.d
    hExec hD hOk hLink hF

end TornRecovery
