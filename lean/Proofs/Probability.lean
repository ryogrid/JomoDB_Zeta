/-
  Probability — the S5.1 probability deliverable
  (PROOF-PLAN.md §4.2, §6.2 item 9; TODO-PROOF.md S5.1;
  OD-P1 = Option A, decided at S0.2).

  ## What Option A asks for

  OD-P1 was decided as **Option A** (deterministic theorem
  + enumerated crash windows; Option C folded in — the
  enumeration kept, the measure dropped). The deliverable
  is therefore *not* a probability bound. It is:

  1. the deterministic content — P2-det itself (proved at
     S4.6a in its corrected form, `RecoveryEq.p2Det_corrected`)
     — plus, proved in this module, the **unreachability
     corollary**: event F cannot occur at any state the
     writer can produce, so `open` never fails there;
  2. the **crash-window enumeration** below: every window
     in which a crash could conceivably matter, each shown
     SAFE by a named proved result, or OUT OF SCOPE by a
     named premise/scope fact of plan §1 / §4.1 — no
     window left unclassified;
  3. the **boundary sentence**, stated in the header
     (item "The boundary" below) and required verbatim in
     S5.3's final boundary statement.

  ## The boundary (read this before quoting any number)

  Under the premise set (plan §1, A1–A10) as literally
  stated, F is unreachable and recovery to the last
  completed checkpoint is deterministic — **probability 1
  within the model** (plan §4.2's conclusion; the
  corollary below is its machine-checked form). This is
  strictly stronger than the commissioned "≥ 99 %"
  *inside* the premise set, and it is **not** an
  unconditional proved "≥ 99 %": **no OD-P1 option yields
  an unconditional proved "≥ 99 %"** (§4.2, verbatim) —
  every route either proves the strictly stronger
  in-model statement (probability 1), as Option A does,
  or proves a formula whose numeric reading is an
  empirical premise no proof can supply (Option B, not
  chosen). The real-world "< 1 %" can only live in the
  residue the premises exclude by name: A9 violations
  (corruption that defeats CRC detection) and
  common-cause loss of ≥ 3 independent durable locations
  (both meta copies *and* the segment(s) holding the last
  EndCheckpoint / breaking the retained run — §4.2's
  accounting under Option A). No measure over crash
  positions is defined or needed: under the premises the
  failure set is empty under any measure (F-14).

  ## Crash-window enumeration

  A crash is only interesting at the instant it lands;
  the model's crash step can land between any two writer
  steps, so the windows are the *activities* a crash can
  interrupt. Each is classified.

  **W1 — crash during a meta publish (publish in
  flight).** SAFE. The A/B protocol writes one copy at a
  time and never overwrites the copy the current state
  was loaded from before its successor is durable; in the
  model these are F8 components (`pubDiscipline`,
  `targetNe`, the inflight discipline), preserved by
  every step (`DurableInv.f8_step`), so at every
  reachable state a valid meta copy exists
  (`DurableInv.f8_valid_meta`, S4.1). A crash resolves
  the in-flight publish (landed or reverted), so the
  post-crash state is an open-attempt point with no
  publish in flight (`FailureChar.isPublishing_of_crash`,
  S4.7) — and it is itself reachable, so the corollary
  below applies to it directly. The §4.2 candidate
  counterexample — torn publish of checkpoint N+1
  followed by truncation past E_N — cannot occur:
  publish is ordered before any unlink, and truncation
  is licensed only within the bound recorded at
  EndCheckpoint (F8's `boundOk` / `truncRetained`).

  **W2 — crash during truncation (unlink / dir-sync).**
  SAFE. Truncation runs only after the meta naming the
  new log start is durable, and deletes only whole
  segments below the three-term bound, never the current
  segment: F8's `truncRetained` (the last truncating
  checkpoint's EndCheckpoint is retained), `namedStartOk`
  and `boundOk` (S4.1), and the S4.2 suffix-preservation
  theorems (`Proofs/Truncation.lean` — the bound keeps
  every record redo, analysis and undo need, and the last
  completed checkpoint survives). A crash anywhere in the
  unlink sequence therefore leaves a retained log that
  still supports reconstruction; F's second conjunct (a
  needed segment missing) cannot arise from truncation.

  **W3 — crash during recovery itself.** SAFE. Recovery
  is idempotent (S4.6b): recovery of the durable state a
  crashed recovery produced equals recovery of the
  original — at the record level the ended losers drop
  out of the ATT and a partial loser resumes exactly at
  the frontier (`Idempotence.dropout_of_crashed`,
  `Idempotence.resume_of_crashed`), and at the content
  level `Idempotence.recovery_idempotent_content`. The
  rung-2 republish sub-case: a crash during republish
  leaves at worst both copies invalid with the WAL
  intact, which is rung 2 again, and republish truncates
  nothing (`FailureChar.rung2_recovery_execution`,
  S4.7). The post-crash state is reachable, so the next
  open attempt is covered by the corollary below.

  **W4 — fresh-database creation.** OUT OF SCOPE. The
  commissioned statement (plan §4.1) quantifies over
  recovery *to the last completed checkpoint* of an
  existing durable database; during creation no
  checkpoint has completed yet, so the guarantee has no
  referent (Option C's classification, §4.2). This is a
  scope boundary, not a hole in the invariant: the
  model's initial state satisfies F8
  (`DurableInv.f8_initial`) and F does not hold there
  (`f_unreachable_initial`, below) — creation is the
  execution's starting point, not a crash window over an
  existing database.

  No other window exists in the model: every step is one
  of the writer steps F8 is preserved over, and the four
  windows above exhaust the activities a crash can
  interrupt (publishing, truncating, recovering,
  creating). Damage that arrives *outside* a step — bytes
  changing while idle, corruption CRC cannot detect —
  is not a window but the excluded residue named in "The
  boundary" above (premises A9 / A10).

  ## What is proved in this module

  `f_unreachable_of_F8` — at any state satisfying the
  writer invariant F8, `¬ P2.FailureEventF w.d` (via the
  durable-state ladder: F8's `validMeta` is rung 1, and
  `FailureChar.ladderSucceeds_iff` closes it).
  `not_F_of_open_begins` — the step-level form: an
  enabled open step excludes F (contrapositive of S4.7's
  unconditional `open_fails_of_F`).
  `f_unreachable` — the headline corollary: for every
  `WExecution` (every state reachable from the initial
  state under the writer model), F does not hold.
  `open_begins_at_reachable` and `recovery_always_begins`
  — the packaged form: at every reachable state an open
  step is enabled *and* F does not hold, i.e. recovery
  always begins; with P2-det (S4.6a) it then recovers
  exactly the committed content of the valid prefix.
  `f_unreachable_initial` — the initial state (W4's
  invariant side).
-/

import Proofs.FailureChar
import Proofs.DurableInv
import Proofs.P2Statement

namespace Probability

/-- **Step-level exclusion.** If an open step (rung 1 or
rung 2) is enabled at `w`, event F does not hold at
`w.d`. The contrapositive of S4.7's unconditional
`F → open fails` (`FailureChar.open_fails_of_F`). -/
theorem not_F_of_open_begins {w : DurableInv.WState}
    (h : FailureChar.OpenBegins w) : ¬ P2.FailureEventF w.d :=
  fun hF => FailureChar.open_fails_of_F w hF h

/-- **F is unreachable at every state satisfying the
writer invariant** — durable-state route: F8's
`validMeta` component gives rung 1 of the §6.5 ladder
(a meta copy selects), and the ladder succeeds iff F
does not hold (`FailureChar.ladderSucceeds_iff`,
unconditional). -/
theorem f_unreachable_of_F8 {w : DurableInv.WState}
    (hf : DurableInv.F8 w) : ¬ P2.FailureEventF w.d := by
  obtain ⟨m, hm⟩ := DurableInv.f8_valid_meta hf
  have hL : FailureChar.LadderSucceeds w.d :=
    Or.inl (by simp [hm])
  exact (FailureChar.ladderSucceeds_iff w.d).1 hL

/-- The same exclusion by the step route: under F8 an
open step is always enabled
(`FailureChar.open_begins_of_F8`), and an enabled open
step excludes F (`not_F_of_open_begins`). Recorded
because it is the form S5.3 restates: the invariant
speaks about `open` itself, not only about the ladder. -/
theorem f_unreachable_of_F8_via_open {w : DurableInv.WState}
    (hf : DurableInv.F8 w) : ¬ P2.FailureEventF w.d :=
  not_F_of_open_begins (FailureChar.open_begins_of_F8 hf)

/-- **Unreachability corollary (S5.1 headline).** Event
F cannot occur at any state the writer can produce:
for every execution of the writer model from the
initial state, the resulting state `w` satisfies
`¬ P2.FailureEventF w.d`. Composition of S4.1's
reachability headline (`DurableInv.f8_of_execution`)
with `f_unreachable_of_F8`. In-model, recovery to the
last completed checkpoint is therefore deterministic
(probability 1) — see the module header for the exact
boundary of that sentence. -/
theorem f_unreachable {ls : List DurableInv.WLabel}
    {w : DurableInv.WState} (h : DurableInv.WExecution ls w) :
    ¬ P2.FailureEventF w.d :=
  f_unreachable_of_F8 (DurableInv.f8_of_execution ls w h)

/-- At every reachable state an open step is enabled:
`open` begins (at rung 1, by F8's `validMeta`). -/
theorem open_begins_at_reachable {ls : List DurableInv.WLabel}
    {w : DurableInv.WState} (h : DurableInv.WExecution ls w) :
    FailureChar.OpenBegins w :=
  FailureChar.open_begins_of_F8 (DurableInv.f8_of_execution ls w h)

/-- **Packaged form.** At every state the writer can
produce, recovery always begins and the failure event
does not hold: `open` never fails there. Together with
P2-det in its corrected form
(`RecoveryEq.p2Det_corrected`, S4.6a) — whenever `open`
does not fail, the recovered content is exactly the
committed content of the valid prefix — this is the
deterministic content of the commissioned "≥ 99 %",
discharged in-model at probability 1. -/
theorem recovery_always_begins {ls : List DurableInv.WLabel}
    {w : DurableInv.WState} (h : DurableInv.WExecution ls w) :
    FailureChar.OpenBegins w ∧ ¬ P2.FailureEventF w.d :=
  ⟨open_begins_at_reachable h, f_unreachable h⟩

/-- The model's initial state: F does not hold there
either. Window W4 (fresh-database creation) is out of
scope for the checkpoint guarantee — no checkpoint has
completed — but it is not a hole in the invariant:
creation starts from a state satisfying F8
(`DurableInv.f8_initial`), and this is its ¬F form. -/
theorem f_unreachable_initial :
    ¬ P2.FailureEventF DurableInv.initialW.d :=
  f_unreachable_of_F8 DurableInv.f8_initial

end Probability
