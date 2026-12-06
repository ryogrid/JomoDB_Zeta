/-
  P2Corrected — the OD-P8 repair (R2): Theorem P2-det
  restated against the prefix-time committed set
  (PROOF-PLAN.md §4.1, including its Correction note of
  2026-12-06; TODO-PROOF.md S4.6a).

  ## What was wrong, and what this module does

  The S0.7 artefact (`Proofs/P2Statement.lean`) implemented
  §4.1's right-hand side by reading the **final** execution
  state's status table at the prefix cut
  (`committedContentOfPrefix s R = contentAt s (commitCut
  R)`). That reading deviates from §4.1's definition text —
  "the writes of exactly the transactions that have a
  Commit record in `R`" — and is false: a transaction that
  commits *after* the prefix and then has its outcome
  dropped by the status-table GC reads `unknown`, which
  the §3.2 visibility function treats as committed-at-0,
  so the artefact's RHS counts a phantom write that
  recovery correctly erases. The counterexamples are
  kernel-checked in `Proofs/Recovery.lean`
  (`p2Det_falsified`, `p2Det_falsified_deleter`,
  `noLoss_falsified`); the original definitions are frozen
  there as the falsification record and are NOT modified.

  Per Ryo's decision (OD-P8 = R2), the committed content is
  read here against the **prefix-time** status table: the
  state the prefix's own steps produce. In that state, the
  committed transactions are exactly those whose commit
  step lies in the prefix — equivalently, those with a
  Commit record in `R` — their csns are `1 … commitCut R`,
  and reading that state through the §3.2 visibility
  function at the cut is the `stateAt`-style content §4.1
  prescribes: the writes of the prefix-committed
  transactions applied in csn order (chain order is
  creation order and later writers supersede, per §6.1.3),
  with aborted and still-active transactions contributing
  nothing (their creators fail the creator test; their
  delete marks do not apply). The two readings of the
  prefix state — at `commitCut R` and at its own
  `commitSeq` — agree, because the prefix state's
  `commitSeq` *is* `commitCut R` (proved in
  `Proofs/RecoveryEq.lean`).

  The corrected headline is `P2DetStatement'` below; its
  proof is `RecoveryEq.p2Det_corrected`. The corrected
  no-loss corollary is `NoLossStatement'` (S4.6c's target):
  a direct restatement of `P2.NoLossStatement` with every
  final-state reading replaced by the prefix-state one.
-/

import Proofs.P2Statement

namespace P2

open Model Durable

/-! ### The prefix-time state and committed content -/

/-- The state the prefix's own steps produce: the
replay of `prefixSteps ls R` from the initial state.
For an execution `ls` linked to `R` this is always
`some` (the prefix steps are an initial segment of
`ls`); the `none` case is the total function's dead
branch, mirroring `recoverState`'s. -/
def prefixState (ls : List Label) (R : List LogRec) :
    Option State :=
  runFrom initialState (prefixSteps ls R)

/-- **`committedContentOfPrefix'`** (§4.1 as corrected by
OD-P8/R2): the P1-model content obtained by applying, in
csn order, the writes of exactly the transactions that
have a Commit record in `R` — read semantically, through
the §3.2 visibility function, against the **prefix-time**
status table (the state the prefix's steps produce), at
the prefix's commit cut. Aborted and still-active
transactions contribute nothing. No recovery machinery
is involved, and no post-prefix step of the execution
can influence the reading — in particular a later
`dropOutcome` cannot rewrite a prefix-time status. -/
def committedContentOfPrefix' (ls : List Label)
    (R : List LogRec) : List (Key × Value) :=
  match prefixState ls R with
  | some sR => contentAt sR (commitCut R)
  | none => []

/-- The committed content at the last completed
checkpoint of `R`, read against the prefix-time status
table: the corrected no-loss corollary's baseline. -/
def checkpointContent' (ls : List Label) (R : List LogRec) :
    List (Key × Value) :=
  match prefixState ls R with
  | some sR => contentAt sR (checkpointCut R)
  | none => []

/-- Supersession within the prefix, read against the
prefix-time state: `P2.SupersededInPrefix` with the
prefix state in place of the final state. -/
def SupersededInPrefix' (ls : List Label) (R : List LogRec)
    (lo hi : Nat) (k : Key) : Prop :=
  match prefixState ls R with
  | some sR => SupersededInPrefix sR lo hi k
  | none => False

/-! ### The corrected theorems, stated -/

/-- **Theorem P2-det, corrected form (OD-P8/R2).** For
every runtime execution, every durable execution, and
every resulting durable state satisfying the writer
invariants (`DurableStateOk`), with the durable log
linked to the execution: if `open` does not fail, the
recovered content — read through the visibility function
at a fresh snapshot — equals the committed content of
the full durable valid prefix, where the committed
content is read against the prefix-time status table
(the transactions with a Commit record in the prefix).
Stated here; the proof is `RecoveryEq.p2Det_corrected`
(S4.6a). -/
def P2DetStatement' : Prop :=
  ∀ (ls : List Label) (s : State) (dls : List DLabel)
    (d : DurableState),
    Execution ls s → DExecution dls d → DurableStateOk d →
    Linked ls d → ¬ FailureEventF d →
    recoveredContent ls (validPrefix d)
      = committedContentOfPrefix' ls (validPrefix d)

/-- **No-loss corollary, corrected form (OD-P8/R2).**
Every key/value of the committed content at the last
completed checkpoint — read against the prefix-time
status table — survives in the recovered content,
unless superseded by a later transaction also committed
in the valid prefix. A direct restatement of
`P2.NoLossStatement` with the prefix state replacing the
final state in all three readings (checkpoint content,
committed content, supersession). Stated here; the
proof is S4.6c's. -/
def NoLossStatement' : Prop :=
  ∀ (ls : List Label) (s : State) (dls : List DLabel)
    (d : DurableState),
    Execution ls s → DExecution dls d → DurableStateOk d →
    Linked ls d → ¬ FailureEventF d →
    ∀ (k : Key) (v : Value),
      (k, v) ∈ checkpointContent' ls (validPrefix d) →
      (k, v) ∈ recoveredContent ls (validPrefix d)
      ∨ ((k, v) ∉ committedContentOfPrefix' ls (validPrefix d)
        ∧ SupersededInPrefix' ls (validPrefix d)
            (checkpointCut (validPrefix d))
            (commitCut (validPrefix d)) k)

end P2
