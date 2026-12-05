/-
  Proofs — formal verification of JomoDB_Zeta's design semantics.

  Root module of the `Proofs` library (PROOF-PLAN.md, TODO-PROOF.md).
  Two headline properties are proved about a pure state-machine
  model of the design semantics:

  - P1 (isolation): serializability except snapshot isolation's
    write skew and read skew.
  - P2 (recovery): recovery returns the committed content of the
    full durable valid prefix.

  Import graph (plan §6.4, F-19 — decided at S0.1): this library
  imports only the implementation's pure codec modules, by name —
  `JomoDB.LogRecord`, `JomoDB.MetaPage`, `JomoDB.Page`,
  `JomoDB.PageDiff`, `JomoDB.Crc32c` — never the `JomoDB` root.
  The root transitively elaborates every `Type 1` structure and
  `partial def` in the implementation; importing it would couple
  the proof build to every implementation module for no soundness
  benefit. The model types are plain `Type` data and nothing in
  the plan needs `DbInner`.

  Discipline: **no `sorry` anywhere in `Proofs/`** (nor `admit`,
  nor axiom-adding escapes). The stage gates re-run the axiom
  audit in `Proofs/AxiomAudit.lean` (`#print axioms` over the
  headline theorems) and the boundary statement in
  TODO-PROOF.md; a proof that needs a new axiom is not a proof.
  Lean core only — no Mathlib/Batteries.
-/

-- The pure codec modules the Stage 1 ties are proved against,
-- imported by name per the import-graph decision above.
import JomoDB.LogRecord
import JomoDB.MetaPage
import JomoDB.Page
import JomoDB.PageDiff
import JomoDB.Crc32c

-- The axiom-audit skeleton; stage gates extend it.
import Proofs.AxiomAudit

-- The P1 execution model (plan §3.1–§3.2; TODO-PROOF S0.3):
-- finite association-list state, the FCW-guarded step
-- function, the visibility function, both `dropOutcome` arms.
import Proofs.Model

-- The serialization graph of an execution and Theorem P1,
-- stated (plan §3.3; TODO-PROOF S0.5): Bool edge predicates
-- computed by replaying the execution, dangerous structures,
-- the WriteSkew/ReadSkew classification predicates.
import Proofs.P1Statement

-- The minimal writer/crash durable model for P2 (plan §4.1;
-- TODO-PROOF S0.6): durable segments + flush frontier, the
-- A/B meta copies with publish-torn, landed-or-absent page
-- write-back (the F-11 decision, recorded in the module).
import Proofs.Durable
