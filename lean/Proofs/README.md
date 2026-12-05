# Proofs

Formal verification of JomoDB_Zeta's design semantics
(PROOF-PLAN.md; progress in TODO-PROOF.md).

Decisions recorded at Stage 0:

- **Import graph (S0.1, plan §6.4 / F-19).** The `Proofs`
  library imports only the implementation's pure codec modules
  by name — `JomoDB.LogRecord`, `JomoDB.MetaPage`,
  `JomoDB.Page`, `JomoDB.PageDiff`, `JomoDB.Crc32c` — and never
  the `JomoDB` root. The root transitively elaborates every
  `Type 1` structure and `partial def` in the implementation;
  importing it is harmless for soundness but costly for build
  time and couples the proof build to every implementation
  module. The model types are plain `Type` data; nothing in
  the plan needs `DbInner`.
- **No `sorry`.** No `sorry` (or `admit`, or extra axioms)
  anywhere in `Proofs/`. Stage gates re-run the axiom audit in
  `AxiomAudit.lean` (`#print axioms` over the headline
  theorems) before closing.
- **Lean core only.** No Mathlib/Batteries dependency, as in
  the original JomoDB port.
