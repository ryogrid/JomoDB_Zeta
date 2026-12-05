/-
  Axiom audit for the `Proofs` library.

  Every stage gate in TODO-PROOF.md re-runs this audit: for each
  headline theorem, a `#print axioms <name>` line below must
  report only the standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`) — and, for the headline
  theorems themselves, the gates check the output recorded in
  the gate's commit. Any appearance of `sorryAx` (or of a
  project-specific axiom) fails the gate: no `sorry` is allowed
  anywhere in `Proofs/`.

  This file is a skeleton at Stage 0: there are no theorems yet.
  Each stage adds its theorems' `#print axioms` lines here as
  they land:

  - Stage 3: Theorem P1 (and its classification corollaries).
  - Stage 4: Theorem P2-det, the no-loss corollary, the failure
    characterisation.
  - Stage 5 (S5.3): the final audit over all headline theorems,
    with the proven/unproven boundary restated in TODO-PROOF.md.

  Note: this module must not import the `Proofs` root (the root
  imports this module). It imports the theorem modules directly
  as they appear.
-/

import Proofs.WellFormed

-- S2.1 (Stage 2): well-formedness of the initial state,
-- preservation under every step, the reachability
-- corollary, and the pinned invariant-4 counterexample.
#print axioms Model.wellFormed_initial
#print axioms Model.wellFormed_step
#print axioms Model.wellFormed_of_execution
#print axioms Model.lockedHeadActive_counterexample
