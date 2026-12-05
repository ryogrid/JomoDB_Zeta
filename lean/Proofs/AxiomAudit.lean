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
import Proofs.LockLemmas
import Proofs.ValidPrefix
import Proofs.SpliceTie
import Proofs.LogRecordTie
import Proofs.MetaPageTie
import Proofs.Visibility

-- S2.1 (Stage 2, complete as amended 2026-12-05):
-- well-formedness of the initial state, preservation
-- under every step, the reachability corollary,
-- invariant 4 as a well-formedness component, and the
-- pre-amendment counterexample re-pinned as a
-- non-execution under the burned-ID model.
#print axioms Model.wellFormed_initial
#print axioms Model.wellFormed_step
#print axioms Model.wellFormed_of_execution
#print axioms Model.wellFormed_lockedHeadActive
#print axioms Model.lockedHeadActive_counterexample_historical

-- S2.2 (Stage 2): the lock lemmas — creation only by the
-- lock holder (with the step's exact chain effect),
-- preservation of the strengthened chain invariant
-- `LockInv` and its reachability corollary, commit-order
-- agreement along each chain, deleter-after-creator, the
-- adopted chain csn-monotonicity (`Model.ChainCsnMonotone`,
-- corrected form) at reachable states, and the pinned
-- falsification of the S0.3 strict statement
-- (`Model.ChainCsnMonotone_strict`).
#print axioms Model.applyWrite_lock_and_effect
#print axioms Model.lockInv_step
#print axioms Model.lockInv_of_execution
#print axioms Model.commit_order_agrees
#print axioms Model.commit_order_agrees_of_reachable
#print axioms Model.deleter_commits_after_creator
#print axioms Model.deleter_commits_after_creator_of_reachable
#print axioms Model.chainCsnMonotone_of_reachable
#print axioms Model.chainCsnMonotone_falsified

-- S1.4 (Stage 1): the segmented valid prefix — every scan
-- stop is explained by one of the five stop conditions, and
-- the accepted records tile the prefix (record-prefix and
-- maximality).
#print axioms ValidPrefix.scanStep_stop_condition
#print axioms ValidPrefix.reaches_tiling
#print axioms ValidPrefix.segLog_validPrefix

-- S1.6 (Stage 1, F-10): the spliceSpans tie — the model
-- function is the implementation function, the general
-- splice law, the diff assembly tie, and the forward /
-- backward diff laws.
#print axioms SpliceTie.spliceSpans_eq_model
#print axioms SpliceTie.splice_law
#print axioms SpliceTie.diffPageSpans_eq
#print axioms SpliceTie.diff_forward
#print axioms SpliceTie.diff_backward

-- S1.3 (Stage 1): the LogRecord codec tie — the body
-- evaluation for every record kind, the framing/prefix
-- lemma, and the decode-after-encode round trip on
-- well-formed records.
#print axioms JomoDB.Proofs.decodeBody_eval
#print axioms JomoDB.Proofs.decodeRecord?_framing
#print axioms JomoDB.Proofs.decodeLogRecord_roundtrip

-- S1.5 (Stage 1): the MetaPage round trip, the A/B
-- selection law (both-valid and one-sided forms), and the
-- tree-page seal/verify checksum law.
#print axioms JomoDB.Proofs.decodeMetaPage_encodeMetaPage
#print axioms JomoDB.Proofs.selectMetaPage_encode_encode
#print axioms JomoDB.Proofs.selectMetaPage_encode_error
#print axioms JomoDB.Proofs.selectMetaPage_error_encode
#print axioms JomoDB.Proofs.verifyChecksum_sealChecksum

-- S2.3 (Stage 2): visibility = `stateAt` — the get/scan
-- label observations are the §3.2 function of the
-- pre-state; the read-your-writes decomposition of
-- `readKey` into the bystander content `stateAt` at the
-- reader's snapshot overlaid with its own staged writes
-- (and the untouched-chain special case); the anchor
-- agreement between `P1.walkChain` and `visibleVersion`,
-- in the visible, tombstone, and exhaustion forms and as
-- `P1.mkRead` records it; and the definitional tie of
-- `stateAt` to `P2Statement`'s committed-content function.
#print axioms Model.get_observation
#print axioms Model.scan_observation
#print axioms Model.readKey_decomp
#print axioms Model.readKey_eq_stateAtKey
#print axioms walkV_walkChain_agree
#print axioms walkChain_visibleVersion_agree
#print axioms walkChain_anchor_visible
#print axioms walkChain_anchor_absent
#print axioms walkChain_anchor_exhausted
#print axioms mkRead_visible
#print axioms contentAt_eq_stateAt
