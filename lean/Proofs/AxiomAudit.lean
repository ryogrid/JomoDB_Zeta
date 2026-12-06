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
import Proofs.Publication
import Proofs.Graph
import Proofs.EdgeFacts
import Proofs.Exhibits
import Proofs.CycleTheorem
import Proofs.Classification
import Proofs.Truncation
import Proofs.DurableInv
import Proofs.Analysis
import Proofs.RedoCompose
import Proofs.Undo
import Proofs.RedoHistory
import Proofs.Recovery
import Proofs.P2Corrected
import Proofs.RecoveryEq
import Proofs.SnapshotModel
import Proofs.NoLoss
import Proofs.FailureChar
import Proofs.Idempotence
import Proofs.Probability
import Proofs.TornPages
import Proofs.TornRecovery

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

-- S2.4 (Stage 2): publication ordering and the horizon
-- lemma (plan §6.1.4). Publication is the linearization
-- point: a commit whose csn is at or below a
-- later-beginning transaction's snapshot precedes that
-- transaction's begin step — at the begin step itself
-- (`publication_ordering`: the committed status already
-- holds in the pre-begin state) and as a step-order
-- fact about the execution's label list
-- (`commit_precedes_begin`). The supporting frame
-- theory: the per-step `statusOf` specification, the
-- backward committed-status run lemma, the
-- commit-inside-a-run csn bound, snapshot framing for a
-- continuously active transaction, persistence of
-- non-activity, `commitSeq`/burned monotonicity, the
-- sentinel never being burned, and well-formedness of
-- execution states. The horizon lemma: the horizon is
-- at or below every registered (active) snapshot, and
-- erasing an outcome — `dropOutcome`'s `clearStatus`
-- successor — preserves every walk, hence every active
-- transaction's `readKey`/`scanResult` answers and the
-- bystander `stateAtKey`/`stateAt` content, in both
-- arms (committed: the walk tests agree between
-- `committed csn` below the bound and `unknown`;
-- aborted: the walk never queries the erased outcome),
-- with the step itself decomposed into its two arms.
-- Finally, S2.3's genesis side hypothesis is discharged
-- at reachable states (the sentinel has no status entry
-- there), making the visibility decomposition
-- unconditional on executions.
#print axioms Model.publication_ordering
#print axioms Model.commit_precedes_begin
#print axioms Model.statusOf_step_spec
#print axioms Model.statusOf_committed_back_run
#print axioms Model.commit_mem_csn_gt
#print axioms Model.snapshotOf_frame_run_of_active
#print axioms Model.statusOf_ne_active_run
#print axioms Model.commitSeq_mono_run
#print axioms Model.burned_mono_run
#print axioms Model.zero_not_burned_of_execution
#print axioms Model.wf_of_execution
#print axioms Model.horizon_le_snapshotOf
#print axioms Model.visibleVersion_aremove_committed
#print axioms Model.visibleVersion_aremove_aborted
#print axioms Model.readKey_clearStatus_committed
#print axioms Model.readKey_clearStatus_aborted
#print axioms Model.scanResult_clearStatus_committed
#print axioms Model.scanResult_clearStatus_aborted
#print axioms Model.stateAtKey_clearStatus_committed
#print axioms Model.stateAtKey_clearStatus_aborted
#print axioms Model.stateAt_clearStatus_committed
#print axioms Model.stateAt_clearStatus_aborted
#print axioms Model.dropOutcome_succ
#print axioms Model.answers_dropOutcome_committed
#print axioms Model.answers_dropOutcome_aborted
#print axioms Model.statusOf_zero_of_reachable
#print axioms Model.creatorCommittedLE_zero_of_reachable
#print axioms Model.readKey_decomp_of_reachable
#print axioms Model.readKey_eq_stateAtKey_of_reachable

-- S3.1 (Stage 3): the graph layer (plan §6.4 F-1) —
-- path concatenation/decomposition over vertex lists,
-- `wrapOk` identified with `P1.adjWrapOk.go`, `cycOk`
-- proved equal to `P1.adjWrapOk` and characterised by
-- head/middle/last decomposition, rotation invariance of
-- cycles (in both forms), the predecessor/successor
-- cyclic-triple extraction at a cycle vertex, the
-- least-element extraction, and its least-csn
-- specialisations for cycles of `G(E)` — including
-- `P1.IsCycle.least_csn_neighbors`, the first step of
-- the §6.1.6 first-committer argument.
#print axioms Graph.pathOk_append
#print axioms Graph.pathOk_append_left
#print axioms Graph.pathOk_append_right
#print axioms Graph.pathOk_adj_of_append_pair
#print axioms Graph.wrapOk_eq_go
#print axioms Graph.wrapOk_append_singleton
#print axioms Graph.cycOk_eq_adjWrapOk
#print axioms Graph.cycOk_iff_exists
#print axioms Graph.cycOk_rotate_append
#print axioms Graph.adjWrapOk_rotate_append
#print axioms Graph.cycOk_neighbors_triple
#print axioms Graph.exists_min
#print axioms P1.exists_least_csn
#print axioms P1.IsCycle.least_csn
#print axioms P1.IsCycle.exists_split_least_csn
#print axioms P1.IsCycle.least_csn_neighbors

-- S3.2 (Stage 3): the edge / commit-order facts of
-- §6.1.5 — (W), (WW) with its (FCW) guard half, (RW)
-- across the amended definition's shapes, and the
-- non-existence of interposition edges in the guarded
-- model.
#print axioms EdgeFacts.wr_csn_le_snap
#print axioms EdgeFacts.ww_facts
#print axioms EdgeFacts.ww_csn_le_snap
#print axioms EdgeFacts.ww_csn_lt
#print axioms EdgeFacts.rw_snap_lt_csn
#print axioms EdgeFacts.no_interposition

-- S3.4 (Stage 3, exhibit half): the non-vacuity exhibits
-- of plan §6.1 item 7 — the write-skew classification of
-- the canonical execution, the constructed ReadSkew
-- 3-cycle and its non-shape proof, and the negative
-- re-checks of the S0.4 interposition artefacts (not
-- guarded-model executions; no amended-graph cycles).
-- (The classification proof and Theorem P1's assembly
-- are the S3.4 classification block below.)
#print axioms Exhibits.writeSkew_shape
#print axioms Exhibits.writeSkew_isWriteSkew
#print axioms Exhibits.readSkew_isExecution
#print axioms Exhibits.readSkew_numbers
#print axioms Exhibits.readSkew_graph
#print axioms Exhibits.readSkew_cycle
#print axioms Exhibits.readSkew_dangerous
#print axioms Exhibits.readSkew_not_writeSkewShape
#print axioms Exhibits.readSkew_isReadSkew
#print axioms Exhibits.interp_not_execution
#print axioms Exhibits.interp_noCycle
#print axioms Exhibits.chain_not_execution
#print axioms Exhibits.chain_noCycle
#print axioms Exhibits.falsify_negative

-- S3.3 (Stage 3): the P1 cycle theorem (plan §6.1.6) —
-- every cycle in `G(E)` contains a dangerous structure,
-- by the first-committer argument; with the
-- self-snapshot fact `S(T) < csn(T)` for a vertex and
-- the assembled per-cycle form of the frozen
-- `P1.P1Statement`.
#print axioms P1.snapOf_lt_csnOf_of_vertex
#print axioms P1.cycle_has_dangerous_structure
#print axioms P1.cycle_theorem_full

-- S3.4 (Stage 3, classification half): the anomaly
-- classification (plan §6.1 item 7) — every dangerous
-- structure is a write skew or a read skew — its
-- per-cycle form, the two non-vacuity witnesses, and
-- Theorem P1 assembled in the plan's final form
-- (`P1.theorem_P1`: the frozen headline, the classified
-- per-cycle form, and both branches inhabited).
#print axioms P1.dangerous_structure_classified
#print axioms P1.cycle_has_classified_dangerous_structure
#print axioms P1.writeSkew_inhabited
#print axioms P1.readSkew_inhabited
#print axioms P1.theorem_P1

-- S4.2 (Stage 4): truncation safety (plan §6.2 item 3)
-- — the §5.1 bound's three terms (redo / analysis /
-- ATT), the master suffix-preservation fact and the
-- per-record retention fact it instantiates, the
-- survival of the checkpoint's own End record and of
-- the last completed checkpoint, the valid-prefix
-- form, and the current segment's retention.
#print axioms Truncation.boundOf_le_redoStart
#print axioms Truncation.boundOf_le_beginLsn
#print axioms Truncation.boundOf_le_attFirst
#print axioms Truncation.boundOf_le_end
#print axioms Truncation.truncate_durableRecs
#print axioms Truncation.deleted_stream
#print axioms Truncation.suffix_from_term
#print axioms Truncation.record_kept
#print axioms Truncation.record_mem_of_ge_bound
#print axioms Truncation.redo_suffix_preserved
#print axioms Truncation.analysis_suffix_preserved
#print axioms Truncation.begin_record_kept
#print axioms Truncation.undo_suffix_preserved
#print axioms Truncation.end_record_kept
#print axioms Truncation.lastCompletedCheckpoint_kept
#print axioms Truncation.truncate_validPrefix
#print axioms Truncation.validPrefix_suffix_preserved
#print axioms Truncation.truncate_segs_nonempty
#print axioms Truncation.current_segment_kept

-- S4.1 (Stage 4): the F8 writer-side durability
-- invariant — the base case, per-step preservation,
-- and the reachability headline, with the plan-facing
-- projections (a valid meta copy always exists; the
-- loaded-from copy is never the next publish target;
-- the WAL rule in global form; the last truncating
-- checkpoint's EndCheckpoint retained; the deleted
-- count bounded by the licensing bound).
#print axioms DurableInv.f8_initial
#print axioms DurableInv.f8_step
#print axioms DurableInv.f8_of_execution
#print axioms DurableInv.f8_valid_meta
#print axioms DurableInv.f8_publish_target_ne_loaded
#print axioms DurableInv.f8_wal
#print axioms DurableInv.f8_lastTrunc_retained
#print axioms DurableInv.f8_deleted_le_bound

-- S4.3 (Stage 4): analysis correctness — the master
-- scan lemma, the true ATT/DPT characterisations, the
-- loser clause, adoption exactness, the seeded scan,
-- and the §6.5 reconstruction.
#print axioms Analysis.scanFrom_eq_trueTables
#print axioms Analysis.att_eq
#print axioms Analysis.att_present_iff
#print axioms Analysis.att_firstLsn
#print axioms Analysis.att_lastLsn
#print axioms Analysis.att_status_of_lastStatus_some
#print axioms Analysis.att_status_of_lastStatus_none
#print axioms Analysis.att_undoNext_of_lastStatus_some
#print axioms Analysis.att_undoNext_of_lastStatus_none
#print axioms Analysis.att_loser_iff
#print axioms Analysis.dpt_eq_firstTouch
#print axioms Analysis.dpt_present_iff
#print axioms Analysis.dpt_minimal
#print axioms Analysis.adoptEntry_of_true
#print axioms Analysis.seeded_scan_att_eq_true
#print axioms Analysis.seeded_scan_dpt_eq_true
#print axioms Analysis.reconstruction_att_eq_true
#print axioms Analysis.reconstruction_dpt_eq_true
#print axioms Analysis.reconstruction_no_ckpt

-- S4.4a (Stage 4): the redo composition law (plan
-- §6.2 item 5, first half) — the headline fold/chain
-- composition, the weakened splice law it rests on,
-- the diff package for the producer's spans, and the
-- per-record step lemmas (span records, full-page-image
-- records, and the store-level step at a touching
-- record).
#print axioms RedoCompose.redoFold_composition
#print axioms RedoCompose.splice_weak_law
#print axioms RedoCompose.diffSpansOK
#print axioms RedoCompose.redoEffect_span
#print axioms RedoCompose.redoEffect_fpi
#print axioms RedoCompose.redoStep_touch

-- S4.5 (Stage 4): undo correctness and termination
-- (plan §6.2 item 6) — the chain specification engine,
-- the headline consequences (bounds, tx-ownership,
-- reverse order, no duplicates, length bound, the
-- chain's end, nothing uncompensated below the end,
-- exactness), and the ATT start-pointer discharge.
#print axioms Undo.chain_spec
#print axioms Undo.undoChain_terminates
#print axioms Undo.undoChain_mem_bounds
#print axioms Undo.undoChain_mem_txId
#print axioms Undo.undoChain_pairwise_gt
#print axioms Undo.undoChain_nodup
#print axioms Undo.undoChain_length_le
#print axioms Undo.undoChain_end
#print axioms Undo.undoChain_below_end_compensated
#print axioms Undo.undoChain_update_mem_iff
#print axioms Undo.start_ok_of_att

-- S4.4b (Stage 4): redo = repeat history (plan
-- §6.2 item 5, second half) — the exact repeat-history
-- theorem and its content corollary, the two phase
-- lemmas (gate closed over the pre-cut segment; gated
-- and ungated folds tracking over the post-cut
-- segment), the chain determinism lemma the bridge
-- rests on, and the DPT/recLSN bridge itself.
#print axioms RedoHistory.redo_repeat_history
#print axioms RedoHistory.redo_repeat_history_content
#print axioms RedoHistory.gatedFold_eq_redoFold_at
#print axioms RedoHistory.gatedFold_eq_of_gate_closed
#print axioms RedoHistory.MatchesFrom.agree_targets
#print axioms RedoHistory.gatedFold_from_recLsn

-- S4.6a (Stage 4): recovery = committed content (plan
-- §6.2 item 7) — FALSIFIED as stated at S0.7: the
-- pinned counterexamples (creator arm, deleter arm),
-- the falsification engine, the computed facts the
-- creator arm rests on, the no-loss corollary's
-- falsification, and the load-bearing-step pin (the
-- two sides agree without the `dropOutcome` step).
#print axioms Recovery.cex_compute
#print axioms Recovery.cex_facts
#print axioms Recovery.p2Det_falsified_of
#print axioms Recovery.p2Det_falsified
#print axioms Recovery.noLoss_falsified
#print axioms Recovery.del_compute
#print axioms Recovery.p2Det_falsified_deleter
#print axioms Recovery.noDrop_agrees

-- S4.6a repair (OD-P8 = R2): the corrected headline —
-- recovered content = prefix-time committed content —
-- proved in full, and the two falsification witnesses
-- plus the no-drop control re-run against the corrected
-- RHS (all three agree).
#print axioms RecoveryEq.p2Det_corrected
#print axioms RecoveryEq.recovered_eq
#print axioms RecoveryEq.cex_agrees'
#print axioms RecoveryEq.del_agrees'
#print axioms RecoveryEq.nd_agrees'

-- the seeded-scan corollaries).
#print axioms SnapshotModel.snapCorrect_ckptRecord
#print axioms SnapshotModel.xinv_of_execution
#print axioms SnapshotModel.snapCorrect_global
#print axioms SnapshotModel.snapshot_correct_of_named
#print axioms SnapshotModel.snapshot_correct_of_execution
#print axioms SnapshotModel.snapshot_correct_retained
#print axioms SnapshotModel.seeded_scan_att_of_named
#print axioms SnapshotModel.seeded_scan_dpt_of_named

-- S4.6c (Stage 4): the no-loss corollary, corrected
-- form — the headline, its two-cut walk lemma, and the
-- supporting cut-order and membership facts.
#print axioms NoLoss.noLoss_corrected
#print axioms NoLoss.walk_supersede
#print axioms NoLoss.mem_contentAt
#print axioms NoLoss.checkpointCut_le_commitCut

-- S4.7 (Stage 4): failure characterisation (plan
-- §6.2 item 8) — `open` fails iff event F: the ladder
-- form over durable states, the step-level iff under
-- the no-publish-in-flight condition, the unconditional
-- F → failure direction, the constructive rung-2 open
-- execution, the condition's necessity counterexample,
-- its post-crash discharge, and the F8 corollary.
#print axioms FailureChar.failureEventF_iff
#print axioms FailureChar.ladderSucceeds_iff
#print axioms FailureChar.openRung1_enabled
#print axioms FailureChar.openRung2_enabled
#print axioms FailureChar.open_fails_of_F
#print axioms FailureChar.open_begins_of_not_F
#print axioms FailureChar.open_fails_iff
#print axioms FailureChar.open_begins_iff_ladder
#print axioms FailureChar.rung2_recovery_execution
#print axioms FailureChar.pubWitness_counterexample
#print axioms FailureChar.isPublishing_of_crash
#print axioms FailureChar.open_begins_of_F8

-- S4.6b: idempotence — crash during recovery. The
-- semantic headline (recovery of the post-crash prefix
-- = the original prefix's committed content, R2
-- reading), its packaged statement form, the combined
-- headline over the record-level crashed-recovery
-- predicate, the pinned falsification of the naive
-- (redo-classification) reading, and the two mechanism
-- theorems: drop-out of a fully processed loser, and
-- resume of a partially undone loser.
#print axioms Idempotence.recovery_idempotent_content
#print axioms Idempotence.idempotence_statement
#print axioms Idempotence.recoveredContent_idem
#print axioms Idempotence.recovery_idempotent_of_crashed
#print axioms Idempotence.naive_falsified
#print axioms Idempotence.dropout_of_crashed
#print axioms Idempotence.resume_of_crashed

-- S5.1: the probability deliverable per OD-P1
-- Option A — the unreachability corollary in its
-- durable-state form, its step-level form, the
-- reachability headline, the packaged "recovery always
-- begins" form, and the initial state.
#print axioms Probability.not_F_of_open_begins
#print axioms Probability.f_unreachable_of_F8
#print axioms Probability.f_unreachable_of_F8_via_open
#print axioms Probability.f_unreachable
#print axioms Probability.open_begins_at_reachable
#print axioms Probability.recovery_always_begins
#print axioms Probability.f_unreachable_initial

-- S6.1: torn pages and FPI coverage — the invariant
-- over the extended model, the four strongest-true-form
-- headlines, and the pinned falsification of the
-- commissioned coverage form.
#print axioms TornPages.t_inv_initial
#print axioms TornPages.t_inv_step
#print axioms TornPages.t_inv_of_execution
#print axioms TornPages.epoch_first_touch
#print axioms TornPages.anaRecLsn_retained
#print axioms TornPages.coverage_of_fpi_at_recLsn
#print axioms TornPages.span_shape
#print axioms TornPages.naive_coverage_falsified
#print axioms TornPages.gamma_torn_uncovered
#print axioms TornPages.alpha_torn_uncovered

-- S6.2: recovery with torn pages — the pinned case-1
-- witness, the coverage trichotomy, the failure
-- characterisation, the insufficiency of the naive
-- restricted condition, and the restricted headline.
#print axioms TornRecovery.delta_torn_absent
#print axioms TornRecovery.deltaMid_torn_covered
#print axioms TornRecovery.delta_notF
#print axioms TornRecovery.covered_false_iff_span
#print axioms TornRecovery.torn_cases
#print axioms TornRecovery.absent_torn_not_repaired
#print axioms TornRecovery.openFailsT_iff_covered_form
#print axioms TornRecovery.openFailsT_iff_F_of_all_fpi
#print axioms TornRecovery.naive_restricted_condition_insufficient
#print axioms TornRecovery.p2Det_torn_restricted
