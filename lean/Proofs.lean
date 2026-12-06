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

-- Stage 1 pure ties, byte/CRC layer (TODO-PROOF S1.2): the
-- Bytes/Crc lemma files copied-adapted from the original port
-- (OD-P6, provenance notes in the files), including the CRC-32C
-- test vector proved by the symbolic table-entry method.
import Proofs.Bytes
import Proofs.Crc
import Proofs.CrcVector

-- The segmented valid prefix (plan §4.1/§6.2; TODO-PROOF
-- S1.4): the byte-level scanner over the segment model, its
-- five stop conditions (six constructors), and the record
-- prefix theorem — the byte-level refinement of the abstract
-- `validPrefix` in Proofs/P2Statement (connection: Stage 4).
import Proofs.ValidPrefix

-- The spliceSpans tie (plan §4.1 F-10; TODO-PROOF S1.6,
-- mandatory): the model's page-effect function is the
-- implementation's `PageDiff.spliceSpans`, with the general
-- splice law and the forward/backward diff laws for
-- `diffPageSpans`.
import Proofs.SpliceTie

-- The P1 execution model (plan §3.1–§3.2; TODO-PROOF S0.3):
-- finite association-list state, the FCW-guarded step
-- function, the visibility function, both `dropOutcome` arms.
import Proofs.Model

-- State well-formedness and its preservation (plan §6.1.1;
-- TODO-PROOF S2.1): the predicate over `Model.State`, its
-- preservation under every label, the reachability
-- corollary — and the pinned counterexample recording
-- that design invariant 4 is not preserved by the model
-- as formalised (ID reuse after `dropOutcome`; see the
-- module's blocker record).
import Proofs.WellFormed

-- The lock lemmas (plan §6.1.2; TODO-PROOF S2.2): creation
-- only by the lock holder, the strengthened chain invariant
-- `LockInv` (all-pairs commit-order facts plus the csn
-- bound) and its preservation, commit-order agreement along
-- each chain, deleter-after-creator, and chain
-- csn-monotonicity — the S0.3 strict statement is pinned
-- there as falsified (same-creator adjacent pairs, with
-- the counterexample execution kernel-checked), and the
-- corrected form, adopted as `Model.ChainCsnMonotone`
-- (Ryo's decision, 2026-12-06), is proved there at every
-- reachable state.
import Proofs.LockLemmas

-- The serialization graph of an execution and Theorem P1,
-- stated (plan §3.3; TODO-PROOF S0.5): Bool edge predicates
-- computed by replaying the execution, dangerous structures,
-- the WriteSkew/ReadSkew classification predicates.
import Proofs.P1Statement
-- The graph layer (plan §6.4 F-1; TODO-PROOF S3.1): paths
-- and cycles as vertex lists with wrap-around adjacency —
-- `pathOk` concatenation/decomposition, `cycOk` proved
-- equal to `P1.adjWrapOk`, rotation invariance, the
-- predecessor/successor (cyclic-triple) extraction at a
-- cycle vertex, and least-csn extraction over a cycle's
-- vertex list (`P1.IsCycle.least_csn_neighbors`, the first
-- step of the §6.1.6 first-committer argument).
import Proofs.Graph


-- The minimal writer/crash durable model for P2 (plan §4.1;
-- TODO-PROOF S0.6): durable segments + flush frontier, the
-- A/B meta copies with publish-torn, landed-or-absent page
-- write-back (the F-11 decision, recorded in the module).
import Proofs.Durable

-- The exhaustive cycle-form pinning search over tiny
-- executions (plan §3.3; TODO-PROOF S0.4): BFS machinery
-- over (state, id chains, facts) nodes with the FCW guard
-- in force, its scope record, and the canonical
-- visited-state key. The BFS itself runs in a compiled
-- scratch driver; this module is the pure machinery.
import Proofs.Search

-- The three pinned Stage 0 artefacts (plan §3.3;
-- TODO-PROOF S0.4): the write-skew execution (positive)
-- and the interposition 2-cycle and chained 4-cycle as
-- negative artefacts — guard-blocked label lists, retained
-- as the regression record of the pre-FCW falsifications.
import Proofs.Pinning

-- The valid prefix, the committed content of a prefix, and
-- Theorem P2-det, stated (plan §4.1; TODO-PROOF S0.7): the
-- statement spans the two models — the durable model owns
-- the log and failure event F, the runtime model owns the
-- content and the visibility function — joined by a link
-- predicate; the lagging-meta probe of plan §5.3 (iii) is
-- pinned there.
import Proofs.P2Statement

-- The LogRecord codec tie (plan §6.2 item 1; TODO-PROOF
-- S1.3): decode after encode is the identity on well-formed
-- records, per record kind, with the framing/prefix lemma —
-- decoding a stream reads exactly one record and leaves the
-- rest of the stream untouched.
import Proofs.LogRecordTie

-- The MetaPage codec tie and the tree-page checksum law
-- (plan §6.2 item 2, F-17; TODO-PROOF S1.5): the MetaPage
-- encode/decode round trip, the A/B selection law, and
-- seal-then-verify for tree pages.
import Proofs.MetaPageTie

-- Visibility = `stateAt` (plan §6.1.3; TODO-PROOF S2.3):
-- get/scan labels observe exactly the §3.2 visibility
-- function of the pre-state; that function is the
-- bystander content `stateAt` at the reader's snapshot
-- overlaid with the reader's own staged writes; and
-- `P1Statement`'s `walkChain` anchor is the version
-- `visibleVersion`'s walk stops at, in both the visible
-- and the tombstone case. `stateAt` is definitionally
-- `P2Statement`'s committed-content function.
import Proofs.Visibility

-- Publication ordering and the horizon lemma (plan
-- §6.1.4; TODO-PROOF S2.4): a commit whose csn is at or
-- below a later-beginning transaction's snapshot precedes
-- that transaction's begin step in the execution;
-- `dropOutcome` preserves every active transaction's
-- answers in both arms (committed: the dropped csn is
-- below every active snapshot's horizon; aborted: the
-- erased versions were never visible); and S2.3's genesis
-- side hypothesis is discharged at reachable states, so
-- the visibility decomposition is unconditional there.
import Proofs.Publication

-- The edge / commit-order facts (plan §6.1.5; TODO-PROOF
-- S3.2): for the FCW-guarded model, a wr edge implies
-- `csn(a) ≤ S(b)`; a ww edge implies `csn(a) ≤ S(b)`
-- (the FCW guard fact) and `csn(a) < csn(b)`; an rw edge
-- implies `S(a) < csn(b)` across the amended definition's
-- read-side shapes (next-after-anchor, the
-- anchorVisible-gated deleter arm, absent anchor, scan);
-- and no interposition edge exists.
import Proofs.EdgeFacts

-- The non-vacuity exhibits (plan §3.3, §6.1 item 7;
-- TODO-PROOF S3.4, exhibit half): the canonical write-skew
-- execution classified as `IsWriteSkew`; a constructed
-- 3-cycle of rw antidependencies classified as
-- `IsReadSkew` (no ReadSkew-branch execution is pinned by
-- the S0.4 record, so this one is constructed in Stage 3);
-- and the S0.4 interposition artefacts re-checked as
-- negative exhibits — not executions of the guarded model,
-- and no cycles of the amended graph. The classification
-- proof and Theorem P1's assembly are S3.4's other half,
-- in `Proofs/Classification.lean` below.
import Proofs.Exhibits

-- The P1 cycle theorem (plan §6.1.6; TODO-PROOF S3.3):
-- every cycle in `G(E)` contains a dangerous structure,
-- by the first-committer argument assembled from S3.1's
-- least-csn extraction and S3.2's edge facts, plus the
-- self-snapshot fact `S(T) < csn(T)` for a vertex,
-- proved there by a lockstep trace induction.
import Proofs.CycleTheorem

-- The anomaly classification and the final assembly of
-- Theorem P1 (plan §3.3, §6.1 item 7; TODO-PROOF S3.4):
-- every dangerous structure is a write skew or a read
-- skew (case split on the write-skew shape), every cycle
-- therefore contains a classified dangerous structure,
-- both branches are inhabited by the Exhibits witnesses,
-- and `P1.theorem_P1` assembles the frozen headline, the
-- classified per-cycle form, and the non-vacuity
-- witnesses into the plan's final form.
import Proofs.Classification

-- Truncation safety (plan §6.2 item 3; TODO-PROOF
-- S4.2): from the §5.1 bound's three terms — the
-- retained stream from `redoStart`, from `B`, and from
-- each ATT snapshot entry's first LSN on is exactly the
-- original stream, so redo, analysis, and undo keep
-- every record they need; no record at an index ≥ the
-- bound is deleted, and the last completed checkpoint
-- survives. The checkpoint snapshot is reduced to its
-- three numeric components (`CkptBound`) pending
-- S4.1's full writer model, from which it is to be
-- projected at integration.
import Proofs.Truncation

-- Stage 4 (S4.1): the full durable model extending
-- S0.6 (checkpoint / truncation / publish / open steps
-- over the durable state) and the F8 writer-side
-- durability invariant, proved initially and preserved
-- by every step including open/recovery steps.
import Proofs.DurableInv

-- Stage 4 (S4.3): analysis correctness (plan §6.2.4,
-- §6.5). The analysis pass is defined here over the
-- implementation's decoded record type (the tree had
-- no record-level analysis pass): the fold over the
-- valid prefix yields the true ATT/DPT, characterised
-- entry-wise — ATT through each transaction's current
-- incarnation (records after its last `end`), DPT as
-- each page's first touching record. Adoption of a
-- checkpoint snapshot is exact on true entries (under
-- the log well-formedness `NoWriteAfterAbort`), the
-- seeded scan from the snapshot's BeginCheckpoint
-- position yields the true tables, and the §6.5
-- reconstruction (seed from the last EndCheckpoint,
-- or the empty seed) is exact.
import Proofs.Analysis

-- The redo composition law (plan §6.2 item 5, first
-- half; TODO-PROOF S4.4a): the fold of the per-record
-- physiological redo effects (span splices via the tied
-- `spliceSpans`, full-page-image installs) over a prefix
-- equals the prefix's semantic write effect per page —
-- stated as off-stamp agreement with the semantic
-- chain's final image plus the stamp law (the last
-- touching record's LSN), the exact-equality form being
-- false via a trailing page-image install. The gated
-- application to the durable pages is S4.4b.
import Proofs.RedoCompose

-- Stage 4 (S4.5): undo correctness and termination
-- (plan §6.2 item 6) — the prev-LSN/CLR chain walk
-- from a loser's ATT undo pointer visits exactly the
-- loser's uncompensated update records, in reverse
-- order, down to its first record, and terminates.
import Proofs.Undo

-- Redo = repeat history (plan §6.2 item 5, second
-- half; TODO-PROOF S4.4b): the gated redo pass (a
-- record applies only when its LSN exceeds the page's
-- current stamp) over the valid prefix, started from
-- the durable pages, reproduces the pages the
-- execution produced — exact equality at each page:
-- the gate plus the durable-cut stamp discipline
-- identify the durable image with the ungated fold's
-- cut image, and open the gate at every later touching
-- record. Plus the DPT/recLSN bridge: starting the
-- gated scan at a page's DPT recLSN instead of the
-- prefix start changes nothing at that page.
import Proofs.RedoHistory

-- Recovery = committed content (plan §6.2 item 7;
-- TODO-PROOF S4.6a): the composition step. Outcome:
-- the S0.7 headline `P2DetStatement` is FALSIFIED as
-- stated, by pinned kernel-checked counterexamples —
-- a transaction that commits after the prefix and then
-- has its outcome dropped reads as committed-at-0 in
-- the final status table, which the RHS reads at the
-- prefix cut (creator and deleter arms); the no-loss
-- corollary falls to the same witness. The repair is a
-- statement-level decision, recorded in the module
-- header; S4.3–S4.5's byte-level results are
-- unaffected.
import Proofs.Recovery

-- The OD-P8 repair (R2): Theorem P2-det restated against
-- the prefix-time committed set (plan §4.1 and its
-- Correction note). The corrected right-hand side reads
-- the state the prefix's own steps produce — the
-- transactions with a Commit record in the prefix —
-- through the visibility function at the prefix cut;
-- the falsified S0.7 definitions stay frozen in
-- P2Statement as the falsification record. The corrected
-- no-loss corollary (S4.6c's target) is stated here too.
import Proofs.P2Corrected

-- The S4.6a composition, repaired form: recovery equals
-- the corrected committed content. The loser-erasure
-- fold of the recovery route agrees, key by key, with
-- the prefix-time visibility reading (the content-level
-- undo clause deferred by S4.5, at the model's semantic
-- level); the Recovery counterexamples are re-run
-- against the corrected RHS and agree.
import Proofs.RecoveryEq

-- Stage 4 support (snapshot payloads): the extended
-- writer model that layers ghost full-record streams
-- onto S4.1's `WState`, so that a published
-- EndCheckpoint record carries its ATT/DPT snapshot —
-- determined at the checkpoint step as the analysis
-- fold's true tables of the stream up to the Begin
-- position (`ckptRecord`). The extended invariant is
-- preserved by every step, and S4.3's lookup-level
-- snapshot-correctness hypothesis is discharged for
-- every checkpoint the extended model publishes: in
-- global index space in general, and in the retained
-- log's own index space (S4.3's exact form) when
-- nothing has been truncated away.
import Proofs.SnapshotModel

-- S4.6c: the no-loss corollary, corrected form
-- (OD-P8/R2). From the corrected headline plus a
-- two-cut walk lemma over the prefix-time state:
-- content read at the checkpoint cut survives at the
-- commit cut, unless a transaction committed inside
-- the window between the cuts superseded it (a newer
-- version, or a delete mark that newly applies).
import Proofs.NoLoss

-- Failure characterisation (plan §6.2 item 8; S4.7):
-- model `open` fails on a durable state iff event F —
-- at the durable-state level (the §6.5 ladder against
-- `selectedMeta` and the retained segments) and at the
-- extended model's step level (no open step enabled),
-- with the no-publish-in-flight side condition of the
-- step level pinned by a counterexample and discharged
-- for post-crash states.
import Proofs.FailureChar

-- Stage 4 (S4.6b): idempotence — crash during recovery.
-- The naive reading (feeding a crashed recovery's CLR
-- appends to the semantic route through the redo
-- classification, under which a CLR's Durable image is
-- an update record) is falsified and pinned; the
-- headline is proved in the route's own classification
-- (recovery appends are bookkeeping: the runtime model
-- produces no recovery records), composed with S4.6a,
-- and the mechanism is proved at the record level
-- (ended losers drop out of the ATT; the walk over the
-- extended stream is the original walk; a partial
-- loser's resume pointer is where the crashed walk
-- stopped).
import Proofs.Idempotence

-- Stage 5 (S5.1): the probability deliverable per
-- OD-P1 Option A — the unreachability corollary (event
-- F cannot occur at any state the writer can produce,
-- composed from S4.1's reachability headline and
-- S4.7's failure characterisation) and the crash-window
-- enumeration (meta publish, truncation, recovery
-- itself — each safe by a named proved result;
-- fresh-database creation — out of scope, no checkpoint
-- completed). Boundary: probability 1 within the model;
-- no OD-P1 option yields an unconditional proved
-- "≥ 99 %" (plan §4.2).
import Proofs.Probability

-- S6.1: torn pages and FPI coverage.
import Proofs.TornPages

-- S6.2: recovery with torn pages — the case-1 verdict,
-- the trichotomy, the failure characterisation, and the
-- restricted P2-det headline.
import Proofs.TornRecovery
