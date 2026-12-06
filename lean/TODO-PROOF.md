# JomoDB_Zeta — proof TODO

Formal verification of the two properties Ryo commissioned on
2026-12-04, against the model of the design semantics defined in
PROOF-PLAN.md (revised after two independent reviews; §9 of the
plan is the revision record):

- **P1 (isolation).** Serializability is guaranteed except for
  snapshot isolation's write skew and read skew.
- **P2 (recovery).** At any crash timing, recovery of the system
  state up to the last completed checkpoint is possible in most
  cases (≥ 99 % probability). The FSM is regenerable and is not
  a recovery target.

Progress is managed in this file: one task (or a few small ones)
per commit, each commit pushed with the checkbox ticked. Stage
gates close with the axiom audit (`#print axioms`) re-run and
the proven/unproven boundary (plan §5.2) refreshed below.

Discipline (inherited from the original JomoDB port): no
`sorry` anywhere in `Proofs/`; the falsification protocol —
if a stated claim turns out false for the model, pin an
executable counterexample, prove the strongest true
restatement, and record both here for Ryo's decision; never
patch the model to hide an implementation discrepancy (if the
test-suite port finds implementation bugs, fixes land in the
implementation first and are reflected here afterwards, per
Ryo's instruction).

Toolchain: leanprover/lean4:v4.36.0, Lean core only (no
Mathlib/Batteries). Build with `lake build` in this directory.

## Falsified originals (recorded before any proving)

- **P1, commissioned form** — "every cycle in the serialization
  graph contains a dangerous structure (two consecutive rw
  antidependencies whose third transaction commits first)".
  FALSIFIED for the pre-FCW design (plan review, semantics
  F1): design `01` §2's interposition execution — T1 reads
  `k = 10` from its snapshot, T2 commits `k = 100`, T1
  supersedes the 100 with 11 and commits — forms the cycle
  `T1 →rw T2 →ww T1` with a single rw edge, hence no dangerous
  structure. Root cause: the Fekete argument rests on
  first-committer-wins, which that design explicitly rejected
  (OD-5). Strongest true form for that design: **every cycle
  contains a dangerous structure or an interposition edge**
  (a ww edge `Ti →ww Tj` with `csn(Ti) > S(Tj)`).
  **Resolution (2026-12-04/05):** Ryo resolved OD-P0 by
  adopting first-committer-wins (design `09`, OD-F1–F7;
  C++ commits `74364fc` — chain-free race fix — and
  `ba5c32d` — FCW; OD-5 superseded). The interposition
  exception is eliminated by the design change, so the
  commissioned form above is again the headline target
  (plan §3.3). This record is kept as the history of why
  the design changed — it is not the current statement.
- **P1, single-rw strengthening** — "dangerous structure or a
  single-rw interposition cycle". FALSIFIED for the pre-FCW
  design: the chained four-transaction cycle
  `A →rw B →ww C →rw D →ww A` (plan §3.3, Form B) has two
  non-consecutive rw edges and a single interposition edge
  (`D →ww A`). Recorded with the item above; under FCW
  neither execution is an execution of the guarded model.
- **P1, graph as first formalised at S0.5 (deleter arm)** —
  the rw edge's deleter arm fired against the tombstone
  anchor unconditionally. FALSIFIED by the S0.4 exhaustive
  search (2026-12-05) for the FCW-guarded model itself:
  `T1` writes keys 1, 2, delete-marks its own key-1 version,
  commits (csn 1); `T2` (snapshot 1) scans `[0, 3)` — key 1
  absent because `T1`'s mark applies (`csn(1) = 1 ≤ S(T2)`),
  key 2 = `T1`'s version — and commits. The arm recorded an
  antidependency `T2 →rw T1` although the absent read is a
  *consequence* of `T1`'s delete, closing a 2-cycle with no
  dangerous structure; the (RW) commit-order fact (plan
  §6.1.5) fails for exactly this arm exactly when the mark
  applies at the reader's snapshot. **Resolution (Ryo's
  decision, 2026-12-05):** the *definition* was amended —
  the deleter arm is restricted to non-applying marks
  (`anchorVisible`: the anchor version stood for the
  reader) — and the theorem (the commissioned form above)
  is unchanged. Plan §3.3 carries the same correction; the
  counterexample is retained as a negative artefact
  (`Proofs/Pinning.lean`, artefact 4); the S0.4 search was
  re-run under the amended definition (see S0.4). This was
  a statement-level defect in the graph formalisation, not
  a model or design discrepancy.
- **Design invariant 4 for the model as first formalised
  (S2.1)** — "at a locked head, an active head creator (or
  active nonzero head deleter) is the lock holder".
  FALSIFIED for the pre-amendment model (2026-12-05):
  `begin`'s freshness test was state-local (`status`,
  infos, registry) and `dropOutcome` erases exactly that
  evidence, so transaction `1` — having written key `7`,
  committed, and had its outcome dropped — could begin a
  second episode while transaction `2` acquired key `7`:
  head creator `1` active, lock holder `2` (kernel-checked
  counterexample). The implementation's TxId allocator is
  monotone (IDs are never reused), so this was a gap in
  the model's formalisation, not an implementation
  discrepancy. **Resolution (Ryo's decision, 2026-12-05):**
  `State` gained a `burned` component (every ID ever
  begun); `begin` requires `T \notin burned` and records
  `T` there. The counterexample label list is now a
  non-execution, re-pinned as
  `Model.lockedHeadActive_counterexample_historical`;
  invariant 4 is a component of `WellFormed`, proved for
  every reachable state (S2.1 complete).
- **Chain csn-monotonicity as stated at S0.3 (S2.2)** —
  "along each key's version chain, committed creators' csns
  strictly decrease from head to tail", quantified over ALL
  adjacent pairs. FALSIFIED for the model (2026-12-05,
  kernel-checked): transaction `1` acquires key `7`, stages
  and applies a write, stages and applies a second write,
  and commits — the chain is `[⟨1, 0, #[66]⟩, ⟨1, 0, #[65]⟩]`
  with both creators `1`, committed at csn `1`, so the
  statement demands `1 < 1`
  (`Model.chainCsnMonotone_falsified`, execution
  `Model.doubleCreateLabels` in `Proofs/LockLemmas.lean`).
  Nothing in `stage`/`applyWrite` prevents the second
  application: the lock is still held by `1`, and the FCW
  creator test passes trivially against its own head
  version. Plan §3.1's justification ("a version is created
  only by the lock holder, under the FCW guard") silently
  assumes the applying transaction differs from the head's
  creator — the gap is in the statement's diagonal case,
  not a model or design discrepancy (the model's apply
  paths are the design's). Strongest true form, proved at
  S2.2: **`ChainCsnMonotone'`** — csns weakly decrease
  head-to-tail, strictly across distinct creators
  (`Model.chainCsnMonotone_of_reachable`). Stage 3 is
  unaffected: its (WW) fact (§6.1.5) and the graph's edges
  quantify over distinct transactions only (`edgeWW`
  already requires distinct endpoints). ADOPTED (Ryo's
  decision, 2026-12-06): the corrected form is now the
  formal invariant — `ChainCsnMonotone` in
  `Proofs/Model.lean` states the weak / strict-across-
  distinct-creators form, proved as
  `Model.chainCsnMonotone_of_reachable`; the S0.3 strict
  statement survives only as
  `Model.ChainCsnMonotone_strict` in
  `Proofs/LockLemmas.lean`, the object of the falsification
  pin above. PROOF-PLAN §3.1 and §6.1.2 are corrected in
  place with marked correction notes.
- **P2, commissioned form** — "the recovered content equals
  the system state at the last completed checkpoint".
  FALSIFIED (semantics F7): ARIES recovery returns the
  prefix-end state; any transaction committed after the
  EndCheckpoint with records in the valid prefix is reflected,
  and the common case falsifies the equality. Strongest true
  form adopted as the headline (plan §4.1): **the recovered
  content, read through the visibility function, equals
  `committedContentOfPrefix(validPrefix)`** — the semantic
  committed content of the full durable valid prefix. The
  commissioned guarantee survives as the no-loss corollary
  (plan §4.3): no checkpoint-committed work is lost.

## Proven/unproven boundary (plan §5.2, summary)

- Machine-checked: **P1 about the model — COMPLETE
  (Gate 3, 2026-12-06). Theorem P1 as proved
  (`P1.theorem_P1`, `Proofs/Classification.lean`): for
  every execution of the guarded model, every cycle in
  `G(E)` contains a dangerous structure on three
  consecutive vertices of the cycle, and that structure
  is one of the two named shapes — a write skew
  (`P1.IsWriteSkew`) or a read skew (`P1.IsReadSkew`) —
  and both shapes occur (the write-skew exhibit
  `P1.skewLs`; the read-skew exhibit
  `Exhibits.readSkewLs`). The statement is bound-free
  (plan §3.4), hence strictly stronger than the
  commissioned form; the S0.4-falsified original forms
  (the pre-FCW commissioned headline and its single-rw
  strengthening, and the S0.5 deleter arm) remain
  recorded as falsified in the record above and are not
  the proved statement.** P2-det about the model —
  COMPLETE in corrected form (Gate 4, 2026-12-06). The
  S0.7 headline (`P2.P2DetStatement`) was FALSIFIED at
  S4.6a (the final-table reading counts a phantom write
  from a post-prefix committer whose outcome the
  status-table GC dropped; counterexamples pinned in
  `Proofs/Recovery.lean`) and, under Ryo's OD-P8 decision
  (R2), the corrected headline is PROVED:
  `RecoveryEq.p2Det_corrected : P2DetStatement'`, where
  the RHS reads the prefix-time committed set (the
  transactions with a Commit record in the prefix —
  PROOF-PLAN §4.1's own definition text, reinstated).
  The corrected no-loss corollary is proved
  (`NoLoss.noLoss_corrected`), idempotence under a
  crashed recovery is proved (`Proofs/Idempotence.lean`),
  and open fails iff event F (`Proofs/FailureChar.lean`:
  unconditional at the durable-state level; at the step
  level the converse carries the no-publish-in-flight
  condition, proved necessary by a pinned counterexample
  and discharged at every post-crash open point). The
  byte-level passes are machine-checked individually:
  analysis yields the true ATT/DPT (`Proofs/Analysis.lean`),
  redo composes and repeats history (`RedoCompose` in
  off-stamp form — the naive image equality was falsified
  by PageImage restamping — and `RedoHistory` in exact
  form for the gated pass), the undo walk is exact and
  terminating (`Proofs/Undo.lean`), truncation is safe
  (`Proofs/Truncation.lean`), the F8 writer invariant
  holds over the full durable model
  (`Proofs/DurableInv.lean`), and checkpoint snapshot
  correctness is discharged (`Proofs/SnapshotModel.lean`
  — in global index space in general; S4.3's exact
  retained-log form verbatim when nothing was truncated;
  restating the analysis hypothesis at base offset
  `deleted` remains as a named bridge). Still open
  after Gate 4: the probability layer and the two-route
  tie (the semantic recovery route of the headline vs
  the byte-level pipeline) are Stage 5 (S5.1 per OD-P1
  Option A; S5.2 Correspondence); the `CkptBound`
  projection from the snapshot model is statable but not
  yet done. FINALISED AT GATE 5 (2026-12-06): the
  probability layer is complete per OD-P1 Option A —
  `Probability.f_unreachable` (event F is unreachable at
  every reachable writer state; in-model the failure
  probability is 1 of success, deterministically), with
  the crash-window enumeration in
  `Proofs/Probability.lean` (W1–W3 safe by named
  theorems, W4 out of scope). The correspondence
  inventory is complete (`Proofs/Correspondence.md`,
  S5.2: argued tier, gaps G1–G11 named, incl. G4 — the
  byte-level/abstract `validPrefix` substitution, part
  of the two-route tie, is not discharged in the tree).
  Final audit: **232 theorems, only propext /
  Classical.choice / Quot.sound, sorryAx 0**. Headline
  theorems as proved: P1 — `P1.theorem_P1` (bound-free);
  P2-det — `RecoveryEq.p2Det_corrected :
  P2DetStatement'` (the OD-P8/R2 corrected form; the
  S0.7 form stands falsified on record); no-loss —
  `NoLoss.noLoss_corrected`; failure characterisation —
  `FailureChar.ladderSucceeds_iff`; unreachability —
  `Probability.f_unreachable`. And the required sentence,
  verbatim: **no OD-P1 option yields an unconditional
  proved "≥ 99 %"**. Also machine-checked: the
  pure codec and `spliceSpans` ties; the Stage 0
  falsification artefacts. P1's graph is
  the amended §3.3 graph (Gate 0, 2026-12-05: the rw
  deleter arm is restricted to marks that do not apply at
  the reader's snapshot — see the falsified-originals
  record); its form is pinned by the S0.4 exhaustive
  search (2 workers × 2 keys × depth 14 exhaustive;
  3 workers × 2 keys × depth 12 past 10.5M checked;
  4-worker genesis shards exhaustive; the no-genesis
  4-worker shard at depth 12 was not re-run under the
  amended definition — a named residual of the pinning,
  not of the statement).
- Argued, not machine-checked: the correspondence inventory
  (`Proofs/Correspondence.md`), including the
  publish-aborted-without-undo path, ww predecessor
  agreement around aborted versions, and read-path chain
  stability (a resolved overflow chain remains stable while
  being materialised — backed in the implementation by the
  deferred-free rule of commit `74364fc`, design `06` §5.3).
- Assumed: the premise set (plan §1), mutex/latch atomicity,
  and page write-back landed-or-absent (torn-page decision
  taken at S0.6 — named platform assumption in
  `DurableStateOk`, `Proofs/Durable.lean`).
- Not claimed: liveness/fairness, performance, an
  unconditional proved "≥ 99 %" for P2 (plan §4.2), and the
  C++ implementation directly.

## Stage 0 — statement formalisation and form pinning

- [x] S0.1 `Proofs` lib target in lakefile.lean; `Proofs.lean`
      root; narrow import graph decided and recorded (import
      `JomoDB.LogRecord`, `JomoDB.MetaPage`, `JomoDB.Page`,
      `JomoDB.PageDiff`, `JomoDB.Crc32c` by name, not the
      `JomoDB` root — plan §6.4, F-19); `AxiomAudit.lean`
      skeleton; no-`sorry` rule recorded — DONE 2026-12-05:
      `Proofs` lib is a default target; decision recorded in
      `Proofs.lean` and `Proofs/README.md`; whole-project
      `lake build` green (197 jobs)
- [x] S0.2 OD decision gate — OD-P0 **RESOLVED 2026-12-04/05**
      (FCW adopted per design `09`, OD-F1–F7; C++ commits
      `74364fc` + `ba5c32d`; OD-5 superseded; interposition
      exception withdrawn — see the falsified-originals record
      above). Remaining decisions DECIDED 2026-12-05 per the
      plan's §7 recommendations (put to Ryo with the plan, not
      countermanded): **OD-P1 = Option A** (deterministic
      theorem + enumerated crash windows; Option C folded in —
      enumeration kept, measure dropped; the verbatim "no
      option yields an unconditional proved ≥ 99 %" sentence
      of plan §4.2 stands and must appear in S5.3's
      deliverable); **OD-P2 = deferred** (visibility-walk tie
      only if Stage 2 finishes early; not in the critical
      path); **OD-P3 = streaming modelled** as
      `stage`/`get`/`scan` operations (plan §3/§7);
      **OD-P5 = faithful two-armed `dropOutcome`** as written
      in plan §3.1; **OD-P6 = copy-and-adapt** the original
      port's Bytes/Crc/KeyOrder lemma files with provenance;
      **OD-P7 = scope exclusions as listed** in plan §7
      (liveness/fairness of victim choice, lock-timeout aborts
      as nondeterministic aborts, vacuum safety only through
      the drop rule)
- [x] S0.3 Model core: `State` with finite association-list
      representations throughout (status, locks, waiting,
      registry, content, per-transaction info, collection-round
      bookkeeping), `Step` (decidable; `deadlockAbort` victim
      test a finite check) — with the FCW guard on
      `applyWrite` (plan §3.1: head creator/deleter test
      against `S(T)`; on failure the transaction aborts, no
      write step), `Execution`; chain csn-monotonicity stated
      as the named invariant obligation (plan §3.1; proved at
      S2.2); visibility function with the hoisted self-deleter
      order (plan §3.2); `dropOutcome` in both arms
      (plan §3.1). `Bool`-valued predicates; structural
      recursion only, no `partial def` — DONE 2026-12-05:
      `Proofs/Model.lean` (namespace `Model`); `Step` is
      defined through the total step function `nextState`
      (unique successor or `none`), so `Step`/`Execution`
      carry `Decidable` instances and executions run by the
      kernel — the representation choices the plan left open
      (TxId `0` sentinel and single-use IDs, waiting
      transactions step only via grant/`timeoutAbort`/
      `deadlockAbort`/`abort`, `commit` requires an empty
      staged overlay, delete over a committed tombstone is
      step-disabled, deferral draining when no ticket is
      active) are recorded in the module header; streaming
      collapsed per OD-P3 (`stream_put` = `stage`, the
      `applyWrite` guard subsumes the open-time check);
      `ChainCsnMonotone` stated, not proved (the statement
      was corrected at S2.2 and the corrected form adopted
      as the invariant on 2026-12-06 — see the
      falsified-originals record); two kernel-`rfl`
      smoke executions included (write/commit/read, and the
      FCW guard disabling the interposing `applyWrite`);
      whole-project `lake build` green (199 jobs), no `sorry`
- [x] S0.4 Cycle-form pinning by exhaustive search over tiny
      executions (≤ 4 transactions, ≤ 4 keys, genesis versions
      allowed), run **with the FCW guard in force**: every
      cycle in every searched guard-respecting execution
      contains a dangerous structure. Pinned three-part
      artefacts (execution term, computed graph via the `Bool`
      edge functions, relational-cycle proof): design §2
      write-skew execution; design §2 interposition 2-cycle
      and the chained 4-cycle as *negative* artefacts — not
      executions of the guarded model (the interposing writes
      are guard-disabled and abort), retained as the
      regression record of the pre-FCW falsifications
      [parallel with S0.3's latter half]
      **RUN 2026-12-05 — RESULT NEGATIVE: the cycle-form
      claim is FALSIFIED for the graph as defined at S0.5;
      box left unticked for Ryo's decision (falsification
      protocol).** Search: `Proofs/Search.lean` (Facts-based
      mirror edges; creation-id canonicalisation; documented
      prunings — timeout/deadlock aborts excluded as
      graph-neutral `abortEffect` duplicates,
      `dropOutcome`/collection graph-neutral by the horizon
      argument, narrower scans dominated by the full-range
      scan, duplicate get/scan/re-stage events pruned)
      driven by a compiled BFS executable over canonical
      states (route chosen because kernel `#eval`
      enumeration was measured orders of magnitude too
      slow; the in-library verdict on any concrete history
      is kernel-checked via `Search.verdictOf`). Logs:
      `~/workspace/s04-search/`. Coverage actually run
      (numbers read back from logs): 2 workers × keys
      {1,2} × depth 12, exhaustive: 1,108,457 executions
      checked, 176 cycle-bearing, 0 violations. 2 workers
      × keys {1,2} × depth 14: violations found — 12
      violating executions in the first 3,600,005 checked
      (2,320 cycle-bearing; deterministic capped rerun), 30
      by 5,760,000 in the original run (killed by VM memory
      before exhaustion); the pinned counterexample needs
      13 labels, consistent with the depth-12 clean result.
      3 workers × keys {1,2} × depth 12: 6,860,000 checked,
      112 cycle-bearing, 0 violations before the run died
      of VM memory (not exhausted). 4 workers × keys {1,2}
      × depth 12: genesis shards exhausted clean (genesis
      {1}: 128,248; {2}: 128,248; {1,2}: 1,172; 0
      cycle-bearing); no-genesis shard interrupted at
      4,980,000 checked (0 violations). The 2-worker ×
      4-key configuration was not run — moot until the
      statement is settled. Artefacts 1–3 landed as planned
      in `Proofs/Pinning.lean` (write-skew positive;
      interposition 2-cycle and chained 4-cycle negative,
      guard-disabled `runFrom … = none` by `rfl`).
      **The falsification (artefact 4, `Proofs/Pinning.lean`,
      kernel-checked there and independently in
      `~/workspace/s04-search/violation-verify.lean`):**
      `T1` writes keys 1, 2, delete-marks its own key-1
      version, commits (csn 1); `T2` (snapshot 1) scans
      `[0, 3)` — key 1 absent (T1's mark applies), key 2 =
      T1's version — and commits. Graph: wr `1 → 2` plus
      rw `2 → 1` from `rwRaw`'s deleter arm against the
      *tombstone anchor*, although `csn(1) = 1 ≤ S(T2) = 1`:
      the (RW) commit-order fact (plan §6.1.5) fails for
      the deleter arm exactly when the mark applies at the
      reader's snapshot (in the visible-anchor case the arm
      is sound). The 2-cycle has no dangerous structure.
      Candidate restatement (Ryo's call): restrict the
      deleter arm to non-applying marks (`anchorVisible`),
      restoring (RW) in all cases; or amend the theorem.
      S0.5's statement, Gate 0 and Stage 3 are blocked on
      the decision; the search machinery itself was
      cross-validated (canonicalisation preserves verdicts;
      the generator proposes the skew history; verdicts
      agree between the incremental facts and the
      `factsOf` replay).
      **AMENDMENT AND RE-RUN 2026-12-05 (Ryo's decision:
      fix the definition, not the theorem).** `rwRaw`'s
      deleter arm in `Proofs/P1Statement.lean` is now
      gated on `anchorVisible` — the arm fires only when
      the anchor version stood for the reader, i.e. the
      mark does not apply at the reader's snapshot (any
      mark standing on such an anchor in the final facts
      is by a transaction that committed after the
      reader's snapshot was taken). No other edge arm was
      changed; Theorem P1 is unchanged; plan §3.3 carries
      the same correction, marked in place. Artefact 4 in
      `Proofs/Pinning.lean` is now a **negative**
      artefact: the execution is still genuine, and under
      the amended graph the kernel checks pin exactly the
      wr edge `1 → 2` with `edgeRW 2 1 = false`, no cycle
      in either order, and search verdict `(true, false)`;
      artefacts 1–3 re-check unchanged. **Re-run** (logs
      `~/workspace/s04-rerun/`; scratch BFS/DFS drivers
      over the unchanged `Proofs/Search.lean` machinery,
      removed afterwards, lakefile restored): a BFS
      driver first reproduced the original run's
      depth-12 numbers *exactly* under the amended
      definition (1,108,457 checked, 408,705 expanded,
      176 cycle-bearing, 0 violations), then hit the same
      VM memory wall at depth 14 as the original; the
      definitive runs use a DFS driver (canonical nodes;
      visited table keyed by a 128-bit fingerprint of
      `encNode` storing the shallowest expansion depth,
      with re-expansion on shallower generation, so every
      distinct node is checked once and expanded at its
      minimum depth; collision bound < 10^-24 at these
      run sizes). DFS cross-validation at depth 12:
      1,108,548 distinct nodes vs the BFS's 1,108,457
      (+91, 0.008% — distinct-node counts are
      exploration-order-sensitive at that level: a
      duplicate scan event can survive in a node's facts
      when the generator's duplicate-scan prune, a
      list-equality test, misses on association-list
      order; such nodes are graph-identical to their
      duplicate-free counterparts, every edge predicate
      being an `any`-query) — and the two explorations
      agree *exactly* on every verdict aggregate
      (cycle-bearing 176; rw edges 11,370; violations 0;
      (RW) failures 0). Coverage: 2 workers × keys {1,2}
      × depth 14 **exhaustive** (DFS): 8,114,020 checked,
      3,003,150 expanded, 9,264 cycle-bearing,
      0 violations — the region where the unamended graph
      produced 12 violations within 3,600,005 checked (30
      by 5,760,000) is fully covered. 3 workers × keys
      {1,2} × depth 12 (DFS): interrupted by a runtime
      restart at 10,500,000 checked (flushed progress log
      read back; 3,524,592 expanded; 528 cycle-bearing;
      0 violations; not exhausted — the original run died
      of VM memory at 6,860,000, also not exhausted).
      4 workers × keys {1,2} × depth 12, genesis shards
      (DFS), each exhaustive and reproducing the original
      counts exactly: {1} 128,248, {2} 128,248, {1,2}
      1,172 checked; 0 cycle-bearing; 0 violations. The
      no-genesis 4-worker shard was not re-run (original:
      interrupted at 4,980,000 checked, 0 violations) —
      a named residual of the pinning, recorded at
      Gate 0. **(RW) check (plan §6.1.5):** every rw edge
      of every checked node was audited for
      `csn(target) > S(reader)` — 11,370 (depth 12) +
      108,258 (depth 14) + 271,190 (3 workers, partial)
      edges, **0 failures**. By construction, per rw
      case: (i) visible anchor, next-version arm — every
      version newer than the anchor was skipped by the
      walk (creator active, aborted, or committed
      after), so a committed successor creator has
      `csn > S(reader)`; (ii) visible anchor, deleter
      arm as amended — `anchorVisible` means
      `deleterApplies` was false at read time, so a
      deleter whose mark stands in the final facts
      committed with `csn > S(reader)`; (iii) tombstone
      anchor — the deleter arm no longer fires; the
      next-version arm is case (i)'s walk argument;
      (iv) never-visible arm and the scan absent-key
      derivation — `csn > S(reader)` is the target
      predicate's own condition (`firstAfterCsnIn`). The
      formal (RW) proof remains S3.2's obligation; this
      is the searched-space check. S0.4 is ticked on the
      amended definition.
- [x] S0.5 P1 stated: graph as a function of the execution,
      `Bool` edge predicates (ww/wr/rw, incl. the
      tombstone-absent and never-visible rw cases),
      dangerous-structure definition, Theorem P1 in the
      commissioned form (plan §3.3), WriteSkew/ReadSkew
      classification predicates (the interposition-edge
      definition is retained only as falsification-record
      vocabulary, not as part of the statement) — DONE
      2026-12-05: `Proofs/P1Statement.lean` (namespace
      `P1`); the graph is computed by a replay of the label
      list through `nextState`, accumulating commit csns,
      begin snapshots, creation events with ids, abort-
      cleared deleter marks, and read events whose anchor
      is the §3.2 walk's stopping version (visible, or the
      deleted head in the tombstone/self-deleter cases);
      the never-visible rw case targets the first committed
      creation of the key with `csn > S(T)`, with scan
      ranges deriving absent-key edges from the creation
      events; vertices are the execution's committed
      transactions, edges require distinct vertex
      endpoints, staged-overlay reads generate no chain
      edges; cycles are vertex lists of length ≥ 2 with
      wrap-around adjacency (`adjWrapOk` — the minimal
      statement-level form; S3.1's graph layer builds on
      it); Theorem P1 is carried as `def P1Statement :
      Prop` (no `sorry`; Stage 3 proves it and adds the
      axiom-audit line); `WriteSkewShape` is the §3.3 A5B
      split, `IsReadSkew` its complement over dangerous
      structures; `InterpositionEdge` is marked
      falsification-record vocabulary only; kernel-`rfl`/
      `decide` smoke checks pin a wr edge and the
      canonical write-skew 2-cycle (a cycle containing a
      dangerous structure with `Ta = Tc`); whole-project
      `lake build` green, no `sorry`. The deleter arm
      of the graph was amended at Gate 0 — see the
      falsified-originals record and S0.4
- [x] S0.6 Minimal writer/crash durable model (`DurableState`
      + flush/crash steps — enough to exhibit End-durable /
      publish-torn); torn-data-page decision taken and
      recorded here, checked against `recovery.cpp`'s
      fetch-failure paths (recommendation: page write-back
      landed-or-absent as a named platform assumption in
      `DurableStateOk` — plan §4.1, F-11) — DONE 2026-12-05:
      `Proofs/Durable.lean` (namespace `Durable`); `DStep`
      via the total step function `dnext` (decidable,
      kernel-runnable, as `Model.Step`); crash is a label
      carrying the in-flight resolutions. Exhibited by
      kernel-`rfl` checks: a flushed EndCheckpoint survives
      every crash resolution and an unflushed one does not;
      a publish in flight at the crash resolves landed /
      torn / reverted, with selection falling back on torn.
      **Torn-page decision: the recommendation is ADOPTED —
      page write-back is landed-or-absent, never torn, a
      named platform assumption carried in `DurableStateOk`
      (`PageDurable` has no torn constructor).** The code
      check showed the recommendation is forced, not just
      convenient: `fetch_for_recovery`
      (recovery.cpp:253–262) reports a checksum-failed fetch
      as Corrupt — "the one unrecoverable page case" — and
      `apply_forward` (recovery.cpp:299–320) gives span
      Update/CLR records no fallback: only PageImage/
      PageRewrite records route to `install_page_image`'s
      `load_image` bypass (recovery.cpp:273–295), so redo of
      a span record against a torn page fails, and admitting
      torn pages would make P2-det false as stated (design
      `03` §3.2 and `04` §5 state the same residual failure:
      a torn page with no FPI at/after recLSN — only the
      checkpoint's own write-back can produce one — fails
      `open` with Corrupt). The conditional FPI rescue is a
      Stage 4 invariant (S4.1/S4.4), not exhibited here.
      Meta copies, by contrast, do carry a torn state (A/B
      selection makes publish-torn survivable), and a torn
      log tail is absorbed as not-durable (byte-level
      refinement is S1.4's). Whole-project `lake build`
      green (201 jobs), no `sorry`
- [x] S0.7 P2 stated over the S0.6 model: segmented
      `validPrefix` specification, `lastCompletedCheckpoint`,
      `committedContentOfPrefix` (semantic, csn-order —
      plan §4.1), Theorem P2-det (prefix-end headline),
      no-loss corollary, failure event F (plan §4.1 form);
      lagging-meta probe (plan §5.3 (iii)) pinned — DONE
      2026-12-05: `Proofs/P2Statement.lean` (namespace
      `P2`). The statement spans the two models, joined by
      `Linked` (the prefix's runtime records are an initial
      segment of the execution's `logOf`): the durable
      model owns the log — `validPrefix` is the segmented
      fold of the retained segments (whole durable stream
      at this abstraction, agreement lemma proved; the
      byte-level scanner refinement is S1.4's) — and the
      runtime model owns the content. The two sides are
      computed by different routes, per §4.1's
      anti-reflexivity requirement: the RHS
      `committedContentOfPrefix s R` reads the execution's
      final state through the §3.2 visibility function at
      the csn cut `R`'s Commit records determine
      (`commitCut`); the LHS `recoveredContent ls R` is
      the semantic ARIES route — redo replays the prefix's
      steps (`prefixSteps`, repeat history), undo erases
      each loser (records in the prefix, no Commit there)
      by `abortEffect`, read at a fresh snapshot. F is
      §4.1's conjunction at this abstraction: both meta
      copies without intact content **and** no retained
      segment (segments are unnumbered, so a gap is not a
      representable state; the no-EndCheckpoint case is
      pinned *not* F by a kernel check). The lagging-meta
      probe is pinned by kernel-`rfl` artefacts: two
      flushed Commit/EndCheckpoint pairs, the gen-2
      publish torn at the crash — `lastCompletedCheckpoint
      = some 3` against `namedCheckpoint = some 1`, with
      checkpoint cuts 2 vs 1, falsifying the named reading
      of the headline. `P2DetStatement` and
      `NoLossStatement` are carried as `def … : Prop` (no
      `sorry`); whole-project `lake build` green (205
      jobs)
- [x] Gate 0 — CLOSED 2026-12-05: statements frozen
      (Theorem P1 in the commissioned form over the
      amended §3.3 graph — deleter arm restricted to
      non-applying marks per Ryo's decision, S0.4 re-run
      clean; Theorem P2-det and the no-loss corollary as
      stated at S0.7 over the S0.6 durable model, with the
      torn-page landed-or-absent assumption named in
      `DurableStateOk`); boundary statement above
      refreshed; axiom audit re-run — the 14 named Stage 0
      artefact theorems of `Proofs/Pinning.lean` each
      depend only on the standard axioms (`propext`,
      `Classical.choice`, `Quot.sound`), no `sorryAx`, no
      project axioms (scratch audit run, log
      `~/workspace/s04-rerun/axiom-audit.log`); the
      headline theorems are carried `def … : Prop`
      statements with no proofs yet, their audit lines
      scheduled at Stages 3/4 per
      `Proofs/AxiomAudit.lean`. No `sorry` anywhere in
      `Proofs/`.

## Stage 1 — pure ties [parallel with Stage 2]

- [x] S1.1 De-privatisation sub-step: drop `private` markers
      on codec helpers needed by the ties (22 in
      `LogRecord.lean`, 19 in `MetaPage.lean`, 25 in
      `Page.lean`) — visibility only, no body changes,
      diff-verified (F-8) — DONE 2026-12-05: all 66 markers
      dropped; the diff against the pre-change files changes
      exactly those 66 lines, each only by removing the
      `private ` token. Full test suite after the change:
      1,477,527 checks, 0 failures, exit 0 (log
      `~/workspace/s11-verify/full-suite.log`; the +4 against
      batch 5's 1,477,523 is the known run-to-run variance in
      a pre-existing suite).
- [x] S1.2 Bytes/Crc lemma files copied-adapted from the
      original port (OD-P6) with provenance note; CRC test
      vector by the symbolic table-entry method [parallel]
      — DONE 2026-12-05: `Proofs/Bytes.lean`, `Proofs/Crc.lean`,
      `Proofs/CrcVector.lean` landed (source: ryogrid/JomoDB
      clone commit 353c84b8; provenance notes in the files).
      Sections (a)/(b) and the append lemmas are verbatim (the
      `loadU*`/`storeU*` helpers are definitionally identical);
      sections (c)/(d) adapted to this port's ByteArray-native
      `putU*` builders (`pushBytes`/`pushImage` lemmas dropped —
      no counterparts; the encoder appends with `++`). Build
      green; axiom spot-check on the test vector and readback
      lemmas shows only the standard three axioms.
- [x] S1.3 LogRecord codec round trips
      (`decodeLogRecord ∘ encodeLogRecord = id` on well-formed
      records) + framing/prefix lemma [parallel]
      — DONE 2026-12-05: `Proofs/LogRecordTie.lean` landed
      (2,089 lines). The encoder is characterised as a header
      chunk ++ per-kind body chunk; `LogRecord.WellFormed` is
      the field-wise predicate the decoder's field resets and
      checks force (type-irrelevant fields at their defaults,
      per-kind count bounds, span byte-length bounds, and
      `SpansValidFrom` — the decoder's ascending/non-overlap/
      in-page span discipline). Reader evaluations for the
      span loop and the ATT/DPT/FSM entry loops give
      `decodeBody_eval` for all ten record kinds; the framing
      lemma `decodeRecord?_framing` (decoding
      `encodeLogRecord r ++ suffix` returns `r` with its own
      total length) and `decodeLogRecord_roundtrip` follow.
      Axiom audit: only the standard three axioms.
- [x] S1.4 Segmented `validPrefix`: definition over the
      segment byte model reproducing the scanner's five stop
      conditions (segment-end padding, verified zero padding,
      torn tail, CRC/decode failure, stream end); proved a
      record prefix (F-12)
      — DONE 2026-12-05: `Proofs/ValidPrefix.lean` landed.
      Segment model `SegLog` (retained segments renumbered
      from 0; LSNs are stream offsets; retained tail
      zero-padded to the segment size). `scanStep` mirrors
      `LogReader::Scanner::next()` / the port's `Scanner.next`
      branch for branch; `StopCondition` has six constructors
      for the five named conditions (the torn tail splits
      into hole and length). Proved: `scanStep_stop_condition`
      (every stop is explained by a stop condition — the
      maximality half), `scanStep_emit_spec` (emitted steps
      carry a header-consistent whole record), the `Reaches`
      scan relation with fuel completeness at `size + 1`, and
      `segLog_validPrefix` via the `Tiling` form (records
      tile the prefix contiguously, LSNs strictly increasing,
      stop explained). Connection to the abstract
      `validPrefix` of `Proofs/P2Statement.lean` is Stage 4
      work (S4.1/S4.6), as scoped in plan §6.2 item 1.
      Axiom audit: only the standard three axioms.
- [x] S1.5 MetaPage encode/decode round trip + selection;
      Page seal/verify checksum (second half is the cut
      candidate if Stage 1 must shrink — F-17) [parallel]
      — DONE 2026-12-05: `Proofs/MetaPageTie.lean` landed,
      both halves (the Page half was NOT cut). MetaPage:
      `copyRange` characterised as a fold of `set!`; every
      field read back through the encoder's store chain
      (pairwise disjoint offsets); the checksum check by
      `updateRange_congr` (the sealing store at 4084 is
      outside [0, 4084)); `decodeMetaPage_encodeMetaPage`;
      selection laws `selectMetaPage_encode_encode`
      (higher generation wins, tie to B) and the two
      one-sided forms. Page: `pageChecksum_seal` (sealing
      does not change the checksum — it reads only bytes
      outside [28, 32)) and `verifyChecksum_sealChecksum`.
      Axiom audit: only the standard three axioms.
- [x] S1.6 `spliceSpans` tie (mandatory — F-10): the model's
      page-effect function is the implementation's
      `PageDiff.spliceSpans`, with its forward/backward splice
      laws
      — DONE 2026-12-05: `Proofs/SpliceTie.lean` landed.
      The tie is `spliceSpans_eq_model`: the implementation's
      loop (via the abstract-step characterisation
      `forIn_spliceFrom_gen` and the copied-lambda step
      equation `spliceStep_eq`) is the structural fold
      `spliceModel`. The general law is `splice_law`: for an
      ordered span list whose spans satisfy `SpanOK` and
      whose uncovered positions agree between the images,
      splicing reconstructs the target image — in both
      directions (forward = redo, backward = undo, via the
      direction parameter). The diff side is tied too:
      `diffPageSpans_eq` (the diff is the outer scan
      `outerSpec` over the inner scan `innerSpec`, or the
      whole-page fallback span past the encoded-size
      threshold; both loop ties proved by fuel induction
      against the copied step lambdas), and the two diff
      laws `diff_forward` / `diff_backward` are instances of
      `splice_law`. Axiom audit: only the standard three
      axioms.

## Stage 2 — P1 model invariants

- [x] S2.1 Well-formedness preservation (plan §6.1.1: chain
      order by creation, creator/deleter written once, single
      active creator/deleter at a locked head)
      — COMPLETE as amended, 2026-12-05:
      `Proofs/WellFormed.lean` proves the predicate (18
      components: the original 13 — association-list key
      uniqueness for content/status/infos/locks/waiting,
      registry and tickets duplicate-free, staged overlays
      key-unique, no empty chains, creator nonzero, no
      aborted creator, no aborted nonzero deleter, sentinel
      0 never active, registry = exactly the active
      transactions — plus, by the amendment below, burned
      coherence (every ID mentioned in chains, status,
      infos, locks, waiting, registry, the round-aborted
      set, or deferrals is in `burned`; op tickets and
      deferral ticket numbers are operation numbers, not
      TxIds, and are excluded), creator-holds-lock and
      deleter-holds-lock for every version, and invariant 4
      itself, `LockedHeadActive`), `wellFormed_initial`,
      `wellFormed_step` (preservation for all 17 labels,
      per-label lemmas following `nextState`'s branches),
      `wellFormed_of_execution`, and
      `wellFormed_lockedHeadActive`. Axiom audit: only
      propext / Classical.choice / Quot.sound. AMENDMENT
      (Ryo's decision, 2026-12-05): invariant 4 was FALSE
      for the model as first formalised — `begin`'s
      freshness test was state-local and `dropOutcome`
      erases exactly that evidence, so a dropped ID could
      begin a second episode while its first episode's
      version was still a chain head (see the
      falsified-originals record). `State` gained the
      `burned` component (every ID ever begun) and `begin`
      consults it, matching the implementation's monotone
      allocator; the pre-amendment counterexample is
      re-pinned as the non-execution
      `Model.lockedHeadActive_counterexample_historical`.
      S2.2 may rely on invariant 4 across
      `dropOutcome`/`begin` boundaries. Invariant 1's order
      content is by construction (versions enter only at
      the head, leave only by filter — no step reorders).
- [x] S2.2 Lock lemmas (§6.1.2: creation only by the lock
      holder; version order agrees with creators' commit
      order; deleter commits after creator; chain
      csn-monotonicity — creator csns strictly decrease from
      head to tail — from the FCW guard plus lock
      serialisation, plan §3.1)
      — COMPLETE with one falsified original, 2026-12-05:
      `Proofs/LockLemmas.lean` proves
      `applyWrite_lock_and_effect` (an `applyWrite T k` step
      fires only with `lockHolder s k = some T`, and its
      chain effect is exactly: push `⟨T, 0, v⟩`, mark the
      head's deleter `T`, or nothing on an empty chain);
      `commit_order_agrees` (+ `_of_reachable`): above/below
      versions with distinct committed creators are strictly
      csn-ordered — this is §6.1.5's (WW) fact for Stage 3;
      `deleter_commits_after_creator` (+ `_of_reachable`):
      `csn(creator) ≤ csn(deleter)`, strict for a distinct
      deleter (the diagonal is the self-delete). All three
      rest on the strengthened inductive invariant `LockInv`
      (per-entry `ChainOk`: every version `VersionOk` —
      deleter-after-creator (E) plus "an active creator's
      marks are self-marks" (F) — and every ordered pair
      `PairOk` — distinct-creator order (A) plus "nothing
      foreign above an active creator" (B), the lock
      serialisation content — plus the bound `csn ≤
      commitSeq` for every committed status), proved initial
      and step-preserving alongside `WellFormed`
      (`lockInv_initial`, `lockInv_step`,
      `lockInv_of_execution`); the all-pairs form of
      `ChainOk` is what abort's filter surgery preserves,
      and (B)/(F) are exactly what the `commit` transfer's
      mixed cases consume. FALSIFIED ORIGINAL:
      `ChainCsnMonotone` as stated at S0.3 is false for the
      model — a transaction may apply two staged writes to
      one key in a single episode, stacking two versions of
      its own that commit at one csn, so the strict
      inequality fails on the diagonal; see the
      falsified-originals record. The strongest true form
      `ChainCsnMonotone'` (weak decrease in general, strict
      across distinct creators) is proved at every reachable
      state (`chainCsnMonotone_of_reachable`); Stage 3
      consumes only the distinct-creator form (`edgeWW`
      already quantifies over distinct endpoints), so
      nothing downstream changes. Axiom audit: only propext
      / Classical.choice / Quot.sound (the two order facts
      need only propext). ADOPTED (Ryo's decision,
      2026-12-06): the corrected form is now the formal
      invariant — it is stated as `Model.ChainCsnMonotone`
      in `Proofs/Model.lean`, replacing the S0.3 strict
      statement there; the strict statement survives only
      as `Model.ChainCsnMonotone_strict` in
      `Proofs/LockLemmas.lean`, the object of the
      falsification pin.
- [x] S2.3 Visibility = `stateAt` (§6.1.3: every get/scan label
      equals the §3.2 function, and the function equals
      `stateAt S(T)` overlaid with own writes)
- [x] S2.4 Publication ordering + horizon lemma (§6.1.4:
      commit precedes begin when `csn ≤ S`; `dropOutcome`
      preserves every active transaction's answers, both arms)
      — DONE 2026-12-06, in `Proofs/Publication.lean`:
      `publication_ordering` (at the split `ls₁ ++ .begin Tj
      :: ls₂`, `Ti` committed at `csn ≤ S(Tj)` with `Tj`
      still active at the end already reads committed at
      `csn` in the pre-begin state) and its list form
      `commit_precedes_begin` (the `.commit Ti` step lies in
      `ls₁`); the horizon lemma in both arms at the
      `clearStatus` successor (`readKey`/`scanResult`/
      `stateAtKey`/`stateAt` forms): committed arm by
      `visibleVersion_aremove_committed` plus
      `horizon_le_snapshotOf` (the dropped csn is at or
      below every registered snapshot), aborted arm by
      `visibleVersion_aremove_aborted` over S2.1's
      `creatorNotAborted`/`deleterNotAborted` chain
      condition, with the step decomposed by
      `dropOutcome_succ` (both arms, the aborted arm's
      three side conditions recorded as the step's own
      preconditions). S2.3's genesis side hypothesis is
      discharged at reachable states
      (`statusOf_zero_of_reachable`,
      `creatorCommittedLE_zero_of_reachable`), making the
      decomposition unconditional on executions
      (`readKey_decomp_of_reachable`,
      `readKey_eq_stateAtKey_of_reachable`). All 29 new
      audit lines report only the standard axioms; no
      `sorry` anywhere.
- [x] Gate 2 — axiom audit re-run; P1 model frozen (Stage 4's
      durable model may freeze only after this gate)
      — CLOSED (2026-12-06): the axiom audit was
      re-run over the full `Proofs` library with S2.4's
      theorems registered in `Proofs/AxiomAudit.lean`
      (every line reports only `propext`, `Classical.choice`,
      `Quot.sound`; no `sorryAx`), `lake build` is green,
      and the P1 model invariants are complete (S2.1
      well-formedness, S2.2 lock lemmas, S2.3 visibility,
      S2.4 publication + horizon).

## Stage 3 — P1 graph theorem

- [x] S3.1 Graph layer: cycles as vertex lists with
      wrap-around adjacency; path concatenation/decomposition
      lemmas; least-csn extraction over a cycle's vertex list
      (F-1)
      — COMPLETE, 2026-12-06: `Proofs/Graph.lean` (715
      lines). Generic layer over an arbitrary `Bool`
      adjacency: `pathOk` concatenation/decomposition,
      `wrapOk` proved identical to `P1.adjWrapOk.go` and
      `cycOk` proved equal to `P1.adjWrapOk`
      (`cycOk_eq_adjWrapOk`), rotation invariance,
      predecessor/successor cyclic-triple extraction at a
      cycle vertex, and least-element extraction
      (`Graph.exists_min`); P1 specialisations
      `P1.IsCycle.least_csn` and
      `P1.IsCycle.least_csn_neighbors` (the first step of
      the §6.1.6 first-committer argument). Axiom audit:
      only propext / Classical.choice / Quot.sound.
- [x] S3.2 Edge/commit-order facts (§6.1.5: (W) wr implies
      `csn ≤ S`; (WW) ww implies `csn` increases; (RW) rw
      implies `csn(Tc) > S(Tb)`, discharging the
      tombstone-absent, never-visible, and staged-overlay
      cases; (FCW) ww implies `csn(Ta) ≤ S(Tb)` — the guard
      fact; no interposition edge exists)
      — COMPLETE, 2026-12-06: `Proofs/EdgeFacts.lean`
      (9,254 lines). All five facts hold for the guarded
      model as formulated; no falsification, nothing
      weakened. Headline theorems: `wr_csn_le_snap` (W);
      `ww_facts` = the (FCW) guard fact `csn(a) ≤ S(b)`
      conjoined with the (WW) strict increase
      `csn(a) < csn(b)`, with corollaries `ww_csn_le_snap`
      and `ww_csn_lt`; `rw_snap_lt_csn` (RW), discharging
      the amended definition's read-side shapes
      (next-after-anchor incl. skipped-invisible chains,
      the `anchorVisible`-gated deleter arm, the
      absent-anchor cut, and the scan arm; staged-overlay
      observations produce no read event and cannot fire
      an rw edge); `no_interposition`. Axiom audit: only
      propext / Classical.choice / Quot.sound.
- [x] S3.3 Cycle theorem (§6.1.6: first-committer argument —
      incoming edge is rw; edge into its source is rw →
      dangerous structure, wr → contradiction, ww →
      contradiction by the FCW guard fact)
      — COMPLETE, 2026-12-06: `Proofs/CycleTheorem.lean`
      (515 lines). Headline `P1.cycle_has_dangerous_structure`
      (every cycle has a dangerous structure) and
      `P1.cycle_theorem_full : P1.P1Statement` — the frozen
      statement held exactly; nothing weakened. Auxiliary:
      `P1.snapOf_lt_csnOf_of_vertex` (`S(T) < csn(T)` for a
      vertex, by a lockstep trace induction using the
      burned-ID guard) and `P1.pred_pair_of_cycle`. NOTE:
      the brief's suggested packaging via two applications
      of `least_csn_neighbors` does not work when a vertex
      repeats in the cycle list (the second extraction
      splits at the first occurrence, so its successor
      need not be `Tc`); `pred_pair_of_cycle` closes the
      gap by splitting once at `Tc` and reading both
      predecessors off that single decomposition. Axiom
      audit: only propext / Classical.choice / Quot.sound.
- [x] S3.4 Classification + non-vacuity: every dangerous
      structure is WriteSkew or ReadSkew (§6.1.7); exhibits
      computed for both branches (the ReadSkew-branch exhibit
      located by the S0.4 search or constructed here); the
      interposition artefacts of S0.4 re-checked as negative
      exhibits (not guarded-model executions); Theorem P1
      assembled
      — COMPLETE, 2026-12-06, in two halves. Exhibit half:
      `Proofs/Exhibits.lean` — `P1.skewLs`'s dangerous
      structure `(1, 2, 1)` classified `IsWriteSkew`; no
      ReadSkew-branch execution was pinned by the S0.4
      record, so one was constructed (§6.1 item 7's second
      arm): the rw 3-cycle `Exhibits.readSkewLs`, whose
      dangerous structure `(1, 2, 3)` fails the write-skew
      shape's third clause and is `IsReadSkew`; the S0.4
      interposition artefacts re-checked as negative
      exhibits (not guarded-model executions; no
      amended-graph cycles; artefact 4's spurious
      deleter-arm edge absent). Classification half:
      `Proofs/Classification.lean` —
      `P1.dangerous_structure_classified` (every dangerous
      structure is `IsWriteSkew` or `IsReadSkew`, by the
      case split on `WriteSkewShape` that §6.1 item 7
      prescribes), its per-cycle form
      `P1.cycle_has_classified_dangerous_structure`, the
      two non-vacuity witnesses `P1.writeSkew_inhabited` /
      `P1.readSkew_inhabited`, and Theorem P1 assembled as
      `P1.theorem_P1` (the frozen headline `P1Statement`,
      the classified per-cycle form, and both branches
      inhabited — the plan prescribes no Lean name for the
      assembled theorem; `theorem_P1` was chosen here).
      Nothing falsified, nothing weakened. Axiom audit:
      only propext / Classical.choice / Quot.sound.
- [ ] S3.5 [optional, droppable] Form 2 corollary:
      no dangerous structure ⇒
      conflict-equivalent to the csn-order serial history
      (topological-order construction + history equivalence +
      csn-order argument — F-3)
- [x] Gate 3 — **first deliverable unit (Stages 0–3)
      complete**: axiom audit re-run; boundary statement
      refreshed; Theorem P1 restated exactly as proved
      — CLOSED (2026-12-06): the axiom audit was
      re-run over the full `Proofs` library with S3.4's
      theorems registered in `Proofs/AxiomAudit.lean`
      (114 `#print axioms` lines; every line reports a
      subset of `propext`, `Classical.choice`,
      `Quot.sound` — 83 lines all three, 16
      `propext`/`Quot.sound`, 13 `propext` only, 2 no
      axioms — and `sorryAx` appears nowhere), `lake
      build` is green (241 jobs), and the boundary
      statement above is refreshed: Theorem P1 stands as
      proved in `P1.theorem_P1` — every cycle of `G(E)`
      contains a dangerous structure that is a write
      skew or a read skew, both shapes inhabited, the
      statement bound-free — while the falsified
      original forms remain recorded as falsified in
      the record above. S3.5 was skipped as droppable
      (its checkbox stays open; the commission's
      sentence is discharged by the headline +
      classification, plan §3.3).

## Stage 4 — P2 recovery correctness

(Starts after Gate 2; commitment sequential after Gate 3's
review — F-17.)

- [x] S4.1 Writer-side durability invariants: the full durable
      model extending S0.6; the F8 invariant proved inductively
      over all steps including open/recovery (a valid meta
      copy always exists; the loaded-from copy is never the
      next publish target; the retained log keeps the last
      truncating checkpoint's EndCheckpoint); named ≤ actual
      log-start form (§6.2.2)
      — COMPLETE, 2026-12-06: `Proofs/DurableInv.lean`
      (4,247 lines). The extended writer model `WState` /
      `WLabel` / `wnext` is built as a new layer over S0.6
      (no existing definition changed): checkpoint
      completion (`endCkpt`), publish with inflight
      tracking, crash with landed/reverted resolution,
      truncation within the named bound, and the
      open/recovery steps (rung 1, rung 2, republish).
      `F8Inv` (18 components) includes the required
      `validMeta`, `targetNe` (loaded-from is never the
      next publish target), `truncRetained` (the last
      truncating checkpoint's EndCheckpoint is retained),
      and `namedStartOk` in the weakened named ≤ actual
      form; `f8_initial`, `f8_step` (all labels, open
      included), `f8_of_execution` proved. ONE recorded
      restatement: the WAL rule is carried in global form
      (`targetStamp ≤ deleted + flushedUpto`) because
      S0.6's local form is not preserved under truncation
      (its frontier is a local length); the two agree when
      `deleted = 0`, and S0.6 itself is untouched.
      Reconciliation with S4.2: `WState` records the
      truncation licence (`truncBound`, `lastTrunc`) whose
      numeric content is exactly `Truncation.CkptBound`'s
      three components; the mechanical projection is left
      to the S4.6 composition if it needs it. Axiom
      audit: only propext / Quot.sound.
- [x] S4.2 Truncation safety (§6.2.3: the bound's three terms
      keep every record redo, undo, and analysis need)
      — COMPLETE, 2026-12-06: `Proofs/Truncation.lean`
      (492 lines). The checkpoint snapshot is reduced to a
      local `CkptBound` (redoStart, beginLsn `B`, the ATT
      snapshot's first LSNs); `boundOf` is the §5.1
      three-term minimum, and `TruncOk` licenses deleting
      whole leading segments under the bound, clipped to
      the flushed frontier, never the current segment.
      Master fact `suffix_from_term`: from any need point
      ≥ the bound, the retained stream's suffix is exactly
      the original's; instantiated as
      `redo_suffix_preserved`, `analysis_suffix_preserved`
      (+ `begin_record_kept`), `undo_suffix_preserved`;
      `end_record_kept` and `lastCompletedCheckpoint_kept`
      (the record-level content of F8 (iii)). NOTE on
      formulation: "truncation does not change
      validPrefix" is not literally true — the prefix
      shortens from the front; what is invariant is the
      valid prefix seen from any need point ≥ the bound
      (`truncate_validPrefix`,
      `validPrefix_suffix_preserved`), which is §6.2.3's
      own exact form. RECONCILIATION PENDING: when S4.1's
      full writer model lands, `CkptBound` is to be
      projected from its EndCheckpoint snapshot (the
      theorems depend only on the three numeric
      components). Axiom audit: only propext /
      Quot.sound.
- [x] S4.3 Analysis correctness (§6.2.4: scan from `B` / the
      §6.5 reconstruction yields the true ATT/DPT at the
      prefix end)
      — COMPLETE, 2026-12-06: `Proofs/Analysis.lean`
      (2,406 lines). The tree had NO record-level analysis
      pass (`Durable.LogRec` carries only kind/page), so
      the pass is defined in the module over the
      implementation's decoded record type
      (`JomoDB.LogRecord`), mirroring `Recovery.lean`
      branch-for-branch (a model function, per §4.1).
      Master lemma `scanFrom_eq_trueTables` (a scan seeded
      with the true tables of `R.take B` over `R.drop B`
      yields the true tables of `R`); ATT characterised
      entry-wise through each transaction's current
      incarnation (records after its last `end`); DPT as
      each page's first touching record; adoption exact on
      true entries; seeded scan and the §6.5 reconstruction
      yield the true tables. Recorded formulation notes
      (all in the module header, none silent): (1) the
      loser clause is stated in its precise last-status
      form — the plan's "no Commit" phrasing is not
      literally the fold's truth (a Commit followed by a
      later CLR/Abort leaves the entry aborting);
      `att_loser_iff` gives the exact form, of which the
      plan's is the no-Commit special case. (2) Two
      modelling choices: a committing entry's undoNextLsn
      follows the zeroing convention (the implementation's
      two sites disagree; the field is dead for winners),
      and ATT presence is association-list presence rather
      than the `firstLsn == 0` sentinel (design 04 §3
      intent). (3) Adoption carries the log
      well-formedness hypothesis `NoWriteAfterAbort`.
      (4) Snapshot correctness is hypothesised at lookup
      level (real snapshots are TreeMap-ordered); its
      discharge from the checkpoint writer is S4.1/S4.6
      territory. Axiom audit: standard only.
- [x] S4.4a Redo composition law (§6.2.5: per-record
      physiological effects — span splices via the tied
      `spliceSpans`, FPI installs, CLR effects — compose to
      the semantic write effect of `committedContentOfPrefix`)
      — COMPLETE, 2026-12-06: `Proofs/RedoCompose.lean`
      (1,049 lines). FALSIFIED as naively stated, strongest
      true form proved and recorded: the fold's final image
      does NOT equal the semantic chain's final image — for
      a prefix whose last touch of a page is a PageImage
      record, the fold installs the carried image RESTAMPED
      with that record's LSN (the implementation's
      `installPageImage`), while the chain's image keeps
      its old stamp. `redoFold_composition` proves the true
      form: byte agreement outside the stamp field
      `[8,16)` (`AgreeOffStamp`) plus the stamp law (stamp
      = LSN of the last touching record; image unchanged
      if none). Content bytes agree exactly; only the
      pageLSN stamp differs, as ARIES requires. Corollary
      engineering: the splice law needed its weakened form
      (`splice_weak_law`) because the fold's current image
      agrees with the chain's before-image only off-stamp.
      S4.4b must be stated with the same off-stamp care.
      Axiom audit: standard only.
- [x] S4.4b Redo = repeat history (§6.2.5: gated application
      of the prefix to the durable pages yields the pages the
      execution produced at the prefix end)
      — COMPLETE, 2026-12-06: `Proofs/RedoHistory.lean`
      (1,862 lines). For the GATED pass, EXACT equality
      holds (`redo_repeat_history`): under the durable-cut
      package (prefix split R₁ ++ R₂; durable image
      off-stamp-agreeing with the chain image after R₁;
      R₁'s touching records all ≤ the durable stamp, R₂'s
      all above it; the stamp discipline — durable stamp =
      R₁'s last touching LSN), the gated fold from the
      durable store and the ungated fold from the chain
      start end with the SAME image. Why exact here when
      S4.4a is only off-stamp: phase 1 leaves the durable
      image in place, and the stamp discipline identifies
      it with S4.4a's mid-image outright (stamp
      extensionality); in phase 2 the gate is open at every
      touching step and both folds install the same
      restamped effect. Bridge `gatedFold_from_recLsn`:
      starting the gated fold at the DPT recLSN segment
      agrees with the full gated fold; the one real
      discrepancy between S4.3's and S4.4a's page-touch
      notions (a spanless CLR touches for the fold but not
      for the DPT) is a pure restamp and is absorbed.
      Formulation notes in the module header (abstract
      split for the bridge; positions as LSNs via
      `UInt64.ofNat` with the single fit hypothesis
      `R'.length < 2^64`). Axiom audit: 170 theorems
      total, standard only.
- [x] S4.5 Undo correctness and termination (§6.2.6:
      prev-LSN/CLR walk reaches the first record, all ≥ the
      truncation bound; CLR-compensated result removes exactly
      the loser's effects; nested top actions preserve
      structural work)
      — COMPLETE (the walk itself), 2026-12-06:
      `Proofs/Undo.lean` (1,368 lines). `chain_spec`:
      from a start pointer, the walk visits only the
      transaction's own incarnation positions, strictly
      decreases (hence terminates and visits each record
      at most once), ends at a pointer-0 position, and —
      for a `StartOk` start — visits an incarnation update
      record iff it is not already compensated
      (`undoChain_update_mem_iff`); every update below
      the chain's end is already compensated.
      `start_ok_of_att` discharges the resume frontier for
      S4.3's true ATT loser entries (under `UndoWF` and
      S4.3's `NoWriteAfterAbort`). Explicit hypotheses
      (module header, none silent): `UndoWF` — the chain
      discipline (prev links are the greatest earlier
      incarnation position; CLR targets and the CLR stack
      discipline; antitonicity; and `genesis`: no
      incarnation position is 0, the same sentinel
      conflation S4.3 documented) — and `StartOk`.
      SCOPE SPLIT recorded: the content-level clause
      (CLR-compensated replay removes exactly the loser's
      effects) and the truncation-bound composition (with
      S4.2's `undo_suffix_preserved`) are S4.6a territory,
      as the plan composes them there; the "≥ truncation
      bound" clause here is visited ≥ `firstPos`, with
      `firstPos` tied to the ATT's `firstLsn`. Axiom
      audit: standard only.
- [x] S4.6a Recovery = committed content (§6.2.7: compose
      S4.3–S4.5 — `recover(d)` read through visibility equals
      `committedContentOfPrefix(validPrefix d)` whenever
      `open` succeeds)
      — COMPLETE under the OD-P8/R2 corrected statement,
      2026-12-06: `Proofs/P2Corrected.lean` (the corrected
      RHS `committedContentOfPrefix'` reads the prefix-time
      state — the state the prefix's own steps produce —
      and `P2DetStatement'`; `NoLossStatement'` stated for
      S4.6c) and `Proofs/RecoveryEq.lean` (2,146 lines):
      `RecoveryEq.p2Det_corrected : P2DetStatement'`
      PROVED IN FULL. All three Recovery witnesses re-run
      against the corrected RHS and now agree
      (`cex_agrees'`, `del_agrees'`, `nd_agrees'`). Proof
      spine: recovery is the fold of `abortEffect` over
      `losersOf` from the prefix state; the core
      `fold_erasure_walks` shows erasing erasable losers
      leaves every key's visibility walk at the prefix
      snapshot unchanged; loser erasability is the
      interesting point (a loser whose outcome was dropped
      was dropped by the committed arm, so its Commit
      record is in the prefix — contradicting loserhood:
      `unknown_mention_commit`). The content-level undo
      clause deferred from S4.5 is discharged in semantic
      form thereby. Hypotheses actually used: only
      `Execution` and `Linked` (both sides are computed
      from `ls` and `validPrefix d` alone). COMPOSITION
      LEVEL, stated plainly: the headline's recovery route
      is the model's semantic route, composed from the
      Stage 2/3 semantic machinery plus the erasure theory;
      the byte-level Stage 4 modules (Analysis,
      RedoCompose, RedoHistory, Undo) are typed over the
      implementation's record/page pipeline — per
      P2Statement.lean's own header, that pipeline is
      Stage 4's refinement of this route, and tying the
      two routes together is the S5.2 correspondence, not
      this headline. Axiom audit: 194 theorems, standard
      only.
      — FALSIFIED AS STATED, 2026-12-06; OD-P8 DECIDED
      BY RYO 2026-12-06: **R2** (the RHS reads the
      prefix-time committed set — transactions with a
      Commit record in the prefix — reinstating
      PROOF-PLAN §4.1's own definition text, from which
      the S0.7 artefact had deviated; Correction note in
      PROOF-PLAN §4.1). The corrected statement and the
      composition are the follow-on work below.
      `Proofs/Recovery.lean` pins
      kernel-checked counterexamples to the S0.7 headline
      `P2.P2DetStatement` satisfying every hypothesis.
      Mechanism: a transaction that writes in the prefix,
      commits only AFTER the prefix (csn above the cut),
      then takes `dropOutcome`'s committed arm has its
      status erased; an erased status reads `unknown`,
      which the §3.2 visibility treats as committed-at-0 —
      visible at EVERY cut. The RHS
      (`committedContentOfPrefix`) reads the FINAL state's
      status table at the prefix cut, so it counts the
      phantom write; the recovery route correctly treats
      the transaction as a prefix loser and erases it
      (`p2Det_falsified`, creator arm; an independent
      deleter-arm witness `p2Det_falsified_deleter`). The
      load-bearing step is the drop itself: the same
      execution without `dropOutcome` agrees
      (`noDrop_agrees`). In-prefix committers' drops are
      harmless (csn ≤ cut, `unknown` agrees at the cut).
      The §6.1 horizon lemma does not cover this (it speaks
      of active transactions' snapshot answers, not a fresh
      read of the final table below a dropped csn).
      Repair candidates (recorded in the module header,
      NONE adopted): (R1) statement hypothesis — no step
      drops the outcome of a transaction committed above
      the cut; (R2) RHS reads committed content against the
      prefix-time status table ("a Commit record in R" —
      arguably §4.1's intended reading; changes the S0.7
      artefacts); (R3) restrict `dropOutcome`'s committed
      arm in the model — diverges from the implementation's
      GC rule. Deferred items' status: snapshot correctness
      and the `CkptBound` projection are NOT discharged —
      no durable model in the tree carries ATT/DPT snapshot
      payloads (`Durable.LogRec` is kind/page only;
      `WState`'s meta is generation + named EndCheckpoint
      index), so discharge requires extending the writer
      model with what an EndCheckpoint record carries
      (separate modelling gap, independent of the repair
      choice). The content-level undo clause (from S4.5) is
      blocked by this falsification. [Resolution updates:
      the undo clause was discharged semantically by the
      R2 composition above. Snapshot correctness was
      discharged 2026-12-06 by `Proofs/SnapshotModel.lean`
      (2,024 lines): an extended writer model whose
      EndCheckpoint records carry the true ATT/DPT payload
      (the fold of the stream up to the checkpoint), with
      `xinv_of_execution` preservation and
      `snapshot_correct_of_named`. ONE precise seam,
      stated in the module: LSN fields are global while
      S4.3's fold indexes the retained log from 0, so the
      discharge is against the globally-indexed stream
      (`gone ++ dur`) in general, and matches S4.3's exact
      retained-log form verbatim when `deleted = 0`
      (`snapshot_correct_retained`); restating the
      analysis hypothesis at base offset `deleted` is the
      remaining bridge (Analysis.analyzeFrom already takes
      a base). The `CkptBound` projection remains open —
      its components are snapshot contents, which the
      snapshot model now carries, so it is statable; left
      to Gate 4's boundary if not closed before.]
      S4.3–S4.5's byte-level
      theorems are unaffected.
- [x] S4.6b Idempotence (§6.2.7: recovery of a durable state
      produced by a crashed recovery equals recovery of the
      original — crash during recovery)
      — COMPLETE, 2026-12-06: `Proofs/Idempotence.lean`
      (1,412 lines). `CrashedRecovery S extra` formalises
      the crashed recovery's appends at the full-record
      level: for each transaction, `extra`'s records are a
      prefix of its recovery append stream (CLRs, then
      Abort if needed, then End — the crash cuts each
      transaction's appends at an arbitrary point).
      Mechanism proved: `dropout_of_crashed` (a fully
      processed loser is absent from the extended stream's
      ATT — not reprocessed) and `resume_of_crashed` (a
      partially processed loser resumes exactly at the
      frontier: the extended ATT's undo pointer and undo
      chain equal the original continuation). Content
      level: `recovery_idempotent_content` /
      `idempotence_statement` — recovered content of the
      extended prefix equals `committedContentOfPrefix'`
      of the original. ONE recorded seam: the naive route
      (feeding the appends through `SnapshotModel.proj`,
      which classifies a CLR as an update-kind record) is
      FALSIFIED and pinned (`naive_falsified`,
      `naive_not_linked`) — a limitation of the S0.6
      record abstraction (kind + page only, no tx field,
      Update/CLR lumped), not a recovery-design defect;
      for the semantic route the appends are bookkeeping
      records (the runtime model's abort is the atomic
      record-free `abortEffect`, plan §3.1), while the
      full-record predicate keeps CLRs first-class for the
      mechanism results. Axiom audit: standard only.
- [x] S4.6c No-loss corollary (§4.3: every transaction
      committed at or before `lastCompletedCheckpoint` is
      reflected unless superseded by a later prefix-committed
      transaction)
      — ALSO FALSIFIED by the S4.6a witness, 2026-12-06:
      `Recovery.noLoss_falsified : ¬ P2.NoLossStatement`
      (checkpoint content at cut 0 contains the phantom
      write, recovered content is empty, and the
      supersession escape cannot fire). Its fate follows
      the OD-P8 repair decision.
      — CORRECTED FORM COMPLETE, 2026-12-06:
      `Proofs/NoLoss.lean`: `NoLoss.noLoss_corrected :
      P2.NoLossStatement'` proved. All three corrected
      readings share the one prefix-time state, so the
      corollary follows from `p2Det_corrected` plus the
      two-cut walk lemma `walk_supersede` (a §3.2 walk
      answer that changes between the checkpoint cut and
      the prefix cut does so only through a commit strictly
      inside the window — the creator or deleter arm of
      supersession; `unknown` counts at 0, hence at both
      cuts). Axiom audit: standard only.
- [x] S4.7 Failure characterisation (§6.2.8: `open` fails on
      `d` iff event F, in the conjunction form of plan §4.1 —
      both meta copies invalid *and* a needed segment missing;
      the no-EndCheckpoint case is rung-2 recoverable)
      — COMPLETE, 2026-12-06: `Proofs/FailureChar.lean`
      (732 lines). There is no `open` function in the tree,
      so the characterisation is proved at both levels and
      tied together. Durable-state level (the plan's form):
      `ladderSucceeds_iff : LadderSucceeds d ↔ ¬
      FailureEventF d` — UNCONDITIONAL, both directions
      (rung 1 = a meta copy selects; rung 2 = both copies
      invalid but a segment is retained; the
      no-EndCheckpoint rung-2 execution is pinned by a
      kernel-checked witness). Step level (`WState`):
      `open_fails_of_F` is unconditional; the converse
      `open_fails_iff` carries ONE side condition — no
      publish in flight on either copy. The condition is
      proved NECESSARY, not silently assumed:
      `pubWitness_counterexample` pins a mid-publish state
      with ¬F where no open step is enabled (so the
      unconditional step-level iff is false), and
      `isPublishing_of_crash` discharges the condition at
      every genuine open-attempt point (a crash resolves
      every in-flight publish; open is only attempted
      post-crash). Corollary for Stage 5:
      `open_begins_of_F8` — under F8, open always begins
      (rung 1, from `validMeta`), the base of S5.1's
      unreachability corollary. Axiom audit: propext /
      Quot.sound only.
- [x] Gate 4 — axiom audit re-run; boundary statement refreshed
      — CLOSED, 2026-12-06: full-library audit re-run on
      the integrated tree (coordinator): **225 theorems,
      only propext / Classical.choice / Quot.sound,
      sorryAx 0**; main build 267 jobs green. Boundary
      statement refreshed above (P2-det corrected form
      proved; falsified S0.7 forms remain on record;
      Stage 5 items named). STAGE 4 COMPLETE.

## Stage 5 — probability layer + correspondence

- [x] S5.1 Probability deliverable per OD-P1 (§6.2.9): under
      Option A — F unreachable under the premises (corollary
      of S4.1 + S4.7) plus the crash-window enumeration (meta
      publish, truncation unlink/dir-sync, recovery itself,
      fresh-database creation — each shown safe or out of
      scope); under Option B — the measure bound with the
      corrected `q³`-shaped leading term and the independence
      caveat recorded (plan §4.2)
      — COMPLETE (Option A), 2026-12-06:
      `Proofs/Probability.lean`. Headline:
      `Probability.f_unreachable` — for every reachable
      `WState`, `¬ FailureEventF w.d` (via
      `f8_of_execution` + `f_unreachable_of_F8`: F8's
      `validMeta` gives rung 1 of the ladder, closed by
      `ladderSucceeds_iff`; a second, step-level proof via
      `open_begins_of_F8` is also recorded). Crash-window
      enumeration in the module header: W1 meta publish in
      flight — SAFE (F8 publish discipline; a crash
      resolves in-flight publishes, and the §4.2 candidate
      counterexample — torn publish of checkpoint N+1 plus
      truncation past E_N — is impossible because publish
      precedes unlink and truncation is bound-limited);
      W2 truncation unlink/dir-sync — SAFE (naming meta
      durable first, three-term bound, current segment
      never deleted; S4.1 + S4.2); W3 recovery itself —
      SAFE (S4.6b idempotence; a crash during rung-2
      republish lands on rung 2 again); W4 fresh-database
      creation — OUT OF SCOPE (no completed checkpoint for
      the §4.1 guarantee to refer to), with
      `f_unreachable_initial` recorded so it is not an
      invariant hole. The real-world "< 1 %" lives only in
      the premise exclusions (A9-violating corruption,
      common-cause loss of ≥ 3 independent durable
      locations), stated in the header with the verbatim
      boundary: no OD-P1 option yields an unconditional
      proved "≥ 99 %". Axiom audit: 232 theorems, standard
      only (the new seven use propext / Quot.sound only).
- [x] S5.2 Correspondence inventory complete
      (`Proofs/Correspondence.md`): every model step and
      recovery pass mapped to its implementation function and
      design section, incl. the publish-aborted-without-undo
      obligation, the ww-predecessor agreement around
      aborted versions, and the read-path chain-stability
      obligation (model reads a resolved chain atomically;
      the implementation materialises it after latch release,
      backed by the deferred-free rule of commit `74364fc`,
      design `06` §5.3 — argued tier, not machine-checked);
      remaining gaps named, none hidden
      — COMPLETE, 2026-12-06: `Proofs/Correspondence.md`
      (548 lines): 17 runtime-step rows, 16 durable-step
      rows, 5 pure-tie rows, 8 recovery-pass rows, the
      three named obligations as subsections, and 11 named
      gaps (G1–G11). ONE gap found that the boundary had
      not separately named — G4: the headline is proved
      about P2Statement's ABSTRACT `validPrefix`, while
      `Proofs/ValidPrefix.lean`'s byte-level scanner prefix
      is proved to be a record prefix under its five stop
      conditions; substituting the byte-level prefix for
      the abstract one in Theorem P2-det was recorded in
      ValidPrefix.lean's header as Stage 4 work, but no
      Stage 4 module discharges it — their agreement under
      encoding is not in the tree. It is part of the
      two-route tie named above, now itemised as G4.
- [x] S5.3 Final axiom audit (`#print axioms` over all
      headline theorems); proven/unproven boundary finalised
      here, including the verbatim sentence: **no OD-P1
      option yields an unconditional proved "≥ 99 %"**;
      headline theorems restated exactly as proved
      — COMPLETE, 2026-12-06 (coordinator): full-library
      audit re-run on the integrated tree — 232 theorems,
      axiom sets ⊆ {propext, Classical.choice, Quot.sound}
      (154 all three, 31 propext+Quot.sound, 47 propext
      only), sorryAx 0; main build 269 jobs green. Boundary
      finalised in the section above, with the verbatim
      sentence and the headlines restated exactly as
      proved.
- [x] Gate 5 — proof effort complete as scoped; open residuals
      (if any) listed here in the original port's
      open-checkbox style
      — CLOSED, 2026-12-06. THE PROOF EFFORT IS COMPLETE
      AS SCOPED (Stages 0–5). Open residuals, in the
      original port's open-checkbox style:
      - [ ] S3.5 Form 2 corollary (optional/droppable —
            left open at Gate 3 by design)
      - [ ] The two-route tie in full (semantic recovery
            route vs byte-level pipeline), incl. G4 (the
            byte-level/abstract `validPrefix` substitution)
            and the analysis hypothesis restated at base
            offset `deleted` — argued tier in
            `Proofs/Correspondence.md`, not machine-checked
      - [ ] The `CkptBound` projection from the snapshot
            model (statable since SnapshotModel; not done)
      - [ ] OD-P2 (visibility-walk tie) — deferred at S0.2,
            never on the critical path
      None of these is a proved-statement gap: each is a
      named strengthening or tie that the scoped effort
      explicitly did not claim.

## Stage 6 — torn data pages (commissioned by Ryo 2026-12-06,
after Gate 5)

Ryo's direction: the F-11 landed-or-absent assumption
excludes exactly the case he originally wanted the
probability for — a page torn by the checkpoint's own
write-back (or a victim write whose data sat in the OS
cache) whose retained log holds no FPI at/after its
recLSN (the FPI having been truncated at a checkpoint
completion). Admit torn data pages and prove the
restricted form; and, alongside (not necessarily in
Lean), describe a probabilistic model of that
unrecoverable case with its variables identified.

- [x] S6.1 Torn-page durable model + FPI-coverage
      invariant: extend the durable model so a page
      write-back may resolve TORN (the durable page image
      unusable except via a PageImage install); model the
      FPI discipline (an FPI precedes the first
      post-checkpoint span record for a page — design `03`
      §3.2 / `04` §5); prove as an invariant over the
      writer steps that for every page, the retained log
      from its recLSN contains an FPI before the first
      span record, or the page's durable image is intact —
      including that the truncation bound retains that
      FPI (the bound is ≤ every page's recLSN ≤ the FPI
      position)
      — COMPLETE 2026-12-06, WITH THE COMMISSIONED
      INVARIANT **FALSIFIED** (`Proofs/TornPages.lean`,
      4,704 lines; `TInv` 22 fields over the extended
      writer model; build 271 jobs; audit standard axioms
      only, sorryAx 0; coordinator re-verified on the
      integrated tree). The recLSN used is the
      ANALYSIS-REBUILT one (seed = runtime DPT snapshot
      taken just after BeginCheckpoint; add-if-absent scan;
      never advanced by write-backs). With it, coverage is
      equivalent to "the record at `anaRecLsn(p)` is an
      FPI", and two discipline-respecting executions,
      kernel-pinned by `decide`, violate it:
      (α) seed-carries-span — page modified in an epoch
      (FPI, spans), written back, re-dirtied by a span
      (no new FPI), still dirty at the next Begin ⇒ the
      snapshot seeds (p, span-position); the rebuilt
      recLSN is that span; a later FPI cannot rescue.
      (γ) the snapshot-timing case — FPI at x=2, page
      clean at C1's Begin (absent from the snapshot),
      re-modified at y=5 inside C1's window without a new
      FPI, C1 completes with bound 4 > x and truncation
      unlinks the FPI; a later write-back tears ⇒ rebuilt
      recLSN = 5 (an Update), no FPI at/after it ⇒
      Corrupt. Coordinator question (a) answered NO:
      design `03` §4.1/§4.2/§5.1 do not exclude (γ) —
      nothing re-derives the snapshot or the bound at
      completion, and no bound term accounts for pages
      absent from the snapshot but modified in (B, E).
      (γ) also falsifies design `03` §3.2's confinement
      sentence (the tear comes from a later ordinary
      write-back, not the checkpoint's own); (α) falsifies
      its guarantee sentence (the page WAS modified after
      the last completed checkpoint, yet no FPI sits
      at/after its seeded recLSN). The plain
      flush-then-re-modify case is NOT exposed by itself.
      Strongest true forms PROVED: `epoch_first_touch`
      (every span is preceded in its own epoch by an FPI
      for the page — the discipline itself holds);
      `anaRecLsn_retained` (a rebuilt recLSN is a retained
      durable position and every bound in force is ≤ it —
      the truncation-retention clause in the form that
      holds); `coverage_of_fpi_at_recLsn` (record at the
      rebuilt recLSN is a PageImage ⇒ covered);
      `span_shape` (record at the rebuilt recLSN is a span
      ⇒ an FPI for the page exists EARLIER in the same
      epoch: the FPI is never missing, it predates the
      recLSN — and in (γ) is already truncated);
      `naive_coverage_falsified` (the commissioned form,
      from the (γ) witness). NOTE: unlike S4.6a, this
      falsification is in the DESIGN's argument as written
      (`03` §3.2/§4.1, `04` §5, bound `05` §5.1 lineage);
      whether the C++ implementation shares it is a
      correspondence question not yet checked. S6.3's
      unrecoverable event is exactly shapes (α)/(γ).
- [x] S6.2 Restricted P2-det with torn pages (RE-SCOPED
      after the S6.1 falsification): against S6.1's
      `anaRecLsn`/`covered` — recovery yields the
      corrected committed content whenever every torn
      page is covered (the record at its rebuilt recLSN
      is a PageImage); and the failure side characterised
      — open fails (the Corrupt case) iff event F holds
      (meta/segment side) or some torn page is uncovered:
      a span at its rebuilt recLSN (shapes (α)/(γ)), or —
      the antecedent S6.1 left open — a torn page absent
      from the rebuilt DPT entirely (where `covered` is
      vacuous; settle whether that case is reachable and
      what recovery does with it)
      — COMPLETE 2026-12-06 (`Proofs/TornRecovery.lean`,
      436 lines; build 273 jobs; audit standard axioms
      only, sorryAx 0; coordinator re-verified on the
      integrated tree). Case-1 verdict: a torn page
      absent from the rebuilt DPT is REACHABLE in the
      model — kernel-pinned witness δ: page torn, then a
      checkpoint snapshots the post-crash empty frame and
      publishes an empty DPT, and a second crash leaves
      the page torn with `anaRecLsn = none` and `covered`
      vacuously true; open does NOT fail (¬ F) and the
      page is never repaired — the corruption is SILENT.
      Named caveat (argued, design level): the model's
      post-crash frame reset has no recovery step; design
      `04` §5 item 3 + §7 (redo marks pages it applies to
      dirty; the recovery-end checkpoint writes back all
      dirty pages before opening) argue the implementation
      excludes this interleaving — correspondence caveat,
      not settled here. Consequence, pinned:
      `naive_restricted_condition_insufficient` — the
      naive "every torn page covered" condition is NOT
      sufficient. Restricted headline PROVED as
      `p2Det_torn_restricted` with the NON-VACUOUS
      condition (∀ torn page, `fpiAtRecLsn`): recovered
      content = corrected committed content, by collapsing
      `openFailsT` to F and applying `p2Det_corrected`.
      Failure characterisation PROVED against the defined
      predicate `openFailsT` (F ∨ ∃ torn page with a span
      at its rebuilt recLSN), both directions
      (`openFailsT_iff_covered_form`), plus the
      all-FPI collapse (`openFailsT_iff_F_of_all_fpi`).
      Bridges named in the module header: B1 semantic
      identification (hypothesis-carried, Stage 5
      two-route seam); B2 pipeline identification
      (argued, `04` §5 + F-11 fetch analysis); B3 case-1
      implementation reachability (argued above).
      Remaining Stage 6 item: Gate 6 (final audit +
      boundary update).
- [x] S6.3 Probabilistic model of the unrecoverable case
      (document, not Lean): the event defined exactly
      (crash during an exposed write-back ∧ torn landing ∧
      no FPI at/after recLSN in the retained log);
      variables identified and the probability expressed
      through them; illustrative parameter values and
      sensitivity — `lean/overview/` document, Japanese
      — COMPLETE, 2026-12-06:
      `lean/overview/torn-page-probability-model.md`.
      Variables: λ (crash rate), T (checkpoint interval),
      N (write-backs per checkpoint), τ (per-write-back
      exposure window until durable), p_t (torn-landing
      probability given an interrupted write; decomposed
      as reach × partial, with storage-class ranges),
      f (exposed fraction of write-backs — a free
      parameter in [0,1]; no value is derivable from the
      documents — and S6.1 later falsified the design's
      confinement of exposure to the checkpoint's own
      write-back set, see the S6.1 record and the
      addendum's workload decomposition of f via
      E ≈ R), s
      (sectors per page, inside p_t only). Headline
      (first order): `P_year ≈ λ · p_t · f · N · τ / T`;
      since N scales with T, the yearly risk is to first
      order independent of the checkpoint interval — the
      levers are f, τ, p_t, λ. Illustrative examples
      (assumptions, not measurements): PLP NVMe ≈
      3.3×10⁻⁶/year; no-PLP SSD with poor power ≈
      3.3×10⁻²/year. Coordinator fix on integration: the
      per-cycle formula's rate-unit convention is now
      stated explicitly (the draft mixed per-year and
      per-second readings of λ).
- [x] Gate 6 — audit re-run; boundary updated
      — CLOSED, 2026-12-06. Final audit on the integrated
      tree (coordinator re-run): build 273 jobs green;
      252 audited theorems, all depending only on subsets
      of the three standard axioms, sorryAx 0.
      STAGE 6 BOUNDARY (final form): the Stage 0–5
      theorems still rest on the F-11 landed-or-absent
      assumption — Stage 6 does not retroactively change
      their premises. What Stage 6 adds: (1) a torn-page
      extension of the durable/writer model in which the
      commissioned FPI-coverage invariant is FALSE
      (shapes (α)/(γ), kernel-pinned), and with it two
      sentences of design `03` §3.2 as written (the
      guarantee sentence by (α), the confinement sentence
      by (γ)) — a design-argument gap, with
      implementation correspondence unchecked; (2) the
      strongest true forms (`epoch_first_touch`,
      `anaRecLsn_retained`, `coverage_of_fpi_at_recLsn`,
      `span_shape`); (3) the restricted headline
      `p2Det_torn_restricted` under the non-vacuous
      condition (a PageImage AT every torn page's rebuilt
      recLSN) and the failure characterisation against
      `openFailsT`, with bridges B1–B3 argued, not
      machine-checked; (4) the case-1 result: a torn page
      absent from the rebuilt DPT is reachable in the
      model and corrupts SILENTLY (open succeeds), with
      its implementation exclusion argued from design
      `04` §5/§7 (bridge B3), not settled; (5) the S6.3
      probability model, whose unrecoverable event is
      exactly shapes (α)/(γ) and whose exposure fraction
      f is a workload-driven free parameter (E ≈ R), not
      a quantity the design's ordering pins to ~0. Open
      follow-ons, none started: a design fix for the
      (α)/(γ) gap (e.g. FPI on first modification after
      write-back, or a completion-time bound accounting
      for (B, E) first-touches) with re-proof; checking
      the C++ implementation against shapes (α)/(γ)/(δ).

## Stage 7 — design fix + re-proof + implementation check
(commissioned by Ryo 2026-12-06, as the Stage 6 follow-ons)

Fix adopted (coordinator's choice, stated to Ryo with its
cost): change the FPI trigger from "first modification
after a completed checkpoint" to "first logged change
since the page's last write-back" — the classic
per-page form. It removes (α) (the re-dirtying span is
preceded by a fresh FPI at exactly the seeded recLSN)
and (γ) (the in-window re-modification carries its own
FPI at its recLSN, which is ≥ B ≥ any bound) at the
root. Cost: more PageImage records — one 4 KiB image on
the first modification after every write-back, so WAL
volume grows with flush frequency under pool pressure.
The alternative (seed recLSN at the epoch FPI position;
no WAL growth, extra DPT bookkeeping + snapshot format
change) was considered and not adopted. (δ) is not a
coverage case and is not addressed by this fix; it is
covered by the implementation check below.

- [x] S7.1 Implementation check: does the C++ code
      (ryogrid/JomoDB_Zeta master, src/) actually admit
      shapes (α), (γ), (δ)? File:line evidence for: the
      PageImage trigger condition as coded; checkpoint
      snapshot timing and contents; the truncation bound
      computation; write-back's effect on DPT/frame
      state; recovery's torn-page fetch path; and for
      (δ), whether redo marks applied pages dirty and
      the recovery-end checkpoint writes back all dirty
      pages (design `04` §5 item 3 + §7, bridge B3)
      — COMPLETE 2026-12-06 (static audit, read-only).
      Verdicts: (α) ADMITTED in the implementation;
      (γ) ADMITTED; (δ) EXCLUDED in the implementation.
      Key code facts: the FPI trigger as coded
      (`src/core/tx.cpp:751-754`) fires only when the
      page's stamp predates `last_checkpoint_end_lsn`
      (advanced only at checkpoint completion) — a
      re-modification after a write-back emits no FPI,
      exactly as designed; `note_page_record`
      (buffer_pool.cpp:190-209) sets recLSN to the
      dirtying record (span if no FPI); write-back
      clears it (:163-164); the checkpoint snapshot is
      taken just after Begin and the bound
      min(redo_start, B, ATT firsts) is computed from
      it with NO completion-time re-derivation and no
      (B, E) first-touch term (checkpoint.cpp);
      analysis adopts the EndCheckpoint DPT as seed and
      never lowers it (recovery.cpp:148-150, 164-169);
      the redo gate skips records below recLSN
      (:1166-1167). (γ) refinement: even if the FPI's
      segment survives truncation, the pre-B FPI is
      structurally unusable — analysis seeds from the
      new snapshot and scans from B, so the repair
      failure is sealed when the EndCheckpoint is
      adopted; truncation only makes it permanent.
      (δ) excluded because BOTH B3 mechanisms exist in
      code: redo marks applied pages dirty with the
      FPI's LSN as recLSN (recovery.cpp:319-321,
      296-297), and the recovery-end checkpoint is
      sharp — flush_all + sync_db before the snapshot,
      before open (recovery.cpp:1530-1534;
      db_inner.cpp:756-765). Residuals: a page already
      (α)/(γ)-uncovered at the first crash fails open
      loudly (Corrupt), not silently; a tear of the
      recovery-end checkpoint's own flush is the
      design's stated checkpoint-write-back case.
      NO mechanism-level divergence between design and
      code anywhere checked — the divergence is between
      design `03` §3.2's claim sentences and the
      design's own procedures (= the code): the Stage 6
      falsifications of (α)/(γ) apply to the
      implementation as-is, not just to the model.
- [x] S7.2 Design fix: design-mvcc `03` §3.1 trigger 1
      rewritten in place to the since-write-back form
      (trigger 2 unchanged), with `03` §3.2 and `04` §5
      and any other references updated to match — direct
      in-place rewrite, no revision-history framing
      — COMPLETE 2026-12-06. Trigger 1 now reads "First
      modification since the page's last write-back"
      (PageImage of the pre-modification content, under
      the modifying transaction). Touched: `03` (§1 item
      3, §2 record table, §2.6, §3.1 preamble + trigger 1
      + the runtime test — now the frame's clean/dirty
      distinction, the `page_lsn < last_ckpt_end_lsn`
      test is gone — §3.2 restated: for every DPT page a
      PageImage exists AT its recLSN, since the recLSN
      record is the PageImage itself; the DPT-absent
      residual kept honestly and closed on the recovery
      side; §5.1 parenthetical; §7 bullet), `04` (§2, §5
      repair passage — Corrupt is now a defensive case
      reachable only if the trigger was bypassed; §6.1;
      A3; O1 phrase), `00` (two bullets), `05` §4.2,
      `06` §5.1. Final grep sweep: remaining "since the
      last checkpoint" hits are scheduling triggers, not
      the FPI trigger.
      SUPERSEDED the same day: when Ryo withdrew the
      fix (see Gate 7), this rewrite was reverted and
      replaced by the claim-sentence corrections
      recorded there; the text above describes the
      withdrawn design, kept as the record of what was
      prepared.
- [x] S7.3 Re-proof: in the torn model with the fixed
      discipline, coverage holds unconditionally — every
      page present in the rebuilt DPT has a PageImage at
      its rebuilt recLSN, so every DPT-present torn page
      is covered; the S6.2 restricted headline's coverage
      hypothesis is thereby discharged for DPT-present
      torn pages (the (δ) absence case remains separate)
      — COMPLETE 2026-12-06 (`Proofs/TornPagesFixed.lean`,
      4,519 lines; variant step `tnextF` = tnext with the
      fpi ghost reinterpreted per dirty episode:
      write-back removes the page from fpi, endCkpt no
      longer clears it, crash resets it; `FInv` 27
      fields; build 275 jobs; audit 270 theorems total,
      standard axioms only, sorryAx 0). Headline:
      `fpi_at_reclsn` — under FInv, whenever
      `anaRecLsn tw p = some q`, the record at q IS a
      PageImage (exactly the expected form, both seed
      and scan cases); corollaries `covered_of_fpiF`,
      `fpiAtRecLsn_of_torn` (S6.2's hypothesis discharged
      for DPT-present torn pages), and the composed
      headline `p2Det_torn_restrictedF` (hypotheses: the
      Execution/Linked package + no torn page DPT-absent
      + ¬openFailsT). (α)/(γ) exclusion kernel-pinned:
      the fixed step REFUSES the old witnesses
      (`gamma_refused` at the bare Update index 9,
      `alpha_refused` at index 7), and the repaired
      executions (PageImage inserted where the trigger
      forces it) are covered (`gammaFixed_covered`,
      `alphaFixed_covered`). Flagged modelling choice:
      the crash arm sets fpi := [] rather than
      recomputing over surviving history — justified by
      design `04` §5 item 3 + §7 (recovery redoes every
      dirty page and the recovery-end checkpoint writes
      them all back before open, so every episode closes
      across a crash), code-verified in S7.1. (δ) is NOT
      claimed: the restricted headline keeps the explicit
      no-DPT-absent-torn hypothesis, with B3/S7.1 as its
      separate exclusion.
- [x] S7.4 C++ code fix (commissioned by Ryo
      2026-12-06): apply the since-write-back FPI
      trigger in src/ (the trigger site is
      `src/core/tx.cpp`'s `append_fpi_if_needed`, per
      S7.1); build + full test suite; regression
      evidence that a first modification after a
      write-back now emits a PageImage (closing (α)/(γ)
      in code)
      — WITHDRAWN by Ryo 2026-12-06 before completion:
      the WAL cost of the since-write-back trigger is
      not negligible, and he accepts recovery at the
      current probabilistic level (the S6.3 model). The
      agent was stopped mid-work; its partial edits
      (tx.cpp, buffer_pool.cpp/.hpp) were reverted from
      the pristine master copy and verified clean by
      diff.
- [x] S7.5 Lean port mirror (commissioned by Ryo
      2026-12-06): the same trigger change in the Lean
      implementation port (lean/, implementation
      modules only — not Proofs/); full port test
      suites green
      — WITHDRAWN with S7.4 (same decision). The agent
      was stopped; it had worked only in its isolated
      copy, which is discarded.
- [x] Gate 7 — closed by Ryo's decision, 2026-12-06.
      Stage 7 outcomes: S7.1 stands (the implementation
      admits (α)/(γ); (δ) is excluded in code). The
      since-write-back fix was designed (S7.2), proved
      correct against the torn model (S7.3,
      `Proofs/TornPagesFixed.lean` in the isolated copy
      ~/workspace/stage7-s73 — completed but NOT
      integrated into the proof tree, since the design
      it proves was not adopted), and then NOT applied:
      Ryo withdrew S7.4/S7.5 on cost grounds and accepts
      the (α)/(γ) residual at the S6.3 probabilistic
      level. Design-doc disposition: S7.2's rewrite was
      reverted (the docs again describe the coded,
      checkpoint-based trigger), and instead the two
      falsified claim sentences were corrected in place
      — `03` §3.2 now records both seeding interleavings
      as known holes in the guarantee (with a pointer to
      the S6.3 probability model), and `04` §5's repair
      passage no longer confines the no-FPI case to the
      checkpoint's own write-back. No audit re-run is
      needed: the integrated proof tree is unchanged
      since Gate 6 (252 theorems, sorryAx 0).

## Stage 8 — (α)-only countermeasure applied to code
(commissioned by Ryo 2026-12-06, after the Stage 7
withdrawal)

The seed fix, (α) only: the runtime remembers, per page,
the position of the FPI emitted for it in the current
checkpoint epoch (trigger 1 and trigger 2 emissions);
the memory survives write-backs and frame evictions
within the epoch, and an entry may be dropped only once
the page is clean at a checkpoint completion (a later
first modification then fires trigger 1 and records a
fresh FPI) or when a newer FPI supersedes it. The
checkpoint snapshot seeds such a page's DPT entry AT
that FPI position instead of the frame's span-valued
recLSN; redo_start and the truncation bound follow the
seed, so the FPI is both reachable and retained. No new
WAL records. (γ) is explicitly NOT addressed (a page
absent from the snapshot has no seed to adjust), and the
unmodified-page checkpoint-write-back case is untouched.
CORRECTION during integration (2026-12-06): the seed is
the epoch entry itself, NOT min(entry, frame recLSN) as
first drafted — when a checkpoint completes mid-episode
and the page is modified again, trigger 1 fires and the
entry is refreshed to an FPI AFTER the frame recLSN;
seeding at that (newer) FPI is correct (its before-image
already reflects the earlier span), while the min would
have left that interleaving unrepaired. The C++
implementation seeds at the entry; the Lean port's
first implementation used the min and was corrected to
match at integration.

- [x] S8.1 C++ implementation of the seed fix (src/ +
      tests/), with the design docs updated to match
      (`03` §3.2: (α) removed from the known holes, (γ)
      kept; the snapshot/DPT description states the
      seed rule)
      — COMPLETE 2026-12-06. Mechanism: `epoch_fpi_`
      (page → LSN map) inside BufferPool under the
      pool's existing mutex (the snapshot reads frame
      recLSN and epoch entry under one lock);
      `note_page_fpi` records at every PageImage append
      site found by grep (7 sites / 8 call points: tx
      trigger 1, tx trigger 2 both branches, vacuum
      sink ×3, recovery undo sink ×2). PageRewrite sites
      deliberately do NOT record (a rewrite is a
      post-image; its own note_page_record anchors the
      frame at an installable whole-image record, so
      the (α) hole does not arise through it).
      `snapshot_dirty_pages()` seeds at the epoch entry
      when present, else the frame recLSN;
      checkpoint.cpp unchanged — redo_start and the
      §5.1 bound follow the seeded values, so the FPI's
      segment is retained whenever the page is dirty at
      a snapshot. Pruning: `prune_epoch_fpi()` drops
      entries for pages not currently dirty in any
      frame (non-resident = clean, since eviction
      writes dirty pages back), called from
      `DbInner::note_checkpoint_end` — the single point
      every completion passes through. Recovery
      interplay verified: redo records nothing; undo's
      emissions record, then the sharp recovery-end
      checkpoint flushes everything and the prune
      empties the map, so the post-open epoch restarts
      coherently. Named behaviour: seeding can use an
      epoch entry NEWER than the frame recLSN (page
      carried dirty across a completion, then modified
      — trigger 1 refreshes the entry); seeding at the
      newer complete image is correct and is what the
      Stage 8 text prescribes. Verification: clean
      build; ctest 33/33 passed; NO existing test pinned
      the old seed, so none was updated. New tests:
      buffer_pool_test::epoch_fpi_seed_rule (unit: seed
      stays at the FPI position across write-back,
      re-dirty, and forced eviction; lapses after a
      clean prune) and checkpoint_test::fpi_seed_rule
      (end-to-end: EndCheckpoint DPT = {root: FPI
      position, control: its publication position},
      redo_start follows, the FPI record survives
      truncation, the entry lapses at the completion
      that found the page clean). Crash-level torn-(α)
      recovery is NOT covered by the harness (its crash
      tests copy files at quiescent points and cannot
      tear a specific write-back); the evidence rests on
      the two tests above. Docs: `03` §4.1 step 2 states
      the epoch memory + seed rule; `03` §3.2 — (α)
      removed from the known holes, (γ) and the
      unmodified-page case kept; `04` §5 one sentence
      updated; 00/05/06 swept, no seed statements.
- [x] S8.2 Lean port mirror of the seed fix
      (implementation modules only); full port suites
      — COMPLETE 2026-12-06. Mirror in 5 implementation
      files: `epochFpi : Std.TreeMap PageId Lsn` in
      PoolState (JomoDB/BufferPool.lean) beside the
      frames under the pool mutex;
      `noteEpochFpi` wired at every trigger-1/trigger-2
      append (Tx sink incl. stream publications,
      Vacuum sink incl. the leaf-rewrite FPI,
      Recovery undo sink); `pruneEpochFpi` called from
      `DbInner.noteCheckpointEnd`; `snapshotDirtyPages`
      seeds at the epoch entry when present (after the
      integration correction from the min rule — see
      the Stage 8 correction note; C++ parity confirmed
      by direct read of the C++ seeding code).
      Recovery interplay verified in the port: the
      recovery-end sharp checkpoint leaves every page
      clean, so its prune empties the map and the epoch
      restarts coherently at open. Verification: build
      green (273 jobs); full suites **1,477,566 checks,
      0 failures** (baseline 1,477,523 + 23 for
      `epochFpiSeed` + 20 for `epochFpiSeedLateFpi`, the
      mid-episode scenario added with the seed-rule
      correction: span-only episode, mid-episode
      completion, later FPI after the frame recLSN, and
      the next checkpoint seeds AT that FPI — the
      assertion a min rule fails). No existing
      expectation or transcript changed in either run.
      Baseline honesty note: the implementer's pre-fix
      baseline run was killed by a runtime restart; two
      spill checks failed in its partial output and pass
      in both fixed runs — the known timing-flake family
      on this VM, in code the fix does not touch.
- [x] Gate 8 — integration verified (builds + suites
      on the integrated tree); boundary updated
      — CLOSED 2026-12-06. Verification: C++ clean
      build, ctest 33/33 (incl. the two new seed-rule
      tests). Lean port: build green (273 jobs) and
      full suites 1,477,566 checks, 0 failures on the
      isolated integration copy (byte-identical
      sources); the integrated tree also builds green
      (273 jobs, axiom audit standard-only). A full
      suite re-run on the integrated tree under load
      showed failures ONLY in the documented
      timing-flake family (spill ×2, scanvacuum ×1 —
      scheduler/vacuum wall-clock checks that also
      failed in the pre-fix baseline run in this
      environment and pass in both isolated fixed runs;
      the fix touches no spill/vacuum accounting).
      Named residual (NOT fixed, out of scope): a
      first modification landing in the narrow window
      between the EndCheckpoint append and
      `note_checkpoint_end` can escape the epoch's FPI
      (the trigger's reference point then advances
      past it) — a pre-existing (γ)-family boundary
      race, present identically before the fix and in
      both implementations; there is no epoch FPI to
      seed to, so the seed rule cannot cover it.
      (γ) itself remains open, as scoped.
