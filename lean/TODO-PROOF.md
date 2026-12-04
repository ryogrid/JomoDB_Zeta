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
  FALSIFIED (plan review, semantics F1): design `01` §2's
  interposition execution — T1 reads `k = 10` from its
  snapshot, T2 commits `k = 100`, T1 supersedes the 100 with
  11 and commits — forms the cycle `T1 →rw T2 →ww T1` with a
  single rw edge, hence no dangerous structure. Root cause:
  the Fekete argument rests on first-committer-wins, which
  this design explicitly rejects (OD-5). Strongest true form
  adopted as the headline (plan §3.3): **every cycle contains
  a dangerous structure or an interposition edge** (a ww edge
  `Ti →ww Tj` with `csn(Ti) > S(Tj)`).
- **P1, single-rw strengthening** — "dangerous structure or a
  single-rw interposition cycle". FALSIFIED: the chained
  four-transaction cycle `A →rw B →ww C →rw D →ww A`
  (plan §3.3, Form B) has two non-consecutive rw edges and a
  single interposition edge (`D →ww A`). The headline is
  therefore stated at edge level; the 2-cycle is the minimal
  exhibit, not the general form.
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

- Machine-checked (when the stages below complete): P1 and
  P2-det about the model; the pure codec and `spliceSpans`
  ties; the Stage 0 falsification artefacts.
- Argued, not machine-checked: the correspondence inventory
  (`Proofs/Correspondence.md`), including the
  publish-aborted-without-undo path and ww predecessor
  agreement around aborted versions.
- Assumed: the premise set (plan §1), mutex/latch atomicity,
  and (pending S0.6) page write-back landed-or-absent.
- Not claimed: liveness/fairness, performance, an
  unconditional proved "≥ 99 %" for P2 (plan §4.2), and the
  C++ implementation directly.

## Stage 0 — statement formalisation and form pinning

- [ ] S0.1 `Proofs` lib target in lakefile.lean; `Proofs.lean`
      root; narrow import graph decided and recorded (import
      `JomoDB.LogRecord`, `JomoDB.MetaPage`, `JomoDB.Page`,
      `JomoDB.PageDiff`, `JomoDB.Crc32c` by name, not the
      `JomoDB` root — plan §6.4, F-19); `AxiomAudit.lean`
      skeleton; no-`sorry` rule recorded
- [ ] S0.2 OD decision gate — OD-P0 (interposition exception:
      accept as proved boundary vs revisit the design), OD-P1
      (probability model A/B/C), OD-P2 (visibility-walk tie),
      OD-P3 (streaming in the model), OD-P5 (faithful
      dropOutcome), OD-P6 (copy original-port lemma files),
      OD-P7 (scope exclusions) put to Ryo; decisions recorded
      here. Before S0.3: OD-P5 changes the model, OD-P2
      changes Stage 1/4 scoping (F-22)
- [ ] S0.3 Model core: `State` with finite association-list
      representations throughout (status, locks, waiting,
      registry, content, per-transaction info, collection-round
      bookkeeping), `Step` (decidable; `deadlockAbort` victim
      test a finite check), `Execution`; visibility function
      with the hoisted self-deleter order (plan §3.2);
      `dropOutcome` in both arms (plan §3.1). `Bool`-valued
      predicates; structural recursion only, no `partial def`
- [ ] S0.4 Cycle-form pinning by exhaustive search over tiny
      executions (≤ 4 transactions, ≤ 4 keys, genesis versions
      allowed): every cycle in every searched execution
      contains a dangerous structure or an interposition edge.
      Pinned three-part artefacts (execution term, computed
      graph via the `Bool` edge functions, relational-cycle
      proof): design §2 write-skew execution; design §2
      interposition 2-cycle (falsifies the commissioned P1
      form); chained 4-cycle (falsifies the single-rw form)
      [parallel with S0.3's latter half]
- [ ] S0.5 P1 stated: graph as a function of the execution,
      `Bool` edge predicates (ww/wr/rw, incl. the
      tombstone-absent and never-visible rw cases),
      dangerous-structure and interposition-edge definitions,
      Theorem P1 (plan §3.3), WriteSkew/ReadSkew/Interposition
      classification predicates
- [ ] S0.6 Minimal writer/crash durable model (`DurableState`
      + flush/crash steps — enough to exhibit End-durable /
      publish-torn); torn-data-page decision taken and
      recorded here, checked against `recovery.cpp`'s
      fetch-failure paths (recommendation: page write-back
      landed-or-absent as a named platform assumption in
      `DurableStateOk` — plan §4.1, F-11)
- [ ] S0.7 P2 stated over the S0.6 model: segmented
      `validPrefix` specification, `lastCompletedCheckpoint`,
      `committedContentOfPrefix` (semantic, csn-order —
      plan §4.1), Theorem P2-det (prefix-end headline),
      no-loss corollary, failure event F (plan §4.1 form);
      lagging-meta probe (plan §5.3 (iii)) pinned
- [ ] Gate 0 — statements frozen; boundary statement above
      refreshed; axiom audit trivially clean (no proofs yet)

## Stage 1 — pure ties [parallel with Stage 2]

- [ ] S1.1 De-privatisation sub-step: drop `private` markers
      on codec helpers needed by the ties (22 in
      `LogRecord.lean`, 19 in `MetaPage.lean`, 25 in
      `Page.lean`) — visibility only, no body changes,
      diff-verified (F-8)
- [ ] S1.2 Bytes/Crc lemma files copied-adapted from the
      original port (OD-P6) with provenance note; CRC test
      vector by the symbolic table-entry method [parallel]
- [ ] S1.3 LogRecord codec round trips
      (`decodeLogRecord ∘ encodeLogRecord = id` on well-formed
      records) + framing/prefix lemma [parallel]
- [ ] S1.4 Segmented `validPrefix`: definition over the
      segment byte model reproducing the scanner's five stop
      conditions (segment-end padding, verified zero padding,
      torn tail, CRC/decode failure, stream end); proved a
      record prefix (F-12)
- [ ] S1.5 MetaPage encode/decode round trip + selection;
      Page seal/verify checksum (second half is the cut
      candidate if Stage 1 must shrink — F-17) [parallel]
- [ ] S1.6 `spliceSpans` tie (mandatory — F-10): the model's
      page-effect function is the implementation's
      `PageDiff.spliceSpans`, with its forward/backward splice
      laws

## Stage 2 — P1 model invariants

- [ ] S2.1 Well-formedness preservation (plan §6.1.1: chain
      order by creation, creator/deleter written once, single
      active creator/deleter at a locked head)
- [ ] S2.2 Lock lemmas (§6.1.2: creation only by the lock
      holder; version order agrees with creators' commit
      order; deleter commits after creator)
- [ ] S2.3 Visibility = `stateAt` (§6.1.3: every get/scan label
      equals the §3.2 function, and the function equals
      `stateAt S(T)` overlaid with own writes)
- [ ] S2.4 Publication ordering + horizon lemma (§6.1.4:
      commit precedes begin when `csn ≤ S`; `dropOutcome`
      preserves every active transaction's answers, both arms)
- [ ] Gate 2 — axiom audit re-run; P1 model frozen (Stage 4's
      durable model may freeze only after this gate)

## Stage 3 — P1 graph theorem

- [ ] S3.1 Graph layer: cycles as vertex lists with
      wrap-around adjacency; path concatenation/decomposition
      lemmas; least-csn extraction over a cycle's vertex list
      (F-1)
- [ ] S3.2 Edge/commit-order facts (§6.1.5: (W) wr implies
      `csn ≤ S`; (WW) ww implies `csn` increases; (RW) rw
      implies `csn(Tc) > S(Tb)`, discharging the
      tombstone-absent, never-visible, and staged-overlay
      cases; (IP) interposition-edge characterisation)
- [ ] S3.3 Cycle theorem (§6.1.6: first-committer argument —
      incoming edge is rw; edge into its source is rw →
      dangerous structure, wr → contradiction, ww →
      interposition edge)
- [ ] S3.4 Classification + non-vacuity: every dangerous
      structure is WriteSkew or ReadSkew (§6.1.7); exhibits
      computed for both branches and for Interposition (the
      ReadSkew-branch exhibit located by the S0.4 search or
      constructed here); Theorem P1 assembled
- [ ] S3.5 [optional, droppable] Form 2 corollary:
      no dangerous structure and no interposition edge ⇒
      conflict-equivalent to the csn-order serial history
      (topological-order construction + history equivalence +
      csn-order argument — F-3)
- [ ] Gate 3 — **first deliverable unit (Stages 0–3)
      complete**: axiom audit re-run; boundary statement
      refreshed; Theorem P1 restated exactly as proved

## Stage 4 — P2 recovery correctness

(Starts after Gate 2; commitment sequential after Gate 3's
review — F-17.)

- [ ] S4.1 Writer-side durability invariants: the full durable
      model extending S0.6; the F8 invariant proved inductively
      over all steps including open/recovery (a valid meta
      copy always exists; the loaded-from copy is never the
      next publish target; the retained log keeps the last
      truncating checkpoint's EndCheckpoint); named ≤ actual
      log-start form (§6.2.2)
- [ ] S4.2 Truncation safety (§6.2.3: the bound's three terms
      keep every record redo, undo, and analysis need)
- [ ] S4.3 Analysis correctness (§6.2.4: scan from `B` / the
      §6.5 reconstruction yields the true ATT/DPT at the
      prefix end)
- [ ] S4.4a Redo composition law (§6.2.5: per-record
      physiological effects — span splices via the tied
      `spliceSpans`, FPI installs, CLR effects — compose to
      the semantic write effect of `committedContentOfPrefix`)
- [ ] S4.4b Redo = repeat history (§6.2.5: gated application
      of the prefix to the durable pages yields the pages the
      execution produced at the prefix end)
- [ ] S4.5 Undo correctness and termination (§6.2.6:
      prev-LSN/CLR walk reaches the first record, all ≥ the
      truncation bound; CLR-compensated result removes exactly
      the loser's effects; nested top actions preserve
      structural work)
- [ ] S4.6a Recovery = committed content (§6.2.7: compose
      S4.3–S4.5 — `recover(d)` read through visibility equals
      `committedContentOfPrefix(validPrefix d)` whenever
      `open` succeeds)
- [ ] S4.6b Idempotence (§6.2.7: recovery of a durable state
      produced by a crashed recovery equals recovery of the
      original — crash during recovery)
- [ ] S4.6c No-loss corollary (§4.3: every transaction
      committed at or before `lastCompletedCheckpoint` is
      reflected unless superseded by a later prefix-committed
      transaction)
- [ ] S4.7 Failure characterisation (§6.2.8: `open` fails on
      `d` iff event F, in the conjunction form of plan §4.1 —
      both meta copies invalid *and* a needed segment missing;
      the no-EndCheckpoint case is rung-2 recoverable)
- [ ] Gate 4 — axiom audit re-run; boundary statement refreshed

## Stage 5 — probability layer + correspondence

- [ ] S5.1 Probability deliverable per OD-P1 (§6.2.9): under
      Option A — F unreachable under the premises (corollary
      of S4.1 + S4.7) plus the crash-window enumeration (meta
      publish, truncation unlink/dir-sync, recovery itself,
      fresh-database creation — each shown safe or out of
      scope); under Option B — the measure bound with the
      corrected `q³`-shaped leading term and the independence
      caveat recorded (plan §4.2)
- [ ] S5.2 Correspondence inventory complete
      (`Proofs/Correspondence.md`): every model step and
      recovery pass mapped to its implementation function and
      design section, incl. the publish-aborted-without-undo
      obligation and the ww-predecessor agreement around
      aborted versions; remaining gaps named, none hidden
- [ ] S5.3 Final axiom audit (`#print axioms` over all
      headline theorems); proven/unproven boundary finalised
      here, including the verbatim sentence: **no OD-P1
      option yields an unconditional proved "≥ 99 %"**;
      headline theorems restated exactly as proved
- [ ] Gate 5 — proof effort complete as scoped; open residuals
      (if any) listed here in the original port's
      open-checkbox style
