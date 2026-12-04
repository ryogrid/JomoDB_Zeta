# PROOF-PLAN review — Lean feasibility & probability model

Reviewer side: whether `PROOF-PLAN.md` can actually be executed in
Lean 4 v4.36.0, core only, and whether its probability treatment is
honest. Verdicts per section; required changes are collected at the
end and cross-referenced as [F-n].

Overall: the plan's *route* (model theorems + pure codec ties +
written correspondence) is the right one and matches the original
port's precedent. But three load-bearing spots are weaker than the
plan admits: the P1 "equivalence" form (§1.3 below), the P2
right-hand side's definition (§2.1), and Option B's arithmetic
(§3). Effort is understated by roughly the size of the original
effort again (§4).

---

## 1. P1: model + serialization graph

**Verdict: feasible in core Lean, but Stage 3 is two theorems, not
one, and the dangerous-structure definition must be pinned against
the published Fekete form in Stage 0, not Stage 3.**

### 1.1 Graph machinery in core Lean — the real cost

No Mathlib means no graph library, no finite-set library worth the
name, no topological-sort lemma. Everything in §6.1.5–6.1.7 rests on
a hand-rolled layer the plan budgets zero tasks for:

- paths as an inductive predicate over an edge relation, plus the
  lemmas every later step will reach for: transitivity/concatenation,
  path decomposition (a path `a ↝ c` through `b` splits), subpath
  extraction, and "a path in a finite vertex set with a repeated
  vertex contains a cycle" (needed only if any argument starts from
  non-acyclicity rather than from a given cycle — P1 form 1 starts
  from a given cycle, which is the right choice; keep it that way).
- the first-committer argument needs a least element of the finite
  set of `csn`s on a cycle: fine in core (`Nat` well-ordering over a
  `List`), but it is a lemma about the *cycle's vertex list*, so the
  cycle representation matters. Recommend cycles be carried as a
  nonempty `List TxId` with an adjacency predicate over consecutive
  pairs (incl. wrap-around), not as an abstract path proposition —
  list form makes the least-csn extraction, the three-consecutive-
  vertices extraction, and the Stage 0 graph computations all
  concrete. The plan's §6.4 ("paths as inductive predicates") points
  the other way; for the *cycle* object specifically, lists will be
  cheaper. [F-1]

This layer is realistically 1.5–3k lines before §6.1.6 starts. It
belongs in the task list as its own Stage 3 task.

### 1.2 The dangerous-structure definition vs Fekete's

The plan defines a dangerous structure as `Ta →rw Tb →rw Tc`
(both edges rw) with `Tc` first to commit. The published Fekete
form is `T1 →rw T2 →x T3` with the second edge of *arbitrary* type;
the plan's §6.1.6 second case (edge into `Tb` is ww/wr) is exactly
the step that would have to upgrade `→x` to `→rw`, and it is the
step the literature itself got wrong once (the Cahill corrections).
Two consequences:

- If the upgrade step fails, the theorem that survives is the
  arbitrary-second-edge form, and then §3.3's classification split
  (which case-splits on the *middle* transaction's role for a
  two-rw structure) no longer covers the ww/wr-second-edge cases:
  WriteSkew/ReadSkew as defined would not exhaust the dangerous
  structures. The classification, not just the cycle lemma, depends
  on this step.
- Therefore the definition cannot wait until "Stage 3 states the
  cycle lemma against those definitions". Stage 0 must pin, as a
  checked artefact, which form is being claimed, ideally by testing
  the §6.1.6 sketch against the design's own examples *and* against
  a brute-force search over small model executions (all executions
  up to ~6 steps over 2 keys / 3 transactions, enumerate cycles,
  check every cycle contains the claimed structure). That search is
  cheap, decisive, and exactly what the executable model is for. If
  the both-rw form fails the search, adopt the arbitrary-edge form
  in Stage 0 and redo the §3.3 classification split before any
  proving. [F-2]

Risk R1 names this area but understates it as "the exact form is a
Stage 3 task". Move it to Stage 0.

### 1.3 P1 form 2 is not an "equivalent" restatement — it is a second theorem

§3.3 lists as form 2: no dangerous structure ⇒ conflict-equivalent
to the serial history ordered by `csn`. This does not follow from
form 1 by logic alone; it needs (a) acyclic DSG ⇒ *some* serial
order is conflict-equivalent (a topological-order construction over
a finite relation in core Lean — induction on the vertex list with
an acyclicity invariant, plus a proof that reordering a history
along a topological order preserves conflict equivalence, which in
turn needs a definition of history equivalence and swap lemmas for
independent adjacent operations), and (b) that the topological
order can be taken to be `csn` order specifically — which is false
for an arbitrary acyclic graph with backward rw edges unless the
no-dangerous-structure hypothesis is used again in an essential
way (an rw edge `Ti →rw Tj` with `csn(Tj) < csn(Ti)` is consistent
with acyclicity; showing `csn` order nevertheless respects all
edges of *this* graph is a real argument, not a remark).

The original port never proved a graph-serializability theorem at
all (its Theorem A was a statement about observations directly), so
there is no reusable proof here. Recommendation: demote form 2 to
an optional corollary task at the end of Stage 3, explicitly
allowed to be dropped; the commission's sentence is discharged by
form 1 + classification. If form 2 is kept as a headline, add a
full Stage 3 task for (a) and one for (b). [F-3]

### 1.4 "Bounds unnecessary" — true for the theorem, not for the model as drawn

The graph theorem is indeed bound-free over finite executions, and
executions are `List Step`, hence finite by construction. That part
of §3.4 is safe. Three qualifications the plan glosses:

- **Decidability of `Step` is not automatic.** `State` as drawn has
  function components (`status : TxId → TxStatus`,
  `locks : Key → Option TxId`, `waiting`). With `Key = ByteArray`
  and `TxId = Nat` the *predicates* are mostly equations, but there
  is no decidable `Step` checker and no way to *execute* the model
  (evaluate whether a candidate step list is an execution) while
  state components are opaque functions — every step would need its
  post-state functions supplied by hand. The Stage 0 probes (S0.3)
  then become proof-term construction exercises, not executions.
  Fix: give the model finite representations — association lists
  (or `List (TxId × TxStatus)` with a lookup function) for status,
  locks, waiting, and the registry. Proofs quantify over lookup
  results just as well; probes and the §1.2 brute-force search
  become actual computation. This also makes the `dropOutcome`
  side condition ("`csn ≤` every active snapshot") a decidable
  check over the registry list instead of a ∀ over a function
  domain. [F-4]
- **"Counterexample search" (§3.4 (i)) over the commissioned bounds
  is not a thing**: 100 ops × 1000 txs is a bound for a decidability
  *in principle* remark, not a searchable space. The useful searches
  are the tiny ones of §1.2 (≤3 txs, ≤2 keys, ≤~8 steps). Reword
  §3.4 (i) to say so, so nobody schedules a 100 000-step search.
  [F-5]
- B1 is also silently load-bearing in one place the plan does not
  mention: `deadlockAbort`'s side condition quantifies over a
  waits-for cycle and the victim criteria over the cycle members'
  update/lock counts. With finite representations this is a finite
  check; with function state it is an undecidable side condition
  smuggled into a `Step` constructor. Same fix as [F-4].

### 1.5 Smaller P1 traps

- `get`/`scan` labels carry the observed result and the constructor
  requires it to equal the visibility function: good (this is the
  original port's working pattern). But `scan`'s label is a list of
  entries over a key range — the constructor's side condition is an
  equality between the label and a function of the whole content
  map; with association-list content this is computable, with
  function content it is not. Reinforces [F-4].
- Version order: ww edges are defined from "the chain order at each
  version's creation, which the model records". The committed
  projection `H` must therefore retain, for each committed version,
  its predecessor at creation — i.e. `applyWrite` labels (or the
  execution, not the projection) are inputs to `G`. State this
  explicitly: `G` is a function of the *execution*, projected.
  Otherwise Stage 0 will define `G(H)` and discover the projection
  threw away the version order. [F-6]
- The model's abort step *removes* the aborted transaction's
  versions from chains. That changes chain contents for later ww
  edges vs an implementation that leaves aborted versions in place
  (invisible but present, until vacuum). The plan argues soundness
  via invisibility; note the ww-edge definition must then be read
  on the model's post-removal chains, and the correspondence entry
  owes one sentence on why predecessor relations agree. Minor, but
  it is a place where the model is *not* a transcription. (Already
  half-acknowledged in §3.1; make the graph section acknowledge it
  too.)

---

## 2. P2: recovery theorem

**Verdict: the abstraction boundary is honestly drawn in §5.2 but
the theorem as stated in §4.1 risks proving `fold = fold`. The RHS
must be defined semantically, and the torn-page case needs a
decision in Stage 0.**

### 2.1 `committedStateUpTo` must not be defined as a replay fold

§4.1 defines the RHS as "the content produced by replaying, in LSN
order, the physiological effects of exactly the transactions whose
Commit records are in `validPrefix` … with losers undone — i.e. the
ARIES result, stated as a fold over the record list so it can be
proved equal to the recovery function's output." If both sides are
folds over the same record list with the same per-record effect
function, S4.6 composes S4.4/S4.5 into a near-reflexivity and the
theorem says little: any bug shared by the effect function and the
recovery passes is invisible.

The plan already contains the honest RHS, in §4.3: "the
post-recovery database content — read through the model's
visibility function at a fresh snapshot — equals
`committedStateUpTo(...)`". Make *that* the definition:
`committedStateUpTo(E)` = the content of the P1 model obtained by
applying, in `csn` order, the writes of exactly the transactions
with Commit records in the valid prefix up to `E` (aborted and
active transactions contribute nothing), i.e. `stateAt`-style
content from §6.1.3. Then P2-det says: byte-level recovery, read
back through visibility, yields the semantic committed content —
a statement that can be *false*, hence worth proving, and the
falsification protocol has something to bite on. This also forces
the one genuinely hard lemma into the open: per-record
physiological effects (span splices, FPIs, CLRs) compose to the
semantic write effect — which is where S4.4's work actually lives.
[F-7]

### 2.2 Which functions are model, which are implementation

§4.1 mixes levels without saying so, and Stage 4 will stall on it:

- `validPrefix` iterates "the implementation's own
  `decodeLogRecord`" — implementation, pure, tie-able. Good; this
  part is real bytes. (Checked: Zeta's `decodeLogRecord` is a plain
  `def` returning `Result`, built on an `Option`-valued
  `decodeRecord?`; no `partial`, equation lemmas available. Its
  helpers are currently `private` — 22 `private` markers in
  `LogRecord.lean`, 19 in `MetaPage.lean`, 25 in `Page.lean` — so
  S1.2/S1.3 will need the original port's de-privatisation step.
  The plan mentions this only in a closing aside; promote it to an
  explicit Stage 1 sub-step with the original port's rule: visibility
  only, no body changes, diff-verified.) [F-8]
- `recover`/`open` in the theorem: these must be *model* functions
  (the implementation's `Recovery.runRecovery` is IO over
  `partial def` scanner loops — `LogManager.Scanner.next` is
  `partial def` — and cannot be a theorem's subject). The plan's
  §6.2 lemmas are about model passes; say in §4.1 that `open` and
  `recover` in P2-det are model functions over `DurableState`, and
  the implementation connection is solely via `validPrefix`, meta
  selection, and (if OD-P2 extended) `spliceSpans`. §5.2 implies
  this; §4.1 should state it, because as written "the recovery
  function's output" reads as the implementation's. [F-9]
- Page images in `DurableState` are implementation `ByteArray`s,
  so model redo needs a page-effect function. If OD-P2 stays at
  baseline (codecs only), that function is the model's own splice,
  and S4.4 proves things about the model's splice, not the shipped
  one — one more correspondence gap of exactly the kind §5.2
  promises to name. The plan *recommends* baseline + `spliceSpans`;
  this review strengthens that: without the `spliceSpans` tie,
  S4.4/S4.6 should not be described as being about redo at all.
  Make S1.4 mandatory, not OD-gated. [F-10]

### 2.3 Torn page writes: the crash model may admit states recovery cannot fix

§4.1 lets an in-flight page write resolve to "torn-detectable".
Follow that case through: a data page is torn (checksum fails on
fetch); the log holds, for that page, span `Update` records but no
full-page image after the tear point's base. Redo of a span record
needs the page's before-image — the torn page. The implementation's
recovery falls back to `loadImage` on fetch failure for
`PageImage`/`PageRewrite` records; for span updates against an
unfetchable page there is no such rescue in the design as ported.
So either (a) the model's `DurableStateOk`-style invariant must
rule this configuration out (e.g. page write-back is modelled as
landed-or-absent, never torn — a platform assumption about the
write path that must then be *stated*, since a single `pwrite` of
4 KiB is not architecturally atomic), or (b) P2-det is false as
stated and Stage 0's probes should find the counterexample first.

The plan does not discuss torn *pages* at all — only torn log
tails and torn meta copies, where the A/B and prefix arguments do
work. This is the one place the P2 abstraction may prove a weaker
statement than §4.1 advertises while looking identical. Required:
Stage 0 decides the torn-page semantics explicitly, checks the
decision against `recovery.cpp`'s fetch-failure paths, and records
it as a named model assumption or a model restriction. [F-11]

### 2.4 What the abstraction does prove, fairly

With [F-7]/[F-9]/[F-10] applied, P2-det is a real theorem about a
model whose log layer is byte-real and whose page layer is tied at
the splice function. The truncation-safety (§6.2.3) and
failure-characterisation (§6.2.9) parts are well-scoped and the
bound argument (`min(redo, B, ATT firsts)`) is a finite min over
lists — no feasibility concern beyond labour. Idempotence
(§6.2.8) as a corollary of stating 4–6 over arbitrary valid
prefixes is a correct and cheap design decision; keep it.

One more scoping note: §6.2.4 (analysis correctness) quantifies
over "the scan from B" — the model's scanner is a fold over the
record list obtained from `validPrefix`; since `validPrefix` uses
the implementation decoder on a byte stream with *segment*
structure (LSN = stream offset, torn tail = segment-local stop
conditions in `LogManager`), the model must reproduce the
segment-boundary stop rules or `validPrefix` is not the
implementation's prefix. The LogManager port's scanner has five
distinct stop conditions (segment-end padding, zero-length verified
padding, torn tail, CRC failure, stream end). Stage 1 needs a task:
`validPrefix` defined over the *segmented* byte model and proved
equal to "decode records until the first stop condition" — or the
model works on an already-flattened stream and the flattening is
another named correspondence gap. Currently the plan does not
mention segmentation in §4 at all. [F-12]

---

## 3. Probability treatment (OD-P1)

**Verdict: the plan's central analysis is correct and creditably
honest — under A1–A10, F is unreachable and "≥ 99 %" has no
in-model content. Option A is the only option that yields a clean
theorem. Option B as written contains an arithmetic slip and an
independence assumption that does the real work; Option C is A
with extra machinery. The recommendation (A + C's enumeration)
stands, with B's text corrected or B struck.**

- **Option A — honest, provable.** "Probability 1 within the
  model, residue enumerated by name" is exactly the strongest true
  statement, in the original port's falsification tradition. Its
  deliverable (F unreachable) follows from §6.2.2's meta invariant
  plus §6.2.9; no new proof technology. Accept as primary.
- **Option B — two defects.**
  (i) *Arithmetic.* F requires both meta copies invalid **and** no
  recoverable EndCheckpoint. Two idle losses (both metas, `q²`)
  do **not** cause F — rung 2 reconstructs from the checkpoint.
  F needs a third independent loss (the segment holding the last
  EndCheckpoint, or enough segments to break the retained run).
  So the leading term is `q³`-shaped (plus torn-write `p` terms at
  the enumerated windows), not "`q² + q³`". As written, B's bound
  is still an upper bound (loose), but the plan presents `q²` as
  the mechanism, which is wrong and would mislead the Stage 5
  proof obligations.
  (ii) *Independence is the smuggled conclusion.* All "independent
  durable locations" are files on one disk under one filesystem.
  Idle-location loss `q` with independence across meta A, meta B,
  and WAL segments is precisely the assumption that common-cause
  loss is negligible — i.e. B assumes away the dominant real-world
  failure mode and then derives a small number. And even granting
  independence, B proves `P(F) ≤ f(p,q)`; the step to "< 1 %"
  requires instantiating `q` (roughly `q ≲ 0.2` for a `q³` bound),
  which is an empirical claim no proof can supply. B therefore
  cannot deliver a theorem that *says* ≥ 99 %; it delivers a
  conditional formula whose numeric reading is an assumption.
  If Ryo wants B, the plan must state it as such: theorem =
  formula; the "99 %" = Ryo's instantiation of `q`, recorded as
  his empirical premise, plus an explicit warning that
  single-device common cause voids the independence premise.
  [F-13]
- **Option C — sound but redundant, and its measure is chosen, not
  derived.** A uniform distribution over crash positions (over LSN
  range or step timeline — these are *different* measures; the
  plan lists them as equivalent, they are not: LSN-uniform weights
  long-running phases by bytes written, step-uniform by steps)
  is an modelling choice with no empirical basis, and under the
  premises the failure set is empty under *any* measure, so the
  measure machinery (finite counting measure — feasible in core
  with `ℚ`-valued weights over a `List`, no Mathlib needed)
  buys nothing over A except the window enumeration, which A
  already includes in the recommendation. Keep the enumeration;
  drop the measure. Also fix the "equivalently" claim. [F-14]

Net: no option yields an unconditional proved "≥ 99 %", and the
plan should say that sentence verbatim in §4.2 and in the final
boundary statement (S5.3), so the headline can never be quoted as
a proved 99 %. A comes closest by proving the strictly stronger
in-model statement. [F-15]

---

## 4. Effort realism

**Verdict: understated. The plan's ~30 checkboxes for a strictly
harder problem than the original's ~39k lines / 8 rounds / 2091-line
TODO is not credible as sized; expect 1.5–2× the original effort,
and stage the deliverables so P1 can ship alone.**

Calibration from the original (checked against `ryogrid/JomoDB`):
`lean/TODO-PROOF.md` is 2,091 lines; `Proofs/` is dozens of files
(multiple > 30 KB); the plan's own ~39k-line figure is consistent.
And the original's theorems were *easier* in the specific places
this plan is hard:

- Original Theorem A: ANSI RR via locking reads — an observational
  statement proved by invariant induction, no graph theory, no
  cycle argument, no Fekete step. Zeta P1 adds: the graph layer
  (§1.1), the cycle theorem with the historically fiddly step
  (§1.2), classification, and (if kept) form 2 (§1.3). None of the
  original's Theorem A proof scripts transfer (§6.3 concedes this).
- Original Theorem B: recovery = committed-prefix fold, with **no
  truncation, no meta A/B ladder, no checkpoint snapshots, no
  FSM-snapshot machinery** (D8(b) rebuild instead). Zeta P2 adds
  §6.2.2, §6.2.3, §6.2.9 and the segmented-prefix question [F-12]
  on top of analogues of everything the original had.
- The genuinely reusable part is small: Bytes/Crc/KeyOrder lemma
  *files* (§6.3) — worth perhaps 3–5k lines of the 39k.

Realistic sizing: Stage 2 ≈ original Theorem A's invariant work;
Stage 3 ≈ a full original-theorem-sized effort on its own;
Stage 4 ≥ original Theorem B. Total 55–75k lines is a planning
figure Ryo should see, against the plan's current silence (R3
says "larger" without a number). Required changes:

- Put a numeric estimate in R3 (range, with the calibration above)
  so the stage gates are informed decisions. [F-16]
- Re-gate: Stages 0–3 (P1 complete, audited, boundary written) as
  the first deliverable unit; Stage 4 starts only after a gate
  review. The current §8 lets Stage 4 run parallel with Stage 3
  ("[parallel with Stage 4]" on Stage 3's header) — with different
  workers that is fine, but the *commitment* should be sequential:
  P1's model decisions (finite representations [F-4], semantic
  content [F-7]) feed P2's model, so Stage 4's S4.1 should not
  freeze the durable model before Stage 2's model is stable.
- Split the monolith checkboxes: S3.2 → graph layer / edge facts /
  cycle lemma / (optional) form 2; S4.4 and S4.6 are each
  round-sized in the original's terms and should be 2–3 tasks
  each. A checkbox that takes a round is not a task. [F-17]
- Cut candidates, in order: P1 form 2 [F-3]; the `spliceSpans` tie
  is *not* a cut candidate (see [F-10]) — if something in Stage 1
  must go, it is the Page seal/verify tie (S1.3 second half),
  which P2-det as re-scoped by [F-11] may not need.

---

## 5. Technical traps

**Verdict: the plan's §6.4 is mostly right (core suffices, `Nat`
counters, no `set`/`norm_num`, crc32c non-reduction — all match the
original port's recorded environment notes). Four traps are
unaddressed:**

- **`partial def` exposure is smaller than feared, but nonzero.**
  The model's own definitions are structural (visibility over a
  `List` chain, folds over record lists) — no partiality needed;
  require in S0.2 that model definitions use structural recursion
  or explicit fuel-free folds, never `partial def`, so equation
  lemmas exist. On the implementation side, the codec ties are
  safe (`decodeLogRecord`/`encodeLogRecord`/`spliceSpans`/
  MetaPage codec are plain `def`s — verified in the tree). The
  `partial def`s (`Scanner.next`, BufferPool and LockManager
  loops, Tree descent) are all on the argued-correspondence side
  of the boundary — consistent with §5.2, but §6.4 should say
  explicitly that no Stage 1/4 lemma may unfold a `partial def`,
  because that is precisely the original port's three-open-
  checkboxes failure mode and it will be tempting at S4.4. [F-18]
- **Universe/Type-1: the model is safe; the *import graph* needs
  one decision.** Model types are plain `Type` data; nothing in
  §3/§4 needs `DbInner` (which is `Type 1` via `TreeDb`'s ticket
  combinator). But `Proofs` will `import JomoDB` (the root), which
  transitively elaborates every `Type 1` structure and every
  `partial def` in the implementation — harmless for soundness,
  costly for build time, and it means a broken implementation
  module breaks the proof build. The original port accepted this
  (Proofs as default target importing the root). Alternative:
  `Proofs` imports only the codec modules (`JomoDB.LogRecord`,
  `JomoDB.MetaPage`, `JomoDB.Page`, `JomoDB.PageDiff`,
  `JomoDB.Crc32c`) by name. Recommend the narrow imports; decide
  in S0.1. Either way, no universe problem for the theorems
  themselves. [F-19]
- **Decidability instances.** With [F-4]'s finite representations,
  the needed instances are: `DecidableEq ByteArray` (exists in
  core), `DecidableEq` on the model's record/version types
  (derive), and decidable edge predicates (they are `Bool`-valued
  functions of lists — define edges as `Bool` functions and coerce,
  rather than as `Prop`s with instance arguments; this also makes
  the Stage 0 graph computations in [F-2] one-liners). Without
  this discipline, S0.3/S0.4 will spend their time fighting
  `Decidable` synthesis over function-valued state. State the
  Bool-function convention in §6.4. [F-20]
- **Stage 0 probes: one is well-posed, one needs care.**
  (i) The write-skew probe: well-posed *if* the model is finite-
  represented [F-4]; the pinned artefact should be an execution
  term + a *computed* graph (via the Bool edge functions) + a
  proof the computed cycle is a cycle in the relational sense —
  plan for that three-part artefact, not just "graph computed,
  cycle exhibited".
  (ii) The lagging-meta probe (§5.3 (ii)): as stated it "attempts
  P2 with the meta-named reading" and expects a counterexample —
  but a counterexample here is a *durable state + crash trace*
  object, which requires the writer-side durability model of
  §6.2.2 to exist before it can be exhibited. That model is a
  Stage 4 artefact in the current ordering (S4.1), while the
  probe is Stage 0 (S0.5). Either pull a minimal writer/crash
  model into S0.5 (a small `DurableState` + flush/crash step
  relation, enough to exhibit End-durable/publish-torn) or demote
  (ii) to a Stage 4 opening task. As sequenced, S0.5 cannot be
  completed as written. [F-21]
  Also: S0.6 puts OD-P1…P7 to Ryo *after* S0.2–S0.5 are built, but
  OD-P5 (dropOutcome in or out) changes S0.2's model and OD-P2
  changes S1.4/S4.4 scoping. Move the decision gate to *before*
  S0.2 (decisions on the plan text, which is complete enough to
  decide from), or accept that S0.2 may be redone. The former is
  cheaper. [F-22]

---

## Required changes to the plan (summary)

1. [F-1] §6.4/Stage 3: cycles as vertex lists; add an explicit
   graph-layer task (path lemmas, least-csn extraction) before
   S3.2.
2. [F-2] §3.3/§7 R1/S0: pin the dangerous-structure form in
   Stage 0, validated by exhaustive small-execution search; if
   the both-rw form fails, adopt Fekete's arbitrary-second-edge
   form and redo the §3.3 classification before proving.
3. [F-3] §3.3: demote form 2 (csn-order conflict equivalence) to
   an optional, droppable corollary; headline = form 1 +
   classification.
4. [F-4] §3.1/§6.4: finite representations (association lists)
   for status/locks/waiting/registry/content in the model;
   decidability and probe executability depend on it.
5. [F-5] §3.4 (i): reword — searches are over tiny executions;
   the 100×1000 bounds give decidability in principle only.
6. [F-6] §3.3: state that `G` is computed from the execution
   (version order recorded at `applyWrite`), not from the bare
   committed projection.
7. [F-7] §4.1/§4.3: define `committedStateUpTo` semantically
   (csn-order application of committed writes, read via the
   visibility function), not as a replay fold.
8. [F-8] Stage 1: explicit de-privatisation sub-step for codec
   helpers (visibility only, diff-verified), per the original
   port's precedent.
9. [F-9] §4.1: state that `open`/`recover` in P2-det are model
   functions; the implementation enters only via `validPrefix`,
   meta selection, and tied pure functions.
10. [F-10] OD-P2/S1.4: make the `spliceSpans` tie mandatory.
11. [F-11] §4.1/Stage 0: decide torn-page semantics explicitly
    (state the landed-or-absent assumption or restrict the
    crash model), checked against `recovery.cpp`'s fetch-failure
    paths.
12. [F-12] §4.1/Stage 1: account for WAL segmentation in
    `validPrefix` (segment-local stop conditions), or name the
    flattening as a correspondence gap.
13. [F-13] §4.2 Option B: correct the bound's leading term
    (three losses, not two); state that "< 1 %" requires an
    empirical instantiation of `q` and that independence across
    files on one device excludes common-cause loss by fiat.
14. [F-14] §4.2 Option C: drop "equivalently" (LSN-uniform ≠
    step-uniform); keep the window enumeration, drop the measure.
15. [F-15] §4.2/S5.3: state verbatim that no option yields an
    unconditional proved "≥ 99 %"; the proved statement is
    probability 1 in-model (Option A) with the residue named.
16. [F-16] §7 R3: give a numeric effort range calibrated on the
    original (planning figure 55–75k lines) instead of "larger".
17. [F-17] §8: split S3.2, S4.4, S4.6 into round-sized tasks;
    re-gate so Stages 0–3 form the first deliverable unit and
    Stage 4's model work does not freeze before Stage 2's model
    is stable.
18. [F-18] §6.4: ban `partial def` in model definitions and ban
    unfolding `partial def`s in any proof lemma.
19. [F-19] S0.1: decide the Proofs import graph (recommend
    narrow codec-module imports over the `JomoDB` root).
20. [F-20] §6.4: edge/validity predicates as `Bool` functions of
    lists throughout the model.
21. [F-21] S0.5: either pull a minimal writer/crash durable
    model into Stage 0 for the lagging-meta probe, or move
    probe (ii) to Stage 4.
22. [F-22] S0.6: move the OD decision gate before S0.2.
