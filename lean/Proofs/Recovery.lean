/-
  Recovery — S4.6a, the Stage 4 composition step (plan
  §6.2 item 7): recovery = committed content.

  ## Outcome: the S0.7 headline is FALSIFIED as stated

  This module was commissioned to compose S4.3–S4.5 into
  the P2 headline, `P2.P2DetStatement` (stated at S0.7 in
  `Proofs/P2Statement.lean`):

      recoveredContent ls (validPrefix d)
        = committedContentOfPrefix s (validPrefix d)

  for every runtime execution `ls` to `s`, every durable
  execution to `d` with `DurableStateOk d`, with the two
  linked, when `open` does not fail on `d`.

  **The statement is false as formulated.** This module
  pins the counterexamples — kernel-checked, with every
  hypothesis of the statement satisfied by concrete
  witnesses — per the project's falsification protocol.
  No repair is adopted here: the fix is a statement-level
  decision (the candidates are recorded below for it),
  exactly as with the S0.4 deleter-arm amendment and the
  S2.2 chain-monotonicity correction, both of which were
  decided by Ryo before the statement changed.

  ## The mechanism

  The two sides of the headline read different status
  tables:

  - The LHS (recovery route) replays only the prefix's
    steps and erases each prefix loser (records in the
    prefix, no Commit record there) by `abortEffect`.
  - The RHS reads the **final** state `s` of the whole
    execution `ls` — which continues past the crash
    point — through the visibility function at the
    prefix's commit cut.

  `dropOutcome`'s committed arm rewrites that final
  table: a committed transaction's status entry is
  erased, after which `statusOf` reads `unknown`, and
  the §3.2 visibility function reads `unknown` as
  *committed at sequence 0* — visible at **every**
  snapshot, including cuts below the transaction's real
  csn. So a transaction that

  1. has records in the prefix but no Commit record
     there (a prefix loser for the LHS),
  2. commits later in `ls`, at a csn above the prefix
     cut, and
  3. later has its outcome dropped,

  contributes its writes to the RHS at the cut, while
  the LHS erases them. Both arms of the visibility walk
  are affected, and both are pinned below:

  - **Creator arm** (`cexLs`): tx 1 writes key 7 in the
    prefix, commits after the prefix (csn 1 > cut 0),
    drops its outcome. RHS at cut 0 contains `(7, ⟨#[65]⟩)`;
    LHS is empty.
  - **Deleter arm** (`delLs`): tx 1 commits in the prefix;
    tx 2 delete-marks tx 1's version in the prefix,
    commits after the prefix (csn 2 > cut 1), drops its
    outcome. RHS at cut 1 reads the mark as applying
    (`unknown` deleter) and the key is absent; LHS
    clears the loser's mark and the key is present.

  The `dropOutcome` step is load-bearing: the same
  creator-arm execution without it satisfies the headline
  equality (`noDrop_agrees` below) — a post-prefix commit
  at csn > cut is correctly invisible at the cut until
  the drop rewrites it to committed-at-0.

  ## Why §6.1 item 4's horizon lemma does not save it

  The plan's publication item argues `dropOutcome` never
  changes any **active transaction's** §3.2 answers: the
  committed arm's `csn ≤ horizon` side condition ensures
  every transaction active at the drop reads at a
  snapshot ≥ csn (and future readers begin at
  `commitSeq ≥ csn`), where `committed csn` and
  `unknown` agree. That argument is about readers that
  exist in the execution. The headline's RHS is not such
  a reader: it reads the final table at the prefix cut,
  a snapshot **below** the dropped csn, on behalf of no
  transaction in `ls`. The horizon condition does not
  speak to it, and the counterexample's drop is fully
  legal (registry empty, horizon = commitSeq = csn).

  In-prefix committers are safe, for contrast: if
  `csn T ≤ cut`, `committed csn` and `unknown` give the
  same answer at the cut, so dropping their outcomes is
  harmless to the headline. The falsifying class is
  exactly: a `dropOutcome` (committed arm) of a
  transaction whose csn exceeds the prefix cut and whose
  versions or deleter marks survive in the final state's
  chains.

  The no-loss corollary (`P2.NoLossStatement`, S4.6c's
  target) falls to the creator-arm witness as well: its
  checkpoint content is read from the same final table
  at the checkpoint cut (0 here — the prefix has no
  EndCheckpoint), so it too contains the phantom write,
  while the recovered content does not, and the
  supersession escape clause cannot fire (it needs a
  committed csn in `(0, 0]`). Pinned as
  `noLoss_falsified` below.

  ## Candidate repairs (recorded, NOT adopted)

  - **(R1) Statement-side hypothesis.** Add to
    `P2DetStatement` the condition that no step of `ls`
    drops the outcome of a transaction committed at a
    csn above the prefix cut (drops of in-prefix
    committers and of aborted transactions are harmless:
    the latter's effects are already erased by the abort
    step itself). This keeps both models untouched and
    states the boundary exactly where the falsification
    lives.
  - **(R2) RHS-side repair.** Read the committed content
    against the status table as of the prefix (the state
    the prefix steps produce), not the final table —
    arguably the reading §4.1 intends ("the writes of
    exactly the transactions that have a Commit record
    in `R`": tx 1 of `cexLs` has none). This changes
    `committedContentOfPrefix`/`P2DetStatement` in
    `Proofs/P2Statement.lean` (an S0.7 artefact).
  - **(R3) Model-side restriction.** Restrict
    `dropOutcome`'s committed arm so a dropped outcome
    cannot be misread at older cuts. This diverges from
    the implementation's status-table GC rule, whose
    safety argument is precisely the horizon argument
    above (real readers never read below the horizon);
    the correspondence cost belongs in the decision.

  ## The deferred items from S4.3–S4.5: status

  - **Snapshot correctness (deferred by S4.3).** NOT
    discharged, and the gap is precise: no durable model
    in the tree carries an ATT/DPT snapshot payload.
    `Durable.LogRec` is kind/page only, and S4.1's
    extended writer state (`DurableInv.WState`) records
    a meta as (generation, named EndCheckpoint index) —
    there is no writer-side snapshot content to equate
    with `Analysis`'s true tables. S4.3 hypothesised
    snapshot correctness at lookup level over the
    implementation's decoded records; discharging it
    requires extending the writer model with the
    checkpoint's snapshot contents (what the
    EndCheckpoint record carries), which neither S0.6
    nor S4.1 built.
  - **`CkptBound` projection (deferred by S4.2).** NOT
    discharged, same root cause: of the bound's three
    components, only the truncation licence has a
    writer-side counterpart (S4.1's `WState.truncBound`
    / `lastTrunc`); `redoStart`, the BeginCheckpoint
    LSN, and the ATT first-LSNs are EndCheckpoint
    snapshot contents, which the writer model does not
    carry (previous item).
  - **Content-level undo clause (deferred by S4.5).**
    BLOCKED by this falsification. Its semantic
    counterpart is exactly the loser-erasure step of
    the recovery route whose agreement with the RHS is
    what fell here; S4.5's byte-level walk exactness
    (`Undo.lean`) stands, but composing it into a
    content statement about `recover(d)` presupposes
    the headline's RHS reading — the falsified piece.

  ## What stands

  S4.3–S4.5's theorems are unaffected: they concern the
  byte-level passes (analysis tables, gated redo,
  the undo walk) and make no claim about
  `P2DetStatement`. The falsified artefacts are exactly
  the two S0.7 statement `Prop`s. S4.6b (idempotence)
  was never formalised as a `Prop` in
  `Proofs/P2Statement.lean`; nothing here speaks to it.
-/

import Proofs.P2Statement

namespace Recovery

open Model Durable P2

/-! ### The creator-arm counterexample -/

/-- The runtime execution: tx 1 writes key 7, commits
**after** the durable prefix ends, then drops its
outcome (committed arm; the registry is empty at the
drop, so the horizon is `commitSeq` = its own csn). -/
def cexLs : List Label :=
  [.begin 1, .acquire 1 7, .stage 1 7 ⟨#[65]⟩, .applyWrite 1 7,
   .commit 1, .dropOutcome 1]

/-- The durable prefix: the write's Update record,
flushed; the Commit record is not in it. -/
def cexR : List LogRec := [⟨.update, 7⟩]

/-- The durable execution producing the prefix. -/
def cexDls : List DLabel :=
  [.appendRec ⟨.update, 7⟩, .flushLog]

/-- The durable witness, as a literal. -/
def cexD : DurableState :=
  ⟨[[⟨.update, 7⟩]], [], .absent, .absent, []⟩

/-- The kernel computes both sides on the witness
execution: recovery erases the loser write; the
semantic route, reading the final (post-drop) status
table at cut 0, contains it — and so does the
checkpoint content at cut 0. -/
theorem cex_compute : (runFrom initialState cexLs).map
    (fun s => decide (recoveredContent cexLs cexR = []
      ∧ committedContentOfPrefix s cexR = [(7, ⟨#[65]⟩)]
      ∧ checkpointContent s cexR = [(7, ⟨#[65]⟩)]))
    = some true := by decide

/-- The computed facts, for any final state of the
witness execution. -/
theorem cex_facts {s : State} (hs : Execution cexLs s) :
    recoveredContent cexLs cexR = []
    ∧ committedContentOfPrefix s cexR = [(7, ⟨#[65]⟩)]
    ∧ checkpointContent s cexR = [(7, ⟨#[65]⟩)] := by
  have h := cex_compute
  have hs' : runFrom initialState cexLs = some s := hs
  rw [hs'] at h
  simp only [Option.map_some] at h
  exact of_decide_eq_true (Option.some.inj h)

/-! ### The falsification engine -/

/-- Any fully-witnessed inequality between the two
sides of the headline refutes `P2DetStatement`. -/
theorem p2Det_falsified_of {ls : List Label} {s : State}
    {dls : List DLabel} {d : DurableState}
    (hs : Execution ls s) (hd : DExecution dls d)
    (hok : DurableStateOk d) (hlink : Linked ls d)
    (hF : ¬ FailureEventF d)
    (hne : recoveredContent ls (validPrefix d)
      ≠ committedContentOfPrefix s (validPrefix d)) :
    ¬ P2DetStatement :=
  fun h => hne (h ls s dls d hs hd hok hlink hF)

/-- The durable witnesses have a nonempty log, so
`open` does not fail on them (F needs an empty log). -/
theorem cexD_not_F : ¬ FailureEventF cexD := by
  intro hf
  have hf' : openFails cexD = true := hf
  have h1 : openFails cexD = false := rfl
  rw [h1] at hf'
  exact Bool.noConfusion hf'

/-- **Theorem P2-det, as stated at S0.7, is false**
(creator arm). The witness execution and durable state
satisfy every hypothesis; the two sides compute to
different contents (`cex_facts`). -/
theorem p2Det_falsified : ¬ P2DetStatement := by
  obtain ⟨s, hs⟩ : ∃ s, Execution cexLs s := ⟨_, rfl⟩
  have hd : DExecution cexDls cexD := rfl
  have hok : DurableStateOk cexD := rfl
  have hvp : validPrefix cexD = cexR := rfl
  refine p2Det_falsified_of hs hd hok
    ⟨[⟨.commit, 0⟩], rfl⟩ cexD_not_F ?_
  rw [hvp]
  intro heq
  obtain ⟨h1, h2, -⟩ := cex_facts hs
  rw [h1, h2] at heq
  simp at heq

/-- **The no-loss corollary, as stated at S0.7, is
false** — the same witness: the checkpoint content
(cut 0; the prefix has no EndCheckpoint) contains
tx 1's write, the recovered content is empty, and the
supersession escape needs a committed csn in `(0, 0]`,
while the first escape component already fails since
the write *is* in the committed content. -/
theorem noLoss_falsified : ¬ NoLossStatement := by
  intro h
  obtain ⟨s, hs⟩ : ∃ s, Execution cexLs s := ⟨_, rfl⟩
  have hvp : validPrefix cexD = cexR := rfl
  have h := h cexLs s cexDls cexD hs rfl rfl
    ⟨[⟨.commit, 0⟩], rfl⟩ cexD_not_F 7 ⟨#[65]⟩
  rw [hvp] at h
  obtain ⟨h1, h2, h3⟩ := cex_facts hs
  have hmem : (7, ⟨#[65]⟩) ∈ checkpointContent s cexR := by
    rw [h3]
    exact List.mem_singleton_self _
  rcases h hmem with hrec | ⟨hnot, -⟩
  · rw [h1] at hrec
    simp at hrec
  · rw [h2] at hnot
    exact hnot (List.mem_singleton_self _)

/-! ### The deleter-arm counterexample -/

/-- The runtime execution: tx 1 writes key 7 and
commits **in** the prefix (csn 1); tx 2 delete-marks
the version in the prefix, commits after the prefix
(csn 2), then drops its outcome. -/
def delLs : List Label :=
  [.begin 1, .acquire 1 7, .stage 1 7 ⟨#[65]⟩, .applyWrite 1 7,
   .commit 1,
   .begin 2, .acquire 2 7, .stageDelete 2 7, .applyWrite 2 7,
   .commit 2, .dropOutcome 2]

/-- The durable prefix: both writes' records and
tx 1's Commit record. -/
def delR : List LogRec :=
  [⟨.update, 7⟩, ⟨.commit, 0⟩, ⟨.update, 7⟩]

/-- The durable execution producing the prefix. -/
def delDls : List DLabel :=
  [.appendRec ⟨.update, 7⟩, .appendRec ⟨.commit, 0⟩,
   .appendRec ⟨.update, 7⟩, .flushLog]

/-- The durable witness, as a literal. -/
def delD : DurableState :=
  ⟨[[⟨.update, 7⟩, ⟨.commit, 0⟩, ⟨.update, 7⟩]], [],
   .absent, .absent, []⟩

/-- The kernel computes the two sides as different on
the witness execution: recovery clears the loser's
delete mark (key present); the semantic route reads
the dropped deleter as `unknown`, whose mark applies
at cut 1 (key absent). -/
theorem del_compute : (runFrom initialState delLs).map
    (fun s => decide (recoveredContent delLs delR
      = committedContentOfPrefix s delR))
    = some false := by decide

theorem delD_not_F : ¬ FailureEventF delD := by
  intro hf
  have hf' : openFails delD = true := hf
  have h1 : openFails delD = false := rfl
  rw [h1] at hf'
  exact Bool.noConfusion hf'

/-- **Theorem P2-det is false** (deleter arm) — an
independent witness of the same mechanism, through
the visibility walk's deleter test rather than its
creator test. -/
theorem p2Det_falsified_deleter : ¬ P2DetStatement := by
  obtain ⟨s, hs⟩ : ∃ s, Execution delLs s := ⟨_, rfl⟩
  have hd : DExecution delDls delD := rfl
  have hok : DurableStateOk delD := rfl
  have hvp : validPrefix delD = delR := rfl
  refine p2Det_falsified_of hs hd hok
    ⟨[⟨.commit, 0⟩], rfl⟩ delD_not_F ?_
  rw [hvp]
  intro heq
  have h := del_compute
  have hs' : runFrom initialState delLs = some s := hs
  rw [hs'] at h
  simp only [Option.map_some] at h
  exact of_decide_eq_false (Option.some.inj h) heq

/-! ### The load-bearing step -/

/-- The creator-arm execution **without** the
`dropOutcome` step: tx 1 commits after the prefix at
csn 1 > cut 0, correctly invisible at the cut on both
routes — the sides agree. The drop is what falsifies
the headline; a post-prefix commit alone does not. -/
def ndLs : List Label :=
  [.begin 1, .acquire 1 7, .stage 1 7 ⟨#[65]⟩, .applyWrite 1 7,
   .commit 1]

theorem noDrop_agrees : (runFrom initialState ndLs).map
    (fun s => decide (recoveredContent ndLs cexR
      = committedContentOfPrefix s cexR))
    = some true := by decide

end Recovery
