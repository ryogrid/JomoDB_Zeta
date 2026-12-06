/-
  Idempotence — S4.6b: crash during recovery (plan
  §6.2.7's idempotence half). Recovery applied to a
  durable state produced by a *crashed* recovery yields
  the same recovered content as recovery of the original
  state — in the corrected (OD-P8/R2) reading:
  `recoveredContent` of the post-crash-recovery prefix
  equals `committedContentOfPrefix'` of the original
  prefix.

  ## The formalisation problem, stated plainly

  A crashed recovery's durable effect is: the log gains
  the records its undo managed to append and flush
  before the crash — one CLR per compensated update
  record, an Abort (if the loser's chain held none) and
  an End per fully processed loser, an End per
  committing winner, and (if it got that far) the
  recovery-end EndCheckpoint. Those records are
  first-class at the implementation's record level
  (`JomoDB.LogRecord`, where `.clr` / `.abort` / `.end`
  are distinct types — the level of S4.3–S4.5). The
  semantic route of S4.6a, however, reads a durable
  prefix `R : List Durable.LogRec` through two
  projections only: the runtime-record count
  (`prefixSteps`, via `runtimeRecs`) and the commit
  count (`commitCut`). And the tree's one full-record →
  Durable projection, `SnapshotModel.proj`, classifies
  by *redo treatment*: `kindOf .clr = .update`, because
  for the page pipeline a CLR is a redoable span record
  (S4.4's classification, `Durable.RecKind`'s own
  documentation: "`update` is a span Update/CLR").

  Feeding a crashed recovery's appends to the semantic
  route through that redo classification is FALSE, and
  §1 below pins the counterexample, kernel-checked: the
  CLR images masquerade as fresh runtime updates, the
  extended prefix's `prefixSteps` reaches past the
  crash point into steps the first recovery never saw,
  and a phantom commit becomes visible. The extended
  state is not even `Linked` to the original execution.
  This is a limitation of the S0.6 record abstraction
  (kind + page, no transaction field, Update/CLR lumped)
  at exactly the point where recovery appends enter the
  log — not a defect of the recovery design: at the
  record level where CLRs are distinct, idempotence is
  the content of §4 below.

  ## The formalisation used here (flagged, per brief)

  The semantic route's own classification of a durable
  record is `P2.isRuntimeRec`: "records the runtime
  model produces" (`Proofs/P2Statement.lean`). The
  runtime model produces NO recovery records — its
  abort is the atomic, record-free `abortEffect`
  (plan §3.1), and `recsOfLabel`, the exhaustive list
  of records runtime labels produce, contains only
  applied-write Updates and Commits. A recovery append
  is therefore *bookkeeping* for the route, exactly as
  the End and Abort records already are (`kindOf`
  sends both to `.other`). Accordingly:

  - §2 proves the factoring the headline rests on:
    both content functions are unchanged by appending
    route-invisible records (`isRuntimeRec r = false`),
    and the link is preserved; the headline
    `recovery_idempotent_content` and the packaged
    `IdempotenceStatement` follow from S4.6a's
    `RecoveryEq.recovered_eq`.
  - §3 defines the crashed recovery's appends at the
    record level where they are first-class
    (`clrOf` / `abortOf` / `endOf`, `appStream`,
    `CrashedRecovery`), proves every append is a
    bookkeeping type (CLR / Abort / End /
    EndCheckpoint), that the stream's runtime-record
    and commit projections are preserved, and that the
    appends' Durable images for the route
    (`durImg`, kind `.other`) are exactly the invisible
    records §2 consumes — yielding the combined
    headline `recovery_idempotent_of_crashed`.
  - §4 proves the mechanism at the record level:
    transactions the crashed recovery never touched
    keep their ATT entry and incarnation; a transaction
    whose closing End is in the appends has dropped out
    of the true ATT of the extended stream (the second
    recovery does not process it again); the undo walk
    over the extended stream, started at any position
    of the original stream, is the original walk (the
    appended records are never visited); and a partially
    undone loser's ATT entry in the extended stream is
    aborting with resume pointer `ptrOf` of the last
    compensated update — the second recovery resumes
    exactly where the crashed one stopped, and its walk
    is the original stream's walk from that pointer.

  The one judgement call is the `durImg` classification
  above; §1 pins what goes wrong under the alternative
  (redo) classification, so the choice is on record.
-/

import Proofs.RecoveryEq
import Proofs.Undo
import Proofs.SnapshotModel

namespace Idempotence

open Model Durable P2

/-! ### §1. The naive reading is false (pinned)

The crashed recovery of the prefix `naiveR` — tx 1's
two writes, no Commit — appends two CLRs (one per
compensated update). Under the redo classification
(`SnapshotModel.proj`), a CLR's Durable image is an
`update` record on the compensated record's page, so
the post-crash prefix is `naiveR ++ naiveExtra` below.
The semantic route then counts four runtime records,
its `prefixSteps` runs into tx 2's commit, and the
"recovered" content shows tx 2's write — although the
original prefix's committed content is empty and the
first recovery (which never saw tx 2's records) could
not have produced it. -/

/-- The execution: tx 1 writes keys 7 and 8 (both
records durable, in the prefix); tx 2 then writes
key 9 and commits (both records past the prefix). -/
def naiveLs : List Label :=
  [.begin 1, .acquire 1 7, .stage 1 7 ⟨#[65]⟩,
   .applyWrite 1 7,
   .acquire 1 8, .stage 1 8 ⟨#[66]⟩, .applyWrite 1 8,
   .begin 2, .acquire 2 9, .stage 2 9 ⟨#[67]⟩,
   .applyWrite 2 9, .commit 2]

/-- The original durable prefix: tx 1's two Update
records. -/
def naiveR : List LogRec := [⟨.update, 7⟩, ⟨.update, 8⟩]

/-- The Durable images, under the redo classification,
of the crashed recovery's two CLR appends (a CLR for
the update on page 7 and one for the update on
page 8). -/
def naiveExtra : List LogRec := [⟨.update, 7⟩, ⟨.update, 8⟩]

/-- The two sides, computed: the extended prefix
"recovers" tx 2's committed write; the original
prefix's committed content is empty. -/
theorem naive_compute :
    recoveredContent naiveLs (naiveR ++ naiveExtra)
      = [(9, ⟨#[67]⟩)]
    ∧ committedContentOfPrefix' naiveLs naiveR = [] := by
  decide

/-- **The naive (redo-classification) reading of
idempotence is false**: re-running the semantic route
on the prefix extended by the CLR appends' redo
images does not yield the original committed
content. -/
theorem naive_falsified :
    recoveredContent naiveLs (naiveR ++ naiveExtra)
      ≠ committedContentOfPrefix' naiveLs naiveR := by
  obtain ⟨h1, h2⟩ := naive_compute
  rw [h1, h2]
  decide

/-- The extended state is not linked to the original
execution either: its runtime records are not an
initial segment of the execution's log. This is the
precise point of failure — S4.6a's headline quantifies
over linked states, and the redo-classified extension
is not one. -/
theorem naive_not_linked (d' : DurableState)
    (hd : validPrefix d' = naiveR ++ naiveExtra) :
    ¬ Linked naiveLs d' := by
  intro hL
  obtain ⟨rest, hr⟩ := hL
  rw [hd] at hr
  have h3 := congrArg (List.take 3) hr
  have hLHS : List.take 3 (logOf naiveLs)
      = [⟨.update, 7⟩, ⟨.update, 8⟩, ⟨.update, 9⟩] := by
    decide
  have hrr : runtimeRecs (naiveR ++ naiveExtra)
      = [⟨.update, 7⟩, ⟨.update, 8⟩, ⟨.update, 7⟩,
        ⟨.update, 8⟩] := by
    decide
  have hRHS : List.take 3
        (runtimeRecs (naiveR ++ naiveExtra) ++ rest)
      = [⟨.update, 7⟩, ⟨.update, 8⟩, ⟨.update, 7⟩] := by
    rw [hrr, List.take_append]
    simp
  rw [hLHS, hRHS] at h3
  exact (by decide :
    ([⟨.update, 7⟩, ⟨.update, 8⟩, ⟨.update, 9⟩]
      : List LogRec)
    ≠ [⟨.update, 7⟩, ⟨.update, 8⟩, ⟨.update, 7⟩]) h3

/-! ### §2. The factoring, and the semantic headline

Both sides of S4.6a's headline read a durable prefix
only through `prefixSteps` (hence through the
runtime-record count) and `commitCut` (the commit
count). Records the runtime model does not produce
(`isRuntimeRec r = false` — bookkeeping: checkpoint,
Abort, End, and, for the route, the recovery appends
of §3) change neither count. -/

/-- A list of route-invisible records filters away
under any predicate that only runtime records
satisfy. -/
theorem filter_invisible_eq_nil {extra : List LogRec}
    {p : LogRec → Bool}
    (hp : ∀ r, p r = true → isRuntimeRec r = true)
    (h : ∀ r ∈ extra, isRuntimeRec r = false) :
    extra.filter p = [] := by
  induction extra with
  | nil => rfl
  | cons r rs ih =>
    have hr : p r = false := by
      cases hpr : p r with
      | false => rfl
      | true =>
        have := hp r hpr
        rw [h r (List.Mem.head rs)] at this
        cases this
    have hrs : ∀ r' ∈ rs, isRuntimeRec r' = false :=
      fun r' hr' => h r' (List.mem_cons_of_mem r hr')
    simp [hr, ih hrs]

/-- The runtime records of an invisibly extended
prefix are the original's. -/
theorem runtimeRecs_append_of_invisible
    {R extra : List LogRec}
    (h : ∀ r ∈ extra, isRuntimeRec r = false) :
    runtimeRecs (R ++ extra) = runtimeRecs R := by
  unfold runtimeRecs
  rw [List.filter_append,
    filter_invisible_eq_nil (fun r hr => hr) h,
    List.append_nil]

/-- The commit count of an invisibly extended prefix
is the original's (a Commit record is a runtime
record). -/
theorem commitCount_append_of_invisible
    {R extra : List LogRec}
    (h : ∀ r ∈ extra, isRuntimeRec r = false) :
    commitCount (R ++ extra) = commitCount R := by
  unfold commitCount
  have hcom : ∀ r, isCommitRec r = true
      → isRuntimeRec r = true := by
    intro r hr
    cases hk : r.kind <;> simp [isCommitRec, isRuntimeRec, hk] at hr ⊢
  rw [List.filter_append,
    filter_invisible_eq_nil hcom h]
  simp

/-- The commit cut of an invisibly extended prefix
is the original's. -/
theorem commitCut_append_of_invisible
    {R extra : List LogRec}
    (h : ∀ r ∈ extra, isRuntimeRec r = false) :
    commitCut (R ++ extra) = commitCut R :=
  commitCount_append_of_invisible h

/-- `prefixSteps` is unchanged by an invisible
extension. -/
theorem prefixSteps_append_of_invisible
    {ls : List Label} {R extra : List LogRec}
    (h : ∀ r ∈ extra, isRuntimeRec r = false) :
    prefixSteps ls (R ++ extra) = prefixSteps ls R := by
  unfold prefixSteps
  rw [runtimeRecs_append_of_invisible h]

/-- The losers of an invisibly extended prefix are
the original's. -/
theorem losersOf_append_of_invisible
    {ls : List Label} {R extra : List LogRec}
    (h : ∀ r ∈ extra, isRuntimeRec r = false) :
    losersOf ls (R ++ extra) = losersOf ls R := by
  unfold losersOf prefixWriters
  rw [prefixSteps_append_of_invisible h]

/-- The recovered content is unchanged by an
invisible extension. -/
theorem recoveredContent_append_of_invisible
    {ls : List Label} {R extra : List LogRec}
    (h : ∀ r ∈ extra, isRuntimeRec r = false) :
    recoveredContent ls (R ++ extra)
      = recoveredContent ls R := by
  unfold recoveredContent recoverState
  rw [prefixSteps_append_of_invisible h,
    losersOf_append_of_invisible h]

/-- The prefix-time state is unchanged by an
invisible extension. -/
theorem prefixState_append_of_invisible
    {ls : List Label} {R extra : List LogRec}
    (h : ∀ r ∈ extra, isRuntimeRec r = false) :
    prefixState ls (R ++ extra) = prefixState ls R := by
  unfold prefixState
  rw [prefixSteps_append_of_invisible h]

/-- The corrected committed content is unchanged by
an invisible extension. -/
theorem committedContentOfPrefix'_append_of_invisible
    {ls : List Label} {R extra : List LogRec}
    (h : ∀ r ∈ extra, isRuntimeRec r = false) :
    committedContentOfPrefix' ls (R ++ extra)
      = committedContentOfPrefix' ls R := by
  unfold committedContentOfPrefix'
  rw [prefixState_append_of_invisible h,
    commitCut_append_of_invisible h]

/-- The link is preserved by an invisible extension
of the valid prefix. -/
theorem linked_append_of_invisible
    {ls : List Label} {d d' : DurableState}
    {extra : List LogRec}
    (hLink : Linked ls d)
    (hd' : validPrefix d' = validPrefix d ++ extra)
    (h : ∀ r ∈ extra, isRuntimeRec r = false) :
    Linked ls d' := by
  obtain ⟨rest, hr⟩ := hLink
  refine ⟨rest, ?_⟩
  rw [hd', runtimeRecs_append_of_invisible h]
  exact hr

/-- **Idempotence, semantic form.** Recovery of a
durable state whose valid prefix is the original's
extended by route-invisible records yields the
original prefix's committed content (corrected
reading). No hypothesis on `d'` beyond the shape of
its valid prefix is needed: both sides of S4.6a are
computed from `ls` and the prefix alone. -/
theorem recovery_idempotent_content
    {ls : List Label} {s : State} {d d' : DurableState}
    {extra : List LogRec}
    (hExec : Execution ls s) (hLink : Linked ls d)
    (hd' : validPrefix d' = validPrefix d ++ extra)
    (h : ∀ r ∈ extra, isRuntimeRec r = false) :
    recoveredContent ls (validPrefix d')
      = committedContentOfPrefix' ls (validPrefix d) := by
  have hLink' := linked_append_of_invisible hLink hd' h
  have h1 := RecoveryEq.recovered_eq hExec hLink'
  rw [hd'] at h1
  rw [hd']
  exact h1.trans (committedContentOfPrefix'_append_of_invisible h)

/-- The packaged statement (S4.6b's headline, in the
shape of `P2DetStatement'`): for every linked
execution and every invisible extension of the valid
prefix, recovery of the extended state yields the
original committed content. -/
def IdempotenceStatement : Prop :=
  ∀ (ls : List Label) (s : State) (dls : List DLabel)
    (d d' : DurableState) (extra : List LogRec),
    Execution ls s → DExecution dls d → DurableStateOk d →
    Linked ls d → ¬ FailureEventF d →
    validPrefix d' = validPrefix d ++ extra →
    (∀ r ∈ extra, isRuntimeRec r = false) →
    recoveredContent ls (validPrefix d')
      = committedContentOfPrefix' ls (validPrefix d)

theorem idempotence_statement : IdempotenceStatement := by
  intro ls s dls d d' extra hExec _ _ hLink _ hd' h
  exact recovery_idempotent_content hExec hLink hd' h

/-- Idempotence in its symmetric form: recovery of
the extended state recovers exactly what recovery of
the original state recovers. -/
theorem recoveredContent_idem
    {ls : List Label} {d d' : DurableState}
    {extra : List LogRec}
    (hd' : validPrefix d' = validPrefix d ++ extra)
    (h : ∀ r ∈ extra, isRuntimeRec r = false) :
    recoveredContent ls (validPrefix d')
      = recoveredContent ls (validPrefix d) := by
  rw [hd']
  exact recoveredContent_append_of_invisible h

/-! ### §3. The crashed recovery's appends, at the
record level

Over full records (`JomoDB.LogRecord` — the level of
S4.3–S4.5, where a CLR is a CLR), a recovery's undo
appends, for each loser, one CLR per update record
the undo walk compensates (mirroring the
implementation's sink/fallback CLR: the compensated
record's page, `undoNextLsn` = the compensated
record's `prevLsn` — the walk's next pointer), then
an Abort if the walk met no Abort record, then an
End; a committing winner gets just its End. A crash
truncates that append sequence at an arbitrary point:
globally the surviving appends are bookkeeping-typed,
and per transaction they are a prefix of that
transaction's append stream (the implementation
interleaves the CLR phase across losers with a global
heap; the per-transaction projection of a crash
prefix is a prefix regardless of interleaving, and
every fact proved here is per-transaction or
typewise). -/

open Analysis in
/-- The true ATT entry of `T` over the stream `S`. -/
def attEntry (S : List JomoDB.LogRecord)
    (T : JomoDB.TxId) : Option Analysis.AttState :=
  alookup (Analysis.trueTables S).att T

/-- The undo walk's start for `T` over `S`: its true
ATT entry's undo pointer (`0` if there is no entry —
the walk is then empty). -/
def undoStart (S : List JomoDB.LogRecord)
    (T : JomoDB.TxId) : Nat :=
  ((attEntry S T).map Analysis.AttState.undoNextLsn).getD 0

/-- The CLR appended when the undo of `T` compensates
the record `r`: the compensated record's page, and
`undoNextLsn` = the compensated record's `prevLsn`
(the walk's next pointer). Mirrors
`Recovery.appendUndoRecord`'s CLR (sink or fallback —
both carry `undoNextLsn = current.prevLsn`). -/
def clrOf (T : JomoDB.TxId) (r : JomoDB.LogRecord) :
    JomoDB.LogRecord :=
  { type := .clr, txId := T, pageId := r.pageId,
    undoNextLsn := r.prevLsn }

/-- The Abort record closing a loser's undo whose
chain held no Abort. -/
def abortOf (T : JomoDB.TxId) : JomoDB.LogRecord :=
  { type := .abort, txId := T }

/-- The End record closing a transaction's recovery
processing. -/
def endOf (T : JomoDB.TxId) : JomoDB.LogRecord :=
  { type := .«end», txId := T }

/-- The CLR appends of `T`'s undo over `S`: one per
update record the walk from the ATT start visits, in
walk order. (The walk also steps through CLR /
page-image / abort records; those advance the chain
without a new CLR — `Undo.lean`'s walk.) -/
def clrAppends (S : List JomoDB.LogRecord)
    (T : JomoDB.TxId) : List JomoDB.LogRecord :=
  (Undo.undoChain S (undoStart S T)).filterMap
    (fun p => match S[p]? with
      | some r => if r.type = .update
          then some (clrOf T r) else none
      | none => none)

/-- Did `T`'s walk over `S` meet an Abort record?
(The implementation tracks this as `hasAbort`; the
closing Abort is appended only if it did not.) -/
def walkHasAbort (S : List JomoDB.LogRecord)
    (T : JomoDB.TxId) : Bool :=
  (Undo.undoChain S (undoStart S T)).any
    (fun p => match S[p]? with
      | some r => r.type = .abort
      | none => false)

/-- The append stream of one transaction's recovery
processing over `S`: nothing if the transaction has
no ATT entry; just the End for a committing winner;
the CLR appends, the closing Abort (if the walk met
none) and the End for a loser. -/
def appStream (S : List JomoDB.LogRecord)
    (T : JomoDB.TxId) : List JomoDB.LogRecord :=
  match attEntry S T with
  | none => []
  | some a =>
    if a.status = .committing then [endOf T]
    else clrAppends S T
      ++ (if walkHasAbort S T then [] else [abortOf T])
      ++ [endOf T]

/-- A transaction's append stream, when it has an ATT
entry, ends with its End record, and every record
before the End is a CLR or an Abort. -/
theorem appStream_decomp (S : List JomoDB.LogRecord)
    (T : JomoDB.TxId) {a : Analysis.AttState}
    (ha : attEntry S T = some a) :
    ∃ pre, appStream S T = pre ++ [endOf T]
      ∧ ∀ r ∈ pre, r.type = .clr ∨ r.type = .abort := by
  by_cases hc : a.status = .committing
  · exact ⟨[], by simp [appStream, ha, hc],
      fun r hr => by cases hr⟩
  · refine ⟨clrAppends S T
      ++ (if walkHasAbort S T then [] else [abortOf T]),
      by simp [appStream, ha, hc, List.append_assoc],
      ?_⟩
    intro r hr
    rw [List.mem_append] at hr
    rcases hr with h | h
    · -- a CLR append
      unfold clrAppends at h
      rw [List.mem_filterMap] at h
      obtain ⟨p, -, hp⟩ := h
      cases hSr : S[p]? with
      | none => rw [hSr] at hp; cases hp
      | some rec =>
        rw [hSr] at hp
        dsimp only at hp
        by_cases hupd : rec.type = .update
        · rw [if_pos hupd] at hp
          have hce : clrOf T rec = r := Option.some.inj hp
          rw [← hce]
          exact Or.inl rfl
        · rw [if_neg hupd] at hp; cases hp
    · by_cases hab : walkHasAbort S T
      · rw [if_pos hab] at h; cases h
      · rw [if_neg hab] at h
        simp only [List.mem_singleton] at h
        rw [h]
        exact Or.inr rfl

/-- **A crashed recovery's durable appends** over the
stream `S`: every appended record is bookkeeping —
a CLR, an Abort, an End, or the recovery-end
EndCheckpoint (a system record, `txId = 0`) — and,
per transaction `T ≠ 0`, the appended records of `T`
are a prefix of `T`'s append stream. (Dummy CLRs of
transaction 0, closing nested top actions, are
covered by the type clause: analysis never routes
them to an ATT entry.) -/
def CrashedRecovery (S : List JomoDB.LogRecord)
    (extra : List JomoDB.LogRecord) : Prop :=
  (∀ r ∈ extra, (r.type = .clr ∨ r.type = .abort
      ∨ r.type = .«end»)
    ∨ (r.type = .endCheckpoint ∧ r.txId = 0))
  ∧ ∀ T : JomoDB.TxId, T ≠ 0 →
    ∃ k, extra.filter (fun r => r.txId == T)
      = (appStream S T).take k

/-- Every record of a transaction's append stream is
a CLR, an Abort, or an End. -/
theorem appStream_types (S : List JomoDB.LogRecord)
    (T : JomoDB.TxId) :
    ∀ r ∈ appStream S T, r.type = .clr
      ∨ r.type = .abort ∨ r.type = .«end» := by
  intro r hr
  cases ha : attEntry S T with
  | none =>
    simp only [appStream, ha] at hr
    cases hr
  | some a =>
    by_cases hc : a.status = .committing
    · simp only [appStream, ha, if_pos hc,
        List.mem_singleton] at hr
      rw [hr]
      exact Or.inr (Or.inr rfl)
    · simp only [appStream, ha, if_neg hc,
        List.mem_append, List.mem_singleton] at hr
      rcases hr with (h | h) | h
      · -- a CLR append
        unfold clrAppends at h
        rw [List.mem_filterMap] at h
        obtain ⟨p, -, hp⟩ := h
        cases hSr : S[p]? with
        | none => rw [hSr] at hp; cases hp
        | some rec =>
          rw [hSr] at hp
          dsimp only at hp
          by_cases hupd : rec.type = .update
          · rw [if_pos hupd] at hp
            have hce : clrOf T rec = r := Option.some.inj hp
            rw [← hce]
            exact Or.inl rfl
          · rw [if_neg hupd] at hp; cases hp
      · -- the closing Abort, if present
        by_cases hab : walkHasAbort S T
        · rw [if_pos hab] at h; cases h
        · rw [if_neg hab] at h
          simp only [List.mem_singleton] at h
          rw [h]
          exact Or.inr (Or.inl rfl)
      · rw [h]
        exact Or.inr (Or.inr rfl)

/-- Is this a runtime record type at the full-record
level — a genuine Update or a Commit? (Recovery
appends are neither; runtime-rollback CLRs are not
runtime records either — the runtime model's abort
is record-free.) -/
def isRuntimeType (t : JomoDB.LogRecordType) : Bool :=
  t == .update || t == .commit

/-- The stream's runtime records: its genuine Updates
and Commits, in order. -/
def streamRuntime (S : List JomoDB.LogRecord) :
    List JomoDB.LogRecord :=
  S.filter (fun r => isRuntimeType r.type)

/-- A list of bookkeeping-typed records filters away
under any predicate that no bookkeeping record
satisfies. -/
theorem filter_bookkeeping_eq_nil
    {extra : List JomoDB.LogRecord}
    {p : JomoDB.LogRecord → Bool}
    (hp : ∀ r, (r.type = .clr ∨ r.type = .abort
        ∨ r.type = .«end»)
      ∨ (r.type = .endCheckpoint ∧ r.txId = 0)
      → p r = false)
    (h : ∀ r ∈ extra, (r.type = .clr ∨ r.type = .abort
        ∨ r.type = .«end»)
      ∨ (r.type = .endCheckpoint ∧ r.txId = 0)) :
    extra.filter p = [] := by
  induction extra with
  | nil => rfl
  | cons r rs ih =>
    have hrs : ∀ r' ∈ rs, (r'.type = .clr
        ∨ r'.type = .abort ∨ r'.type = .«end»)
        ∨ (r'.type = .endCheckpoint ∧ r'.txId = 0) :=
      fun r' hr' => h r' (List.mem_cons_of_mem r hr')
    rw [List.filter_cons,
      if_neg (by simp [hp r (h r (List.Mem.head rs))]),
      ih hrs]

/-- A crashed recovery's appends add no runtime
records: the extended stream's runtime projection is
the original's. -/
theorem streamRuntime_append_crashed
    {S extra : List JomoDB.LogRecord}
    (h : CrashedRecovery S extra) :
    streamRuntime (S ++ extra) = streamRuntime S := by
  unfold streamRuntime
  rw [List.filter_append,
    filter_bookkeeping_eq_nil
      (p := fun r => isRuntimeType r.type)
      (fun r hr => by
        rcases hr with (h | h | h) | ⟨h, -⟩ <;>
          simp [isRuntimeType, h])
      h.1,
    List.append_nil]

/-- A crashed recovery's appends add no Commit
records: the extended stream's commit count is the
original's. -/
theorem streamCommitCount_append_crashed
    {S extra : List JomoDB.LogRecord}
    (h : CrashedRecovery S extra) :
    ((S ++ extra).filter
      (fun r => r.type == .commit)).length
    = (S.filter (fun r => r.type == .commit)).length := by
  rw [List.filter_append,
    filter_bookkeeping_eq_nil
      (p := fun r => r.type == .commit)
      (fun r hr => by
        rcases hr with (h | h | h) | ⟨h, -⟩ <;> simp [h])
      h.1,
    List.append_nil]

/-- The Durable image of a recovery append record,
for the semantic route: bookkeeping (`.other`) —
the classification of §2 (see the module header for
why the redo classification `SnapshotModel.proj`,
which sends a CLR to `.update`, is not the route's).
The page field is the record's page, as `proj`
carries it; the route never reads it for `.other`
records. -/
def durImg (r : JomoDB.LogRecord) : LogRec :=
  ⟨.other, r.pageId.toNat⟩

/-- A recovery append's Durable image is invisible
to the semantic route. -/
theorem durImg_invisible (r : JomoDB.LogRecord) :
    isRuntimeRec (durImg r) = false := rfl

/-- **Idempotence, combined headline.** Let `d` be a
durable state linked to the execution `ls`, let `S`
be the full-record stream of its log (projecting to
its valid prefix, the tie `SnapshotModel` maintains),
and let `extra` be a crashed recovery's durable
appends over `S`. Then recovery of the post-crash
state — the original valid prefix extended by the
appends' Durable images — yields the original
prefix's committed content, in the corrected (R2)
reading. (The proof goes through §2's invisibility
factoring alone; the projection tie places `extra`
as appends of *this* log's recovery.) -/
theorem recovery_idempotent_of_crashed
    {ls : List Label} {s : State} {d : DurableState}
    {S extra : List JomoDB.LogRecord}
    (hExec : Execution ls s) (hLink : Linked ls d)
    (_hS : S.map SnapshotModel.proj = validPrefix d)
    (_hCrash : CrashedRecovery S extra) :
    recoveredContent ls
        (validPrefix d ++ extra.map durImg)
      = committedContentOfPrefix' ls (validPrefix d) := by
  have hinv : ∀ r ∈ extra.map durImg,
      isRuntimeRec r = false := by
    intro r hr
    obtain ⟨r', -, rfl⟩ := List.mem_map.mp hr
    exact durImg_invisible r'
  have hd' : validPrefix
        { d with segs := [validPrefix d ++ extra.map durImg] }
      = validPrefix d ++ extra.map durImg := by
    simp [validPrefix_eq, durableRecs]
  rw [← hd']
  exact recovery_idempotent_content hExec hLink hd' hinv

/-! ### §4. The mechanism, at the record level -/

/-- The tagged transaction records split over a
stream append, at the shifted base. -/
theorem txRecords_append (S extra : List JomoDB.LogRecord)
    (T : JomoDB.TxId) :
    Analysis.txRecords (S ++ extra) T
      = Analysis.txRecords S T
        ++ (Analysis.tagFrom S.length extra).filter
          (fun p => p.2.txId == T) := by
  unfold Analysis.txRecords
  rw [Analysis.tagFrom_append, Nat.zero_add,
    List.filter_append]

/-- A tagged list of foreign records contributes no
records of `T`. -/
theorem filter_tagFrom_foreign {T : JomoDB.TxId} :
    ∀ (extra : List JomoDB.LogRecord),
      (∀ r ∈ extra, r.txId ≠ T) → ∀ n,
        (Analysis.tagFrom n extra).filter
          (fun p => p.2.txId == T) = [] := by
  intro extra
  induction extra with
  | nil => intro _ n; rfl
  | cons r rs ih =>
    intro h n
    have hr : r.txId ≠ T := h r (List.Mem.head rs)
    have hrs : ∀ r' ∈ rs, r'.txId ≠ T :=
      fun r' hr' => h r' (List.mem_cons_of_mem r hr')
    have hbe : (r.txId == T) = false := by
      simpa using hr
    simp only [Analysis.tagFrom, List.filter_cons]
    rw [if_neg (by simp [hbe]), ih hrs (n + 1)]

/-- The incarnation of a transaction the appends do
not touch is unchanged. -/
theorem incarnation_append_of_foreign
    {S extra : List JomoDB.LogRecord} {T : JomoDB.TxId}
    (h : ∀ r ∈ extra, r.txId ≠ T) :
    Analysis.incarnation (S ++ extra) T
      = Analysis.incarnation S T := by
  unfold Analysis.incarnation
  rw [txRecords_append, filter_tagFrom_foreign extra h,
    List.append_nil]

/-- The true ATT entry of an untouched transaction
is unchanged by the appends. -/
theorem att_append_of_foreign
    {S extra : List JomoDB.LogRecord} {T : JomoDB.TxId}
    (hT : T ≠ 0) (h : ∀ r ∈ extra, r.txId ≠ T) :
    alookup (Analysis.trueTables (S ++ extra)).att T
      = alookup (Analysis.trueTables S).att T := by
  rw [Analysis.att_eq (S ++ extra) hT,
    Analysis.att_eq S hT,
    incarnation_append_of_foreign h]

/-- Analysis from any seed: records of other
transactions do not move `T`'s ATT entry. -/
theorem analyzeAtt_foreign_stable :
    ∀ (l : List JomoDB.LogRecord)
      (seed : Analysis.Tables) (n : Nat) {T : JomoDB.TxId},
      (∀ r ∈ l, r.txId ≠ T) →
      alookup (Analysis.analyzeFrom seed n l).att T
        = alookup seed.att T := by
  intro l
  induction l with
  | nil => intro seed n T _; rfl
  | cons r rs ih =>
    intro seed n T h
    have hr : r.txId ≠ T := h r (List.Mem.head rs)
    have hrs : ∀ r' ∈ rs, r'.txId ≠ T :=
      fun r' hr' => h r' (List.mem_cons_of_mem r hr')
    have e1 : Analysis.analyzeFrom seed n (r :: rs)
        = Analysis.analyzeFrom (Analysis.applyRec seed n r)
            (n + 1) rs := rfl
    rw [e1, ih (Analysis.applyRec seed n r) (n + 1) hrs]
    exact Analysis.alookup_applyAtt_of_ne _ _ _ hr.symm

/-- Split a list at the last record a filter
selects, when the filtered list is known to end in
that record. -/
theorem filter_split_of_eq_append_singleton
    {P : JomoDB.LogRecord → Bool}
    {l F : List JomoDB.LogRecord} {x : JomoDB.LogRecord}
    (hPx : P x = true) (h : l.filter P = F ++ [x]) :
    ∃ pre post, l = pre ++ [x] ++ post
      ∧ pre.filter P = F ∧ post.filter P = [] := by
  induction l generalizing F with
  | nil => cases F <;> simp at h
  | cons r rs ih =>
    rw [List.filter_cons] at h
    by_cases hPr : P r = true
    · rw [if_pos hPr] at h
      cases hF : F with
      | nil =>
        rw [hF, List.nil_append, List.cons.injEq] at h
        exact ⟨[], rs,
          by simp only [h.1, List.nil_append,
            List.cons_append], rfl, h.2⟩
      | cons f F' =>
        rw [hF, List.cons_append, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := h
        obtain ⟨pre, post, h3, h4, h5⟩ := ih h2
        refine ⟨r :: pre, post, ?_, ?_, h5⟩
        · simp only [h3, List.cons_append]
        · rw [List.filter_cons, if_pos hPr, h4, h1]
    · rw [if_neg hPr] at h
      obtain ⟨pre, post, h3, h4, h5⟩ := ih h
      refine ⟨r :: pre, post, ?_, ?_, h5⟩
      · simp only [h3, List.cons_append]
      · rw [List.filter_cons, if_neg hPr, h4]

/-- If the last record of `T` in `extra` is an End
record, the true ATT of the extended stream has no
entry for `T`: the second recovery does not process
it again. -/
theorem att_none_of_last_end
    {S extra : List JomoDB.LogRecord} {T : JomoDB.TxId}
    (hT : T ≠ 0)
    {pre post : List JomoDB.LogRecord}
    (hExtra : extra = pre ++ [endOf T] ++ post)
    (hpost : ∀ r ∈ post, r.txId ≠ T) :
    alookup (Analysis.trueTables (S ++ extra)).att T
      = none := by
  have hTables : Analysis.trueTables (S ++ extra)
      = Analysis.analyzeFrom (Analysis.trueTables S)
          S.length extra := by
    unfold Analysis.trueTables
    rw [Analysis.analyzeFrom_append]
    simp
  rw [hTables, hExtra]
  have h1 : Analysis.analyzeFrom (Analysis.trueTables S)
        S.length (pre ++ [endOf T] ++ post)
      = Analysis.analyzeFrom
          (Analysis.analyzeFrom
            (Analysis.analyzeFrom (Analysis.trueTables S)
              S.length pre)
            (S.length + pre.length) [endOf T])
          (S.length + pre.length + 1) post := by
    simp only [Analysis.analyzeFrom_append,
      List.length_append, List.length_singleton,
      Nat.add_assoc]
  rw [h1, analyzeAtt_foreign_stable post _ _ hpost]
  have h2 : alookup
        (Analysis.analyzeFrom
          (Analysis.analyzeFrom (Analysis.trueTables S)
            S.length pre)
          (S.length + pre.length) [endOf T]).att T
      = none := by
    show alookup
        (Analysis.applyRec
          (Analysis.analyzeFrom (Analysis.trueTables S)
            S.length pre)
          (S.length + pre.length) (endOf T)).att T = none
    have h4 := Analysis.alookup_applyAtt_self
      (Analysis.analyzeFrom (Analysis.trueTables S)
        S.length pre).att
      (S.length + pre.length) (endOf T)
      (by simpa [endOf] using hT)
    exact h4
  exact h2

/-- **Drop-out.** If a crashed recovery's appends
contain `T`'s closing End record, then `T` has no
entry in the true ATT of the extended stream: the
second recovery does not process `T` again. -/
theorem dropout_of_crashed
    {S extra : List JomoDB.LogRecord} {T : JomoDB.TxId}
    (hT : T ≠ 0) (hCrash : CrashedRecovery S extra)
    (hEnd : endOf T ∈ extra) :
    alookup (Analysis.trueTables (S ++ extra)).att T
      = none := by
  obtain ⟨k, hk⟩ := hCrash.2 T hT
  have hEndF : endOf T
      ∈ extra.filter (fun r => r.txId == T) :=
    List.mem_filter.mpr ⟨hEnd, beq_self_eq_true T⟩
  rw [hk] at hEndF
  -- the ATT entry exists (its End is in the stream)
  have hAtt : ∃ a, attEntry S T = some a := by
    by_cases hnone : attEntry S T = none
    · exfalso
      have hst : appStream S T = [] := by
        simp [appStream, hnone]
      rw [hst, List.take_nil] at hEndF
      cases hEndF
    · cases h : attEntry S T with
      | none => exact absurd h hnone
      | some a => exact ⟨a, rfl⟩
  obtain ⟨a, ha⟩ := hAtt
  obtain ⟨pre, hpre, hpreTy⟩ := appStream_decomp S T ha
  -- the End record is not among the stream's prefix
  have hx : endOf T ∉ pre := by
    intro hmem
    rcases hpreTy (endOf T) hmem with h | h <;> cases h
  -- so the take reaches the stream's last record
  have hlen : (appStream S T).length ≤ k := by
    by_cases hle : (appStream S T).length ≤ k
    · exact hle
    · exfalso
      have hL : (appStream S T).length
          = pre.length + 1 := by rw [hpre]; simp
      have hkl : k ≤ pre.length := by omega
      rw [hpre, List.take_append,
        Nat.sub_eq_zero_of_le hkl, List.take_zero,
        List.append_nil] at hEndF
      exact hx (List.mem_of_mem_take hEndF)
  have htake : (appStream S T).take k = appStream S T :=
    List.take_of_length_le hlen
  have hfilter : extra.filter (fun r => r.txId == T)
      = pre ++ [endOf T] := hk.trans (htake.trans hpre)
  obtain ⟨pre', post, hsplit, -, hpostfilter⟩ :=
    filter_split_of_eq_append_singleton
      (beq_self_eq_true T) hfilter
  have hpost : ∀ r ∈ post, r.txId ≠ T := by
    intro r hr hEq
    have hbe : (r.txId == T) = true := by
      rw [hEq]
      exact beq_self_eq_true T
    have hmem : r ∈ post.filter (fun r => r.txId == T) :=
      List.mem_filter.mpr ⟨hr, hbe⟩
    rw [hpostfilter] at hmem
    cases hmem
  exact att_none_of_last_end hT hsplit hpost

/-- **Walk append-invariance.** If every position a
walk visits in `S` lies inside `S`, and every pointer
it follows from those positions is `0` or inside
`S`, then appending records to `S` does not change
the walk: the walk never reaches the appended part. -/
theorem undoWalk_append {S : List JomoDB.LogRecord}
    (extra : List JomoDB.LogRecord) :
    ∀ (f s : Nat), (s = 0 ∨ s < S.length) →
      (∀ p ∈ Undo.undoWalk S f s, p < S.length) →
      (∀ p ∈ Undo.undoWalk S f s, ∀ r,
        S[p]? = some r →
          Undo.ptrOf r = 0 ∨ Undo.ptrOf r < S.length) →
      Undo.undoWalk (S ++ extra) f s
        = Undo.undoWalk S f s := by
  intro f
  induction f with
  | zero => intro s _ _ _; rfl
  | succ f ih =>
    intro s hs H1 H2
    show Undo.undoWalk (S ++ extra) (f + 1) s
      = Undo.undoWalk S (f + 1) s
    by_cases hs0 : s = 0
    · subst hs0; rfl
    · have hslt : s < S.length := hs.resolve_left hs0
      cases hget : S[s]? with
      | none =>
        have hge : S.length ≤ s :=
          List.getElem?_eq_none_iff.mp hget
        omega
      | some r =>
        have hget' : (S ++ extra)[s]? = some r := by
          rw [List.getElem?_append_left hslt]
          exact hget
        rw [Undo.undoWalk_succ_some _ f s hget' hs0,
          Undo.undoWalk_succ_some _ f s hget hs0]
        by_cases hv : Undo.ptrOf r = 0
        · rw [if_pos hv, if_pos hv]
        · rw [if_neg hv, if_neg hv]
          congr 1
          have hwalk : Undo.undoWalk S (f + 1) s
              = s :: Undo.undoWalk S f (Undo.ptrOf r) := by
            rw [Undo.undoWalk_succ_some _ f s hget hs0,
              if_neg hv]
          have H1' : ∀ p ∈ Undo.undoWalk S f
                (Undo.ptrOf r), p < S.length := by
            intro p hp
            apply H1 p
            rw [hwalk]
            exact List.mem_cons_of_mem s hp
          have H2' : ∀ p ∈ Undo.undoWalk S f
                (Undo.ptrOf r), ∀ r', S[p]? = some r' →
                Undo.ptrOf r' = 0
                  ∨ Undo.ptrOf r' < S.length := by
            intro p hp r' hr'
            apply H2 p _ r' hr'
            rw [hwalk]
            exact List.mem_cons_of_mem s hp
          have hptr : Undo.ptrOf r < S.length := by
            have hsmem : s ∈ Undo.undoWalk S (f + 1) s := by
              rw [hwalk]
              exact List.Mem.head _
            rcases H2 s hsmem r hget with h0 | hlt
            · exact absurd h0 hv
            · exact hlt
          exact ih (Undo.ptrOf r) (Or.inr hptr) H1' H2'

/-- **Chain append-invariance.** Under the chain
discipline (`UndoWF` plus the barrier at the start),
the undo chain from an incarnation position is
unchanged by appends: the chain's positions are
incarnation positions of `S`, and its pointers stay
inside `S` (`Undo.chain_spec`,
`Undo.ptrOf_eq_zero_or_mem`). -/
theorem undoChain_append_of_chain
    {S extra : List JomoDB.LogRecord} {T : JomoDB.TxId}
    {s : Nat}
    (hWF : Undo.UndoWF S T)
    (hB : Undo.Barrier S T s)
    (hs : ∃ r, (s, r) ∈ Analysis.incarnation S T) :
    Undo.undoChain (S ++ extra) s
      = Undo.undoChain S s := by
  have hspec := (Undo.chain_spec hWF s hB hs).1
  have hlen : ∀ p ∈ Analysis.incarnation S T,
      p.1 < S.length := by
    intro p hp
    have hm := Analysis.incarnation_mem hp
    obtain ⟨htag, -⟩ := List.mem_filter.mp hm
    have h' := (Analysis.mem_tagFrom 0 p.1 p.2 S).mp htag
    obtain ⟨-, hlt, -⟩ := h'
    simpa using hlt
  have hslt : s < S.length := by
    obtain ⟨r, hr⟩ := hs
    exact hlen (s, r) hr
  have H1 : ∀ p ∈ Undo.undoWalk S s s, p < S.length := by
    intro p hp
    obtain ⟨⟨r, hr⟩, -⟩ := hspec p hp
    exact hlen (p, r) hr
  have H2 : ∀ p ∈ Undo.undoWalk S s s, ∀ r,
      S[p]? = some r →
        Undo.ptrOf r = 0 ∨ Undo.ptrOf r < S.length := by
    intro p hp r hr
    obtain ⟨⟨r', hr'⟩, -⟩ := hspec p hp
    have hrr : r' = r := by
      have h1 : S[p]? = some r' :=
        (Undo.rec_of_incarnation hr').1
      rw [h1] at hr
      exact Option.some.inj hr
    rcases Undo.ptrOf_eq_zero_or_mem hWF hr' with h0 | hmem
    · exact Or.inl (by rw [← hrr]; exact h0)
    · obtain ⟨r'', hmem', -⟩ := hmem
      have hlt : Undo.ptrOf r' < S.length :=
        hlen (Undo.ptrOf r', r'') hmem'
      exact Or.inr (by rw [← hrr]; exact hlt)
  unfold Undo.undoChain
  exact undoWalk_append extra s s (Or.inr hslt) H1 H2

/-! ### §4d. Resume: a partially-undone loser

The second half of the mechanism. If the crash
interrupted the undo itself — `T`'s appends are a
prefix of its CLR stream, ending with the CLR that
compensates a particular update record `ru` — then
the extended stream's true ATT entry for `T` is
`aborting` with undo pointer `ptrOf ru`, and the
undo chain from that pointer is the same in both
streams: the second recovery resumes `T`'s undo
exactly where the crashed one stopped. -/

/-- Folding the reset scan over an end-free tagged
list just appends the list to the accumulator. -/
theorem foldl_resetStep_of_no_end :
    ∀ (M : List (Nat × JomoDB.LogRecord))
      (acc : List (Nat × JomoDB.LogRecord)),
      (∀ p ∈ M, p.2.type ≠ .«end») →
      M.foldl Analysis.resetStep acc = acc ++ M := by
  intro M
  induction M with
  | nil => intro acc _; simp
  | cons p ps ih =>
    intro acc h
    have hp : p.2.type ≠ .«end» := h p (List.Mem.head ps)
    have hps : ∀ q ∈ ps, q.2.type ≠ .«end» :=
      fun q hq => h q (List.mem_cons_of_mem p hq)
    rw [List.foldl_cons, Analysis.resetStep_not_end hp,
      ih (acc ++ [p]) hps, List.append_assoc]
    rfl

/-- An end-free tagged list is its own
incarnation basis. -/
theorem afterLastEnd_eq_self_of_no_end
    {M : List (Nat × JomoDB.LogRecord)}
    (h : ∀ p ∈ M, p.2.type ≠ .«end») :
    Analysis.afterLastEnd M = M := by
  unfold Analysis.afterLastEnd
  exact foldl_resetStep_of_no_end M [] h

/-- The after-last-End scan splits over an append
whose right part is end-free. -/
theorem afterLastEnd_append_of_no_end
    {M₁ M₂ : List (Nat × JomoDB.LogRecord)}
    (h : ∀ p ∈ M₂, p.2.type ≠ .«end») :
    Analysis.afterLastEnd (M₁ ++ M₂)
      = Analysis.afterLastEnd M₁
        ++ Analysis.afterLastEnd M₂ := by
  unfold Analysis.afterLastEnd
  rw [List.foldl_append,
    foldl_resetStep_of_no_end M₂ _ h]
  congr 1
  exact (afterLastEnd_eq_self_of_no_end h).symm

/-- A last status record on the right survives an
append on the left. -/
theorem lastStatus_append_of_some
    {A B : List (Nat × JomoDB.LogRecord)}
    {s : Nat × JomoDB.LogRecord}
    (h : Analysis.lastStatus B = some s) :
    Analysis.lastStatus (A ++ B) = some s := by
  induction A with
  | nil => exact h
  | cons p ps ih =>
    show (Analysis.lastStatus (ps ++ B)).or
        (if Analysis.isStatusType p.2.type
          then some p else none) = some s
    rw [ih]
    rfl

/-- The last status record of a tagged list whose
record projection is `M ++ [y]`, with every record
status-bearing, is a pair over `y`. -/
theorem lastStatus_eq_last_of_map_snd
    {B : List (Nat × JomoDB.LogRecord)}
    {M : List JomoDB.LogRecord} {y : JomoDB.LogRecord}
    (hmap : B.map Prod.snd = M ++ [y])
    (htx : ∀ r ∈ M ++ [y],
      Analysis.isStatusType r.type = true) :
    ∃ n, Analysis.lastStatus B = some (n, y) := by
  induction B generalizing M with
  | nil =>
    cases M with
    | nil => simp at hmap
    | cons m M' => simp at hmap
  | cons p ps ih =>
    obtain ⟨n, r⟩ := p
    cases M with
    | nil =>
      simp only [List.map_cons, List.nil_append,
        List.cons.injEq] at hmap
      obtain ⟨h1, h2⟩ := hmap
      have hps : ps = [] := by
        cases ps with
        | nil => rfl
        | cons q qs =>
          simp only [List.map_cons] at h2
          cases h2
      have hty : Analysis.isStatusType r.type = true := by
        rw [h1]
        exact htx y (by simp)
      refine ⟨n, ?_⟩
      rw [hps]
      have e : Analysis.lastStatus [(n, r)]
          = some (n, r) := by
        simp [Analysis.lastStatus, hty]
      rw [e, h1]
    | cons m M' =>
      simp only [List.map_cons, List.cons_append,
        List.cons.injEq] at hmap
      obtain ⟨-, h2⟩ := hmap
      have htx' : ∀ r' ∈ M' ++ [y],
          Analysis.isStatusType r'.type = true :=
        fun r' hr' => htx r'
          (List.mem_cons_of_mem m hr')
      obtain ⟨n', hn'⟩ := ih h2 htx'
      refine ⟨n', ?_⟩
      show (Analysis.lastStatus ps).or
          (if Analysis.isStatusType r.type
            then some (n, r) else none) = some (n', y)
      rw [hn']
      rfl

/-- The tagged records of a stream, filtered to a
transaction and projected back, are the stream's
records of that transaction. -/
theorem map_snd_filter_tagFrom
    (extra : List JomoDB.LogRecord) (T : JomoDB.TxId) :
    ∀ n, ((Analysis.tagFrom n extra).filter
        (fun p => p.2.txId == T)).map Prod.snd
      = extra.filter (fun r => r.txId == T) := by
  induction extra with
  | nil => intro n; rfl
  | cons r rs ih =>
    intro n
    have e1 : Analysis.tagFrom n (r :: rs)
        = (n, r) :: Analysis.tagFrom (n + 1) rs := rfl
    by_cases h : (r.txId == T) = true
    · rw [e1]
      simp only [List.filter_cons]
      rw [if_pos h, if_pos h, List.map_cons, ih (n + 1)]
    · rw [e1]
      simp only [List.filter_cons]
      rw [if_neg h, if_neg h, ih (n + 1)]

/-- The barrier holds trivially at `0`: every
incarnation position is `≥ 1` (genesis). -/
theorem barrier_zero {S : List JomoDB.LogRecord}
    {T : JomoDB.TxId} (hWF : Undo.UndoWF S T) :
    Undo.Barrier S T 0 := by
  intro ℓ rc u ru _ _ hu _ _ _ _
  have hu1 : 1 ≤ u := hWF.genesis (u, ru) hu
  omega

/-- The barrier descends to the pointer of any
record the walk visits: induction along the chain,
via `Undo.barrier_step`. -/
theorem barrier_of_visited {S : List JomoDB.LogRecord}
    {T : JomoDB.TxId} (hWF : Undo.UndoWF S T) :
    ∀ (s : Nat), Undo.Barrier S T s →
      (∃ r, (s, r) ∈ Analysis.incarnation S T) →
      ∀ (p : Nat) (rp : JomoDB.LogRecord),
        (p, rp) ∈ Analysis.incarnation S T →
        p ∈ Undo.undoChain S s →
        Undo.Barrier S T (Undo.ptrOf rp) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro hB hs p rp hp hchain
    obtain ⟨rs, hrs⟩ := hs
    rw [Undo.undoChain_eq hWF hrs] at hchain
    by_cases hv : Undo.ptrOf rs = 0
    · rw [if_pos hv] at hchain
      have hps : p = s := List.mem_singleton.mp hchain
      have hrr : rp = rs := by
        subst hps
        exact Undo.incRec_unique hp hrs
      rw [hrr, hv]
      exact barrier_zero hWF
    · rw [if_neg hv] at hchain
      have hB' : Undo.Barrier S T (Undo.ptrOf rs) :=
        Undo.barrier_step hWF hrs hB hv
      have hlt : Undo.ptrOf rs < s :=
        (Undo.ptrOf_eq_zero_or_lt hWF hrs).resolve_left hv
      rcases List.mem_cons.mp hchain with hps | htail
      · have hrr : rp = rs := by
          subst hps
          exact Undo.incRec_unique hp hrs
        rw [hrr]
        exact hB'
      · obtain ⟨r', hr'mem, -⟩ :=
          (Undo.ptrOf_eq_zero_or_mem hWF hrs).resolve_left hv
        exact ih (Undo.ptrOf rs) hlt hB' ⟨r', hr'mem⟩
          p rp hp htail

/-- **Resume.** Let `T` be a loser of `S` whose undo
a crashed recovery interrupted: `T`'s appends in
`extra` are exactly a prefix of its CLR stream,
ending with the CLR compensating the update record
`ru` (so no Abort and no End for `T` were reached).
Then the true ATT of the extended stream holds `T`
as `aborting` with undo pointer `Undo.ptrOf ru`,
and the undo chain from that pointer is the same in
both streams: the second recovery resumes `T`'s
undo exactly where the crashed one stopped, and
re-does none of it. (The `CrashedRecovery`
hypothesis places `extra` in the crashed-recovery
setting; the `T`-local content used here is `hfil`
together with `hpre`.) -/
theorem resume_of_crashed
    {S extra : List JomoDB.LogRecord} {T : JomoDB.TxId}
    (hWF : Undo.UndoWF S T)
    (hNWAA : Analysis.NoWriteAfterAbort S)
    (hT : T ≠ 0) (_hCrash : CrashedRecovery S extra)
    {a : Analysis.AttState} (ha : attEntry S T = some a)
    (hloser : a.status ≠ .committing)
    {u : Nat} {ru : JomoDB.LogRecord}
    (hu : (u, ru) ∈ Analysis.incarnation S T)
    (hru : ru.type = .update)
    {clrs rest : List JomoDB.LogRecord}
    (hpre : clrAppends S T = (clrs ++ [clrOf T ru]) ++ rest)
    (hfil : extra.filter (fun r => r.txId == T)
      = clrs ++ [clrOf T ru]) :
    ∃ a', attEntry (S ++ extra) T = some a'
      ∧ a'.status = .aborting
      ∧ a'.undoNextLsn = Undo.ptrOf ru
      ∧ Undo.undoChain (S ++ extra) (Undo.ptrOf ru)
          = Undo.undoChain S (Undo.ptrOf ru) := by
  have hstart : undoStart S T = a.undoNextLsn := by
    simp [undoStart, ha]
  have hOk : Undo.StartOk S T (undoStart S T) := by
    rw [hstart]
    exact Undo.start_ok_of_att hWF hNWAA hT ha hloser
  -- the CLR stream's visited position compensating
  -- a record with `ru`'s undo pointer
  obtain ⟨p, rec, hpchain, hgetp, hupd, hprev⟩ :
      ∃ p rec, p ∈ Undo.undoChain S (undoStart S T)
        ∧ S[p]? = some rec ∧ rec.type = .update
        ∧ rec.prevLsn = ru.prevLsn := by
    have hmem : clrOf T ru ∈ clrAppends S T := by
      rw [hpre]
      exact List.mem_append_left _
        (List.mem_append_right _
          (List.mem_singleton_self _))
    unfold clrAppends at hmem
    rw [List.mem_filterMap] at hmem
    obtain ⟨p, hpchain, hpEq⟩ := hmem
    cases hgetp : S[p]? with
    | none => rw [hgetp] at hpEq; cases hpEq
    | some rec =>
      rw [hgetp] at hpEq
      dsimp only at hpEq
      by_cases hupd : rec.type = .update
      · rw [if_pos hupd] at hpEq
        exact ⟨p, rec, hpchain, hgetp, hupd,
          congrArg JomoDB.LogRecord.undoNextLsn
            (Option.some.inj hpEq)⟩
      · rw [if_neg hupd] at hpEq; cases hpEq
  have hpos : ∃ r, (undoStart S T, r)
      ∈ Analysis.incarnation S T := by
    rcases hOk.pos with h0 | hpos
    · rw [h0, Undo.undoChain_zero] at hpchain
      cases hpchain
    · exact hpos
  have hspec := (Undo.chain_spec hWF (undoStart S T)
    hOk.barrier hpos).1
  obtain ⟨⟨r', hr'⟩, -⟩ := hspec p hpchain
  have hpinc : (p, rec) ∈ Analysis.incarnation S T := by
    have h1 : S[p]? = some r' :=
      (Undo.rec_of_incarnation hr').1
    rw [h1] at hgetp
    have hrec : rec = r' :=
      (Option.some.inj hgetp).symm
    rw [hrec]
    exact hr'
  have hptr : Undo.ptrOf rec = Undo.ptrOf ru := by
    have hne1 : rec.type ≠ .clr := by simp [hupd]
    have hne2 : ru.type ≠ .clr := by simp [hru]
    unfold Undo.ptrOf
    rw [if_neg hne1, if_neg hne2, hprev]
  have hB : Undo.Barrier S T (Undo.ptrOf ru) := by
    have hB' := barrier_of_visited hWF (undoStart S T)
      hOk.barrier hpos p rec hpinc hpchain
    rwa [hptr] at hB'
  have hchainEq : Undo.undoChain (S ++ extra)
        (Undo.ptrOf ru)
      = Undo.undoChain S (Undo.ptrOf ru) := by
    by_cases hv0 : Undo.ptrOf ru = 0
    · rw [hv0, Undo.undoChain_zero, Undo.undoChain_zero]
    · have hmem2 : ∃ r, (Undo.ptrOf ru, r)
          ∈ Analysis.incarnation S T := by
        rcases Undo.ptrOf_eq_zero_or_mem hWF hpinc
          with h0 | hm
        · exact absurd (hptr ▸ h0) hv0
        · obtain ⟨r', hr'mem, -⟩ := hm
          exact ⟨r', hptr ▸ hr'mem⟩
      exact undoChain_append_of_chain hWF hB hmem2
  -- every record of the partial stream is a CLR
  have hclrTy : ∀ r ∈ clrs ++ [clrOf T ru],
      r.type = .clr := by
    intro r hr
    have hrC : r ∈ clrAppends S T := by
      rw [hpre]
      exact List.mem_append_left _ hr
    unfold clrAppends at hrC
    rw [List.mem_filterMap] at hrC
    obtain ⟨q, -, hqEq⟩ := hrC
    cases hq : S[q]? with
    | none => rw [hq] at hqEq; cases hqEq
    | some recq =>
      rw [hq] at hqEq
      dsimp only at hqEq
      by_cases huq : recq.type = .update
      · rw [if_pos huq] at hqEq
        have hce : clrOf T recq = r := Option.some.inj hqEq
        rw [← hce]
        rfl
      · rw [if_neg huq] at hqEq; cases hqEq
  have hstTy : ∀ r ∈ clrs ++ [clrOf T ru],
      Analysis.isStatusType r.type = true := by
    intro r hr
    have hty : r.type = .clr := hclrTy r hr
    rw [hty]
    decide
  have hBmap : ((Analysis.tagFrom S.length extra).filter
        (fun p => p.2.txId == T)).map Prod.snd
      = clrs ++ [clrOf T ru] :=
    (map_snd_filter_tagFrom extra T S.length).trans hfil
  have hBne : ∀ p ∈ (Analysis.tagFrom S.length extra).filter
        (fun p => p.2.txId == T), p.2.type ≠ .«end» := by
    intro p hp
    have hpm : p.2 ∈ ((Analysis.tagFrom S.length
        extra).filter
        (fun p => p.2.txId == T)).map Prod.snd :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [hBmap] at hpm
    have hty : p.2.type = .clr := hclrTy p.2 hpm
    simp [hty]
  obtain ⟨n, hnB⟩ :=
    lastStatus_eq_last_of_map_snd hBmap hstTy
  have hinc : Analysis.incarnation (S ++ extra) T
      = Analysis.incarnation S T
        ++ (Analysis.tagFrom S.length extra).filter
          (fun p => p.2.txId == T) := by
    unfold Analysis.incarnation
    rw [txRecords_append,
      afterLastEnd_append_of_no_end hBne,
      afterLastEnd_eq_self_of_no_end hBne]
  have hst : Analysis.lastStatus
        (Analysis.incarnation (S ++ extra) T)
      = some (n, clrOf T ru) := by
    rw [hinc]
    exact lastStatus_append_of_some hnB
  have hmemInc : (n, clrOf T ru)
      ∈ Analysis.incarnation (S ++ extra) T := by
    rw [hinc]
    exact List.mem_append_right _
      (Analysis.lastStatus_mem hnB).1
  obtain ⟨a', ha'⟩ := (Analysis.att_present_iff
    (S ++ extra) hT).mpr ⟨(n, clrOf T ru), hmemInc,
      by have hty : (n, clrOf T ru).2.type = .clr := rfl
         rw [hty]
         decide⟩
  refine ⟨a', ha', ?_, ?_, hchainEq⟩
  · have h := Analysis.att_status_of_lastStatus_some
      (S ++ extra) hT hst ha'
    rw [h]
    rfl
  · have h := Analysis.att_undoNext_of_lastStatus_some
      (S ++ extra) hT hst ha'
    rw [h]
    show ru.prevLsn.toNat = Undo.ptrOf ru
    unfold Undo.ptrOf
    rw [if_neg (by simp [hru])]

