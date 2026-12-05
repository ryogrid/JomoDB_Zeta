/-
  P2Statement — the valid prefix, the committed content of a
  prefix, and Theorem P2-det, stated (PROOF-PLAN.md §4.1,
  TODO-PROOF.md S0.7).

  ## Why the statement spans two models

  §4.1's headline — *the recovered content, read through the
  visibility function, equals `committedContentOfPrefix
  (validPrefix d)`* — has one foot in each of Stage 0's
  models. The durable model (`Proofs/Durable.lean`) owns the
  log: its records carry only a kind and a page, its pages
  only stamps, so no content (keys, values, versions) can be
  computed from a `DurableState` alone. The runtime model
  (`Proofs/Model.lean`) owns the content: version chains,
  the status table, and the §3.2 visibility function. The
  statement therefore quantifies over a runtime execution
  and a durable execution together, joined by the link
  predicate `Linked` below: the runtime records of the
  durable valid prefix are an initial segment of the log the
  runtime execution produced. This is the writer-side
  correspondence at this abstraction level; Stage 4 (S4.1)
  makes it a theorem about the full writer model, and S5.2
  inventories it.

  The two sides of the headline are computed by genuinely
  different routes, as §4.1 requires (defining the RHS as a
  fold over recovery's own effect function would make the
  theorem near-reflexive and hide shared bugs):

  - **RHS (semantic).** `committedContentOfPrefix s R` reads
    the execution's *final* state `s` through the visibility
    function at the csn cut `R` determines — the writes of
    exactly the transactions that have a Commit record in
    `R`, applied in csn order (§4.1). No recovery machinery
    is involved.
  - **LHS (recovery route).** `recoveredContent ls R`
    replays the prefix's own steps (ARIES redo = repeat
    history, losers' writes included), erases each loser
    (a transaction with records in the prefix but no Commit
    record there) by the model's undo, and reads the result
    at a fresh snapshot. The byte-level recovery — analysis
    over real segments, pageLSN-gated redo via the tied
    `spliceSpans`, CLR undo — is Stage 4's refinement of
    this route (S4.3–S4.6), not a different statement.

  ## `validPrefix` at this level

  The specification is segmented, as §4.1 prescribes:
  `validPrefixSegs` folds the retained segment list in
  order. At the record abstraction every durable record is
  intact by construction — a torn log tail is absorbed as
  *absent* from the durable segments (the `Durable` header's
  convention) — so each segment contributes in full and the
  valid prefix is the whole durable stream (the agreement
  lemma below). The byte-level refinement, where the
  scanner's five stop conditions (segment-end padding,
  verified zero padding, torn tail, CRC/decode failure,
  stream end) can end the prefix inside a segment, is
  S1.4's. The volatile `pending` tail is never part of the
  prefix: it is not durable, and a crash discards it.

  ## The failure event F

  `open` fails on `d` iff both meta copies are invalid
  **and** a segment the reconstruction scan needs is
  missing (§4.1's conjunction form). At this abstraction
  segments are an unnumbered append-only list, so a *gap*
  is not a representable state; the representable loss of
  the log is its absence, and with at least one segment
  present the rung-2 scan always has its first segment to
  read against (there being no meta to name a log start).
  In particular the no-EndCheckpoint case is **not** a
  failure by itself — it is rung-2 recoverable by the
  empty-snapshot scan (§4.1, §2) — and a kernel check below
  pins a both-copies-invalid state with a present log as
  *not* F. S4.7 proves the iff against the extended model's
  `open`.

  ## Statement carriage (no `sorry`)

  As with P1, the theorems are carried as plain `Prop`
  definitions — `P2DetStatement`, `NoLossStatement` — with
  no `sorry` and no axioms. Stage 4 proves them and adds
  the `#print axioms` lines to `Proofs/AxiomAudit.lean`.
-/

import Proofs.Model
import Proofs.Durable

namespace P2

open Model Durable

/-! ### The valid prefix (segmented specification) -/

/-- The valid prefix of a segmented log, segment by
segment, oldest first: each retained segment contributes
its records in order. At this abstraction every durable
record verifies (see the header), so this is the whole
durable stream; S1.4 refines it to bytes. -/
def validPrefixSegs : List (List LogRec) → List LogRec
  | [] => []
  | s :: ss => s ++ validPrefixSegs ss

/-- The durable valid prefix of `d`: the specification of
§4.1 over the S0.6 durable model. The volatile tail
(`pending`) is excluded — it is not durable. -/
def validPrefix (d : DurableState) : List LogRec :=
  validPrefixSegs d.segs

/-- At the record abstraction the segmented specification
agrees with the flattened durable stream. -/
theorem validPrefixSegs_flatten (ss : List (List LogRec)) :
    validPrefixSegs ss = ss.flatten := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [validPrefixSegs, List.flatten_cons, ih]

/-- The valid prefix is the durable stream. -/
theorem validPrefix_eq (d : DurableState) :
    validPrefix d = durableRecs d :=
  validPrefixSegs_flatten d.segs

/-! ### Checkpoints and commit cuts -/

/-- Is this record a Commit record? -/
def isCommitRec (r : LogRec) : Bool :=
  match r.kind with
  | .commit => true
  | _ => false

/-- Is this record one the runtime model produces (a
physiological update or a Commit)? Checkpoint and FPI
records are writer-side only; the link predicate below is
stated over this projection. -/
def isRuntimeRec (r : LogRec) : Bool :=
  match r.kind with
  | .update => true
  | .commit => true
  | _ => false

/-- The index of the last EndCheckpoint record in a record
list, if any (indices are LSNs — positions in the
flattened stream). -/
def lastEndIdx : List LogRec → Option Nat
  | [] => none
  | r :: rs => match lastEndIdx rs with
    | some i => some (i + 1)
    | none => if isEndCheckpoint r then some 0 else none

/-- `lastCompletedCheckpoint(d)` (§4.1): the greatest LSN
in `validPrefix d` that is an EndCheckpoint record —
whether or not the meta page names it (analysis re-adopts
it, §2). -/
def lastCompletedCheckpoint (d : DurableState) : Option Nat :=
  lastEndIdx (validPrefix d)

/-- The checkpoint the selected meta copy *names*, if any:
the reading §5.3 (iii)'s probe falsifies as the headline's
checkpoint (see the probe below). -/
def namedCheckpoint (d : DurableState) : Option Nat :=
  (selectedMeta d).bind (fun m => m.ckpt)

/-- The number of Commit records in `R`. -/
def commitCount (R : List LogRec) : Nat :=
  (R.filter isCommitRec).length

/-- The number of Commit records at indices `≤ E` in `R`. -/
def commitCountUpTo (R : List LogRec) (E : Nat) : Nat :=
  ((R.take (E + 1)).filter isCommitRec).length

/-- The csn cut of a prefix: commit records appear in the
log in csn order (publication appends the Commit record
under the same ordering that assigns the csn, §2), and
csns are assigned `1, 2, …` in commit order, so the
transactions with a Commit record in `R` are exactly those
with `csn ≤ commitCut R`, and `commitCut R` is the last
one's csn. -/
def commitCut (R : List LogRec) : Nat := commitCount R

/-- The csn cut of the last completed checkpoint of `R`:
the transactions committed at or before its EndCheckpoint
record. `0` (genesis only) when `R` has no EndCheckpoint. -/
def checkpointCut (R : List LogRec) : Nat :=
  match lastEndIdx R with
  | some E => commitCountUpTo R E
  | none => 0

/-! ### Semantic content (the §3.2 visibility reading) -/

/-- The version-valued §3.2 walk: `Model.visibleVersion`'s
control flow (hoisted self-deleter test, creator test,
deleter test) returning the version it stops at. Used by
the no-loss corollary's supersession predicate. -/
def visibleVersionV (status : List (TxId × TxStatus))
    (snap self : TxId) : List Version → Option Version
  | [] => none
  | v :: rest =>
    if v.deleter ≠ 0 ∧ v.deleter = self then none
    else if creatorVisible status snap self v.creator then
      if v.deleter = 0 then some v
      else if deleterApplies status snap v.deleter then none
      else some v
    else visibleVersionV status snap self rest

/-- The content of state `s` read at snapshot `snap`
through the §3.2 visibility function, by a fresh reader
(self `0`, the genesis sentinel: no version is its own,
and the hoisted self-deleter test cannot fire). Present
keys only, ascending — the shape of `Model.scanResult`
without a staged overlay. -/
def contentAt (s : State) (snap : Nat) : List (Key × Value) :=
  (sortKeys (akeys s.content)).filterMap
    (fun k => (visibleVersion s.status snap 0 (chainOf s k)).map
      (fun v => (k, v)))

/-- **`committedContentOfPrefix`** (§4.1, the theorem's
right-hand side — semantic, not a replay fold): the
P1-model content obtained by applying, in csn order, the
writes of exactly the transactions that have a Commit
record in `R`. Reading the final state at the cut *is*
that application: the visibility function admits exactly
the versions whose creators committed at or before the
cut (with an applying deleter mark of the same era making
the key absent), and chain order is creation order, so
later writers supersede earlier ones exactly as the
csn-order application would leave them. That the two
readings agree is the `stateAt` fact of §6.1.3 (S2.3). -/
def committedContentOfPrefix (s : State) (R : List LogRec) :
    List (Key × Value) :=
  contentAt s (commitCut R)

/-- The committed content at the last completed
checkpoint of `R`: the no-loss corollary's baseline. -/
def checkpointContent (s : State) (R : List LogRec) :
    List (Key × Value) :=
  contentAt s (checkpointCut R)

/-! ### The log of a runtime execution, and the link -/

/-- The durable records one runtime label produces: an
applied write (put or delete application) is one
physiological Update record on the key's page (the page is
abstracted to the key at this level); a commit is one
Commit record; every other label writes no record. -/
def recsOfLabel : Label → List LogRec
  | .applyWrite _ k => [⟨.update, k⟩]
  | .commit _ => [⟨.commit, 0⟩]
  | _ => []

/-- The abstract log of a runtime execution, in LSN
order. -/
def logOf (ls : List Label) : List LogRec :=
  ls.flatMap recsOfLabel

/-- The runtime records of a prefix (its Update/Commit
subsequence, order preserved). -/
def runtimeRecs (R : List LogRec) : List LogRec :=
  R.filter isRuntimeRec

/-- The link between the two models: the runtime records
of `d`'s valid prefix are an initial segment of the log
of execution `ls` — the durable log is that execution's
log, flushed up to the prefix and no further. -/
def Linked (ls : List Label) (d : DurableState) : Prop :=
  ∃ rest, logOf ls = runtimeRecs (validPrefix d) ++ rest

/-! ### The recovery route (semantic ARIES) -/

/-- The shortest prefix of `ls` producing the first `n`
runtime records of `logOf ls`: the steps whose records
are exactly the prefix's. Steps producing no record are
carried along (they precede the `n`-th record). -/
def takeStepsFor (ls : List Label) (n : Nat) : List Label :=
  go ls n
where
  go : List Label → Nat → List Label
    | _, 0 => []
    | [], _ => []
    | l :: ls, n => l :: go ls (n - (recsOfLabel l).length)

/-- The execution prefix the durable prefix `R` came
from: the steps producing `R`'s runtime records. -/
def prefixSteps (ls : List Label) (R : List LogRec) :
    List Label :=
  takeStepsFor ls (runtimeRecs R).length

/-- The writer of a label, if it applies a write. -/
def labelWriter : Label → Option TxId
  | .applyWrite T _ => some T
  | _ => none

/-- The committer of a label, if it is a commit. -/
def labelCommitter : Label → Option TxId
  | .commit T => some T
  | _ => none

/-- Did `T` take a commit step in `ls`? -/
def hasCommit (ls : List Label) (T : TxId) : Bool :=
  ls.any (fun l => labelCommitter l == some T)

/-- The transactions with write records in the prefix
steps. -/
def prefixWriters (ls : List Label) (R : List LogRec) :
    List TxId :=
  ((prefixSteps ls R).filterMap labelWriter).eraseDups

/-- The prefix's losers (§6.2.4's analysis at this level):
transactions with records in the prefix and no Commit
record there — still active at the crash, or aborted
after writing; undo owes both the same erasure. -/
def losersOf (ls : List Label) (R : List LogRec) :
    List TxId :=
  (prefixWriters ls R).filter
    (fun T => !hasCommit (prefixSteps ls R) T)

/-- The state recovery leaves, semantically: redo repeats
the prefix's history (replay its steps — losers' writes
included), then undo erases each loser by the model's
`abortEffect` (its created versions removed, its deleter
marks cleared, outcome `aborted`). For an execution the
replay always succeeds; the `none` arm is the total
function's dead branch. -/
def recoverState (ls : List Label) (R : List LogRec) : State :=
  match runFrom initialState (prefixSteps ls R) with
  | none => initialState
  | some s =>
    (losersOf ls R).foldl (fun st T => abortEffect st T) s

/-- The recovered database content: `recoverState` read
through the visibility function at a fresh snapshot (a
fresh transaction's `S(T)` is the post-recovery
`commitSeq`). -/
def recoveredContent (ls : List Label) (R : List LogRec) :
    List (Key × Value) :=
  contentAt (recoverState ls R) (recoverState ls R).commitSeq

/-! ### The failure event F -/

/-- Does model `open` fail on `d`? The §6.5 ladder's
rung 3, in §4.1's conjunction form: both meta copies
invalid (no intact content — torn, absent, or mid-publish
all count) **and** no retained segment for the
reconstruction scan to read. -/
def openFails (d : DurableState) : Bool :=
  (intactMeta d.metaA).isNone && (intactMeta d.metaB).isNone
    && d.segs.isEmpty

/-- **Failure event F** (plan §4.1): `open` fails on `d`.
The no-EndCheckpoint case is not F (rung 2 recovers by
the empty-snapshot scan) — see the pinned checks below. -/
def FailureEventF (d : DurableState) : Prop :=
  openFails d = true

/-! ### The theorems, stated -/

/-- **Theorem P2-det (prefix-end headline, plan §4.1).**
For every runtime execution, every durable execution,
and every resulting durable state satisfying the writer
invariants (`DurableStateOk`), with the durable log
linked to the execution: if `open` does not fail, the
recovered content — read through the visibility function
at a fresh snapshot — equals the semantic committed
content of the full durable valid prefix. Stated here;
the proof is Stage 4's (S4.6a). -/
def P2DetStatement : Prop :=
  ∀ (ls : List Label) (s : State) (dls : List DLabel)
    (d : DurableState),
    Execution ls s → DExecution dls d → DurableStateOk d →
    Linked ls d → ¬ FailureEventF d →
    recoveredContent ls (validPrefix d)
      = committedContentOfPrefix s (validPrefix d)

/-- Supersession within the prefix: some version of `k`
in `s` was created by a transaction committed with csn
in `(lo, hi]`, or the version visible at cut `lo` was
delete-marked by such a transaction. -/
def SupersededInPrefix (s : State) (lo hi : Nat) (k : Key) :
    Prop :=
  (∃ ver ∈ chainOf s k, ∃ c,
    statusOf s ver.creator = .committed c ∧ lo < c ∧ c ≤ hi)
  ∨ (∃ ver, visibleVersionV s.status lo 0 (chainOf s k)
      = some ver ∧ ver.deleter ≠ 0
      ∧ ∃ c, statusOf s ver.deleter = .committed c
        ∧ lo < c ∧ c ≤ hi)

/-- **No-loss corollary (plan §4.3).** Every key/value of
the committed content at the last completed checkpoint
survives in the recovered content, unless superseded by
a later transaction also committed in the valid prefix:
no checkpoint-committed work is lost. Stated here; the
proof is S4.6c's (it follows from P2-det plus the
visibility facts of Stage 2). -/
def NoLossStatement : Prop :=
  ∀ (ls : List Label) (s : State) (dls : List DLabel)
    (d : DurableState),
    Execution ls s → DExecution dls d → DurableStateOk d →
    Linked ls d → ¬ FailureEventF d →
    ∀ (k : Key) (v : Value),
      (k, v) ∈ checkpointContent s (validPrefix d) →
      (k, v) ∈ recoveredContent ls (validPrefix d)
      ∨ ((k, v) ∉ committedContentOfPrefix s (validPrefix d)
        ∧ SupersededInPrefix s (checkpointCut (validPrefix d))
            (commitCut (validPrefix d)) k)

/-! ### Smoke checks: the two routes compute

Tiny executions decided by the kernel: on a committed
write both routes return the value; on an uncommitted
(loser) write both return nothing. -/

/-- A write and a commit. -/
def smokeLs : List Label :=
  [.begin 1, .acquire 1 7, .stage 1 7 ⟨#[65]⟩, .applyWrite 1 7,
   .commit 1]

example : (runFrom initialState smokeLs).map
    (fun s => (recoveredContent smokeLs (logOf smokeLs),
      committedContentOfPrefix s (logOf smokeLs)))
    = some ([(7, ⟨#[65]⟩)], [(7, ⟨#[65]⟩)]) := rfl

/-- A write with no commit: the writer is a loser of its
own prefix; undo erases it on the recovery route, and the
semantic route never admits an active creator. -/
def loserLs : List Label :=
  [.begin 1, .acquire 1 7, .stage 1 7 ⟨#[65]⟩, .applyWrite 1 7]

example : (runFrom initialState loserLs).map
    (fun s => (recoveredContent loserLs (logOf loserLs),
      committedContentOfPrefix s (logOf loserLs)))
    = some ([], []) := rfl

/-! ### Pinned checks: the prefix and F -/

/-- The segmented specification across a segment
boundary: the prefix is the flattened stream, and the
EndCheckpoint sits at flattened index 1. -/
example : (drunFrom initialDurable
    [.appendRec ⟨.commit, 0⟩, .flushLog, .rotateSeg,
     .appendRec ⟨.endCheckpoint, 0⟩, .flushLog]).map
      (fun d => (validPrefix d, lastCompletedCheckpoint d))
    = some ([⟨.commit, 0⟩, ⟨.endCheckpoint, 0⟩], some 1) := rfl

/-- F, positive: no valid meta copy and no retained log —
the initial state is the degenerate case. -/
example : openFails initialDurable = true := rfl

/-- F, negative (rung 2): both meta copies invalid but
the log present — and with no EndCheckpoint in it, the
§4.1 case that is recoverable by the empty-snapshot scan,
not a failure. -/
example : (drunFrom initialDurable
    [.appendRec ⟨.commit, 0⟩, .flushLog]).map openFails
    = some false := rfl

/-! ### The lagging-meta probe (plan §5.3 (iii))

Attempt P2 with "last completed checkpoint" read as *the
checkpoint the meta page names*. The probe execution: a
Commit and an EndCheckpoint are flushed and named by
generation 1; a second Commit and EndCheckpoint are
flushed (durable — the checkpoint *completed*), the
generation-2 publish naming it is begun, and the crash
tears that publish. The meta therefore still names the
first EndCheckpoint (flattened index 1), while the last
completed checkpoint of the valid prefix is the second
(index 3), and the checkpoint cuts differ by a whole
committed transaction: the second Commit (index 2) is at
or before the last completed checkpoint yet after the
named one. Recovery re-adopts the newer EndCheckpoint in
its analysis scan (§2), so the recovered content includes
that transaction — the named reading of the headline is
falsified, and §4.1's prefix reading is the one stated
above. All artefacts are kernel-computed. -/

/-- The probe's durable execution. -/
def probeLabels : List DLabel :=
  [.appendRec ⟨.commit, 0⟩, .appendRec ⟨.endCheckpoint, 0⟩,
   .flushLog,
   .publishMeta ⟨1, some 1⟩, .endPublish,
   .appendRec ⟨.commit, 0⟩, .appendRec ⟨.endCheckpoint, 0⟩,
   .flushLog,
   .publishMeta ⟨2, some 3⟩, .crash .torn []]

/-- The §4.1 reading: the last completed checkpoint is
the second EndCheckpoint, at flattened index 3. -/
example : (drunFrom initialDurable probeLabels).map
    lastCompletedCheckpoint = some (some 3) := rfl

/-- The named reading: the surviving meta still names
the first EndCheckpoint, at index 1. -/
example : (drunFrom initialDurable probeLabels).map
    namedCheckpoint = some (some 1) := rfl

/-- The two readings differ on this state — the pinned
counterexample to the named reading. -/
example : (drunFrom initialDurable probeLabels).map
    (fun d => decide
      (namedCheckpoint d ≠ lastCompletedCheckpoint d))
    = some true := rfl

/-- The cuts differ by one committed transaction: two
commits are at or before the last completed checkpoint,
only one at or before the named one. -/
example : (drunFrom initialDurable probeLabels).map
    (fun d => (checkpointCut (validPrefix d),
      commitCountUpTo (validPrefix d) 1))
    = some (2, 1) := rfl

/-- And `open` does not fail on the probe state (rung 1:
generation 1 is intact) — the headline applies to it. -/
example : (drunFrom initialDurable probeLabels).map
    openFails = some false := rfl

end P2
