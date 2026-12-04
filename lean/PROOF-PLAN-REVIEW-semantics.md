# PROOF-PLAN review — semantics side

Reviewer brief: attack `PROOF-PLAN.md`'s fidelity to what
JomoDB_Zeta actually does, against `design-mvcc/` and the
implementation. Findings are numbered; "required change" means
the plan must not proceed to Stage 0/3/4 statements until it is
applied.

## Verdict summary

| Plan section | Verdict |
|---|---|
| §1 premises | sound |
| §2 ground truth | sound-with-fixes (F3, F4 summaries) |
| §3.1 model | sound-with-fixes (F4) |
| §3.2 visibility function | **unsound as written** (F3 — one case, local fix) |
| §3.3 graph + Theorem P1 | **unsound** (F1, F2) |
| §3.4 bounds | sound |
| §4.1 P2-det statement | **unsound as stated** (F7) |
| §4.2 probability analysis | sound-with-fixes (F8 — conclusion stands, argument incomplete) |
| §4.3 meaning of recovery | **unsound** (inherits F7) |
| §5 strategy / boundary | sound |
| §6.1 lemma list | **unsound at item 6** (inherits F1); item 4 sound-with-fixes (F4) |
| §6.2 lemma list | sound-with-fixes (F7, F8) |
| §7 open decisions | sound-with-fixes (OD-P4's framing is falsified by F1) |

---

## Attack 1 — the P1 model

### F1 (critical). Theorem P1.1 is false for this design: the interposition cycle contains no dangerous structure

The plan's §3.3 ReadSkew paragraph exhibits the execution —
T reads `k = 10` from its snapshot, Tj commits `k = 100`, T
supersedes the 100 with a value derived from the 10 — and
classifies it as a dangerous structure. By the plan's own
definitions it is not one, and the cycle it forms is a
counterexample to Theorem P1.1 ("every cycle contains a
dangerous structure").

Concrete execution (all steps legal in the §3.1 model; it is
design 01 §2's own example, `design-mvcc/01-mvcc-2pl.md`
§2, "if `T` read `k = 10`, another transaction then committed
`k = 100`, and `T` writes the `11` it derived from its
snapshot, `11` becomes the newest version"):

- T0 writes k=10, commits (csn 1).
- T1 begins, S(T1)=1. T1 gets k → 10.
- T2 begins, S(T2)=1. T2 puts k=100, commits (csn 2).
- T1 puts k=11 (lock free; supersedes head v100), commits (csn 3).

Edges in the committed projection: `wr` T0→T1; `rw` T1→T2
(T1 read v10, T2 created the next version); `ww` T2→T1
(T1's version succeeds T2's). The cycle T1 →rw T2 →ww T1 is
non-serializable (rw forces T1 before T2, ww forces T2 before
T1) and contains **exactly one rw edge**. A dangerous
structure needs two consecutive rw edges. The first committer
in the cycle is T2; its incoming edge is rw, but the edge into
the middle vertex is ww, so §6.1.6's case split lands in its
second case — which claims a contradiction. That contradiction
is the Fekete argument, and it rests on first-committer-wins:
in real SI, T1's write to k aborts because T2 committed a
newer version of k after T1's snapshot. Zeta **rejects**
first-writer-wins (01 §2 and §6, OD-5; restated in the plan's
own §2), so the contradiction does not exist and the cycle
stands. The plan kept SI's theorem while dropping the SI rule
that makes it true.

This also falsifies OD-P4's framing (§7): "if Ryo wants
'read skew' to mean only A5A, the exception list shrinks to
write skew alone." It does not. The interposition cycle is a
third, independent exception — Berenson's lost-update (P4)
shape, which SI excludes by FCW and this design deliberately
admits (01 §2 presents it as a weakening distinct from write
skew; the anomaly table at 01 line 864 listing only write
skew is, on this point, incomplete relative to §2's own text,
and the plan must not inherit the omission).

**Required changes.**
1. Add the third anomaly shape to §3.3: a cycle whose unique
   rw edge `Ti →rw Tj` is closed by a `ww` edge/path back
   (the interposition / lost-update shape), with the execution
   above pinned as its exhibit.
2. Restate Theorem P1: every cycle contains a dangerous
   structure **or** an interposition cycle — and re-derive
   whether that disjunction is actually complete for
   snapshot-reads + strict-2PL-on-latest without FCW (Stage 0
   must re-run the cycle argument from scratch; §6.1.6 item 6
   as sketched proves the SI statement, not this one).
3. §3.3's ReadSkew definition ("any dangerous structure not
   of the write-skew shape") must be rewritten: the
   interposition shape is not a dangerous structure at all.

### F2. The dangerous-structure definition excludes the canonical write-skew 2-cycle

§3.3 defines the dangerous structure with `Tc ≠ Ta`, then two
paragraphs later cites "the canonical 2-transaction form is
the 2-cycle `T1 →rw T2 →rw T1`" as a WriteSkew instance. In
that 2-cycle, taking Tc = first committer forces Ta = Tc, so
by the plan's own definition the canonical example is not a
dangerous structure and P1.1 fails on it too. **Required
change:** drop `Tc ≠ Ta` (the degenerate Ta = Tc reading is
the standard one) or add the 2-cycle as an explicit case.

### F3. §3.2's visibility function gets the self-delete case wrong

Plan §3.2 (and the §2 summary): walk newest-first, *skip*
versions whose creator is active/aborted/committed after S;
apply the deleter test to versions that pass the creator
test. The implementation evaluates the self-deleter test
**before** the creator test, per version
(`src/tx/version_store.cpp` `walk_segment`, lines 70–94, with
a comment spelling out why): if the head version's deleter is
the reader itself, the answer is *absent* and the walk stops
**even when the head's creator is invisible to the reader's
snapshot** — exactly the interposed head (T deleted k after
Tj's post-snapshot commit created its head; T's subsequent
get must not fall back to the older version T's snapshot can
see). The plan's function, read literally, skips that head on
the creator test and returns the older visible version — a
read-your-writes violation the implementation does not have.
Design 01 §5.1's exception sentence ("if the deleter is `T`
itself … the walk also stops — `T` deleted the key, so for
`T` the key is absent") is the design-side statement of the
same rule. (The committed-deleter case needs no hoisting: a
deleter committed at csn ≤ S marked a head whose creator
committed even earlier, so the creator test cannot skip it
first. Only the self case is load-bearing.) **Required
change:** §3.2 must state the per-version order as: (1)
`deleter == self` → absent, stop; (2) creator test — skip on
failure; (3) deleter test — reject → absent, stop; pass →
visible. §2's summary must be reworded to match.

### F4. `dropOutcome` does not mirror the rule it cites; one impl abort path breaks the model's atomic-erasure picture

Plan §3.1 licenses `dropOutcome` only for *committed*
outcomes under the horizon, while claiming to mirror "§4.3
rule 3 + `05` §4 including the vacuum deferral". The real
rule has two arms (`src/core/db_inner.cpp`
`drop_status_outcomes_below`, lines 1064–1105; design 01
§4.3 rule 3): committed outcomes drop on `csn ≤ horizon`
alone; **aborted** outcomes drop only when the ID was in the
round-start aborted set, the vacuum collection pass ran
complete, and any batch-release deferral for the ID has
drained past the oldest active op ticket. The aborted arm
exists because of an abort path the model's `abort` step
does not contemplate: commit phase 1's I/O failure publishes
`aborted` **without** runtime undo (db_inner.cpp comment at
the drop site; cf. the Tx port's commit flow), so the
implementation has reachable states where an aborted outcome
coexists with live cells/batch records still naming the
transaction — states the model cannot represent, since its
abort erases versions and marks atomically.

This is not a P1 soundness hole — in those states readers
still get the model's answers (aborted creator → skip,
aborted deleter → version stands) — but it is a
correspondence gap the plan currently papers over with the
word "mirroring". **Required changes:** either (a) add the
aborted arm to `dropOutcome` with its three side conditions
(in the model the collection side conditions are vacuous
*only after* the correspondence argument is written down), or
(b) scope `dropOutcome` to committed outcomes explicitly and
add a Correspondence.md obligation: model abort =
impl undo-then-publish *and* publish-without-undo-then-vacuum
retirement, observational equivalence argued per reader
answer. §6.1.4's horizon lemma must be restated to cover
whichever is chosen.

### F5 (minor). rw-edge definition is ambiguous for absent observations

§3.3: Ti →rw Tj when "the version Ti observed was not
created by Tj, while Tj created the next version of k after
the one Ti observed". When Ti's get/scan observed *absent*
because the head was a tombstone (deleter committed ≤ S(Ti)),
"the version Ti observed" has no referent in the text; the
edge must be defined against the deleted head version (Tj's
new version succeeds it). One sentence fixes it; Stage 0's
executable probes will trip over it if left ambiguous.

### What survives Attack 1

S(T) := commitSeq at begin, publication as linearization
point, waiting-lock model, and the victim criteria (fewest
Update records, fewest locks, largest TxId — 02 §5, lines
255–261) are faithful. "Phantom-free" (§2) is the design's
own word for the read behaviour (01 §2) and the plan's graph
treatment via predicate rw edges is the right one; the word
just must not be read as "scans generate no antidependency
edges", which §3.3 correctly avoids claiming. §3.4's
bound-free reading of the graph theorem is fine — but note
the theorem it frees from bounds is, per F1, not yet the
right theorem.

---

## Attack 2 — the rung-3 unreachability claim (§4.2)

**Verdict: the conclusion stands; the argument as written
does not yet prove it.** I tried to construct the
counterexample executions; each fails for a specific reason
the plan should be citing but mostly doesn't:

- *Torn publish of checkpoint N+1, then N+1 truncates past
  E_N.* Impossible: truncation is step 6, publish is step 5
  and returns failure before any unlink (`src/wal/
  checkpoint.cpp`: `if (!published) return fail(...)` precedes
  `truncate_below`). The surviving copy names E_N, and E_N's
  segment survives because every truncation bound satisfies
  T ≤ B ≤ E of its own checkpoint (03 §5.1).
- *Two crashes, the first leaving one copy invalid and
  unrepaired.* The next publish always targets the
  non-current copy (`MetaPage` other-copy rule), i.e. it
  *repairs* the invalid copy before any truncation it
  licenses; the sole valid copy is never the write target
  while it is sole. A second crash during that publish lands
  back in rung 1.
- *Crash during the §6.5 rung-2 republish (both copies are
  rewritten).* The writes are sequential (fresh generation-1
  copies, 03 §6.5 rung 2); a crash mid-sequence leaves at
  worst both-invalid + WAL intact, which is rung 2 again —
  the republish truncates nothing, so it is idempotent.
- *Crash during truncation itself.* The naming meta is
  already fsynced; `truncate_below` deletes whole segments
  with end ≤ min(bound, flushedLsn), never the current
  segment (`src/wal/log_manager.cpp` `truncate_below`), so
  the named EndCheckpoint (≥ B ≥ bound) is never in a deleted
  segment.

**Required fixes to the argument (F8).**

1. §4.2 argues a single crash over an implicitly pristine
   execution. The claim the proof needs is an **inductive
   invariant over all steps including open/recovery**: at
   every durable state, (i) at least one meta copy is valid,
   (ii) the copy open loaded from is never the next publish
   target, (iii) the retained log contains the EndCheckpoint
   of the last checkpoint that truncated (hence of the last
   completed checkpoint the meta can name). §6.2 item 2 must
   state it in this form; as written ("a copy is overwritten
   only when the other holds the previous generation") it
   omits (ii)/(iii) and the cross-restart induction.
2. §6.2 item 2's "only after the meta naming the new log
   start is durable" is literally inaccurate: step 5
   publishes the **predicted** start (`log_start_for_bound`),
   and `truncate_below` re-walks with the flushed watermark
   at *its* time, which concurrent commits can have advanced
   — the actual start can be one segment further than the
   published one. Benign (the walk is still clipped by the
   bound, and analysis starts at `max(reader.firstLsn,
   meta.logStartLsn)`), but the invariant the proof must
   carry is "named start ≤ actual first retained segment,
   and no record ≥ bound is ever deleted", not equality of
   the named and actual starts.
3. §6.2 item 9 / §4.1's F must incorporate 03 §6.5 rung 2's
   worst case: *no* EndCheckpoint in the retained log is
   **still recoverable** (empty-snapshot scan) — it implies
   no truncation ever advanced past segment 1, so the full
   history is present. F's "no EndCheckpoint recoverable"
   disjunct is therefore only reachable in conjunction with
   missing segments; the iff in §6.2.9 must be stated that
   way, or the (⇐) direction has a hole.
4. In F, "a segment at or above the log start" is undefined
   in the both-copies-invalid branch (there is no meta to
   name a log start); read it as "at or above the first
   present segment".

With those fixes, Option A's "probability 1 within the
model" is honest, and Option C's window enumeration inherits
them. No change to the recommendation (A + C) is needed.

---

## Attack 3 — where the plan proves the wrong thing, or refuses the right one

### F7 (critical). Theorem P2-det's equality is false: recovery returns the prefix-end state, not the checkpoint state

§4.1 states the recovered content **equals**
`committedStateUpTo(lastCompletedCheckpoint d)`, defined over
transactions whose Commit records lie in the valid prefix
*up to E*. Recovery does no such thing: ARIES redo repeats
all history in the prefix and undo removes only losers
(design 04; the plan's own §4.3 says so), so any transaction
that commits after E with records in the prefix is reflected
in the recovered content — and if it overwrote a key that the
checkpoint state held, the recovered content differs from
`committedStateUpTo(E)` on that key. This is the common case,
not an edge case: any commit between the last EndCheckpoint
and the crash falsifies the stated equality. §4.3 calls the
prefix-end statement a "strengthening" of the checkpoint
form; it is not a strengthening, it is a *different*
statement, and the checkpoint form as an equality is simply
false.

**Required changes.**
1. Make the prefix-end fold the headline equality in §4.1
   (`recover(d) = fold of the full validPrefix`), i.e. swap
   the roles of §4.1 and §4.3's corollary.
2. Derive the commissioned guarantee as the corollary it
   actually is: every transaction committed at or before E is
   reflected in the recovered state, unless superseded by a
   later transaction also committed in the prefix — "no
   checkpoint-committed work is lost", not "the state equals
   the checkpoint state".
3. §6.2 item 7's target statement must be updated to match;
   item 10's corollary ("F unreachable") is unaffected.

### F9 (minor). §4.1's `committedStateUpTo` is ambiguous independently of F7

"Replaying … the transactions whose Commit records are in
`validPrefix` up to the checkpoint at `E`" mixes a
record-position cutoff (LSN ≤ E) with a commit-set cutoff;
the two differ for transactions in E's ATT whose Commit
records land after E. The F7 restatement (prefix-end fold,
losers = no Commit in the prefix) removes the ambiguity —
adopt it as the single definition.

### What survives Attack 3

The §5.2 proven/unproven boundary is honest and matches the
original port's residual; the falsification protocol (§5.3)
is the right discipline — and F1/F7 are exactly the kind of
finding it exists to catch, one stage earlier than the
original port caught its analogues. §5.3 probe (ii)
(lagging-meta) is well-aimed. The pure-codec tie list (§5.1
item 2) is correctly scoped.

---

## Consolidated required changes to the plan

1. **F1**: add the interposition (lost-update) anomaly shape;
   restate Theorem P1; redo §6.1.6's cycle argument without
   the FCW step. Rewrite §3.3's ReadSkew and OD-P4.
2. **F2**: drop `Tc ≠ Ta` from the dangerous-structure
   definition (or case-split the 2-cycle).
3. **F3**: fix §3.2's evaluation order (self-deleter before
   creator test), citing `version_store.cpp` walk_segment
   and 01 §5.1's exception sentence; reword §2's summary.
4. **F4**: `dropOutcome` — add the aborted arm with its side
   conditions, or scope it to committed outcomes and add the
   publish-without-undo correspondence obligation.
5. **F5**: define the rw edge for tombstone-absent
   observations.
6. **F7/F9**: restate P2-det as the prefix-end fold equality;
   demote the checkpoint form to the no-loss corollary;
   update §6.2 item 7.
7. **F8**: state the meta/truncation invariant inductively
   (valid copy + non-target + retained-End), fix the
   predicted-vs-actual log-start invariant, and fold 03
   §6.5's no-EndCheckpoint worst case into F / §6.2.9.

Until 1, 3, and 6 land, the plan's two headline theorems are
not the theorems of this system: P1 omits the anomaly the
design most deliberately admits after write skew, and P2-det
equates recovery with a state recovery never produces.
