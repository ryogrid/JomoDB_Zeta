# Correspondence inventory — model ↔ implementation

Stage 5, item S5.2 (PROOF-PLAN.md §5.1 item 3, §5.2;
TODO-PROOF.md S5.2). This document is the **argued tier** of
the proven/unproven boundary: the per-operation argument
that the implementation's executions follow the proof
model's steps. It is not a proof, and nothing in it upgrades
an argued claim to a checked one. A full IO refinement was
explicitly **not** part of the scope (plan §5.1): the
implementation's operations are `IO` actions, several of
them `partial def`s over latch-coupled state, and no
execution/refinement relation for them exists in the tree.

## How to read this inventory

- **Model side.** The runtime state machine of
  `Proofs/Model.lean` (labels `Label`, step function
  `nextState`, visibility `readKey` / `scanResult` over
  `visibleVersion`), the durable state machines of
  `Proofs/Durable.lean` (labels `DLabel`, step function
  `dnext`) and `Proofs/DurableInv.lean` (labels `WLabel`,
  step function `wnext`), and the recovery-pass model
  functions of `Proofs/Analysis.lean`, `Proofs/RedoCompose.lean`,
  `Proofs/RedoHistory.lean`, `Proofs/Undo.lean`.
- **Implementation side.** The Lean port in `lean/JomoDB/`,
  used as the implementation witness. The port is itself a
  transcription of the C++23 implementation; the C++↔Lean
  correspondence is `PORTING.md`'s subject, not this plan's
  (plan §5.2, "Not claimed"). Where a port function names
  its C++ counterpart (`DbInner::publish_committed`, …),
  that name is quoted. Design citations (`01` §4.3, `03`
  §5.1, `06` §5.3, …) are to the `design-mvcc/` documents,
  cited exactly as the proof files and the port's own
  comments cite them.
- **Status column.** One of:
  - **Tied** — a machine-checked lemma in `Proofs/` connects
    the model's function to the implementation's own code
    (the pure ties of §2).
  - **Argued** — the correspondence is argued here, in
    writing, from the code path and the design section.
    Empirical support, where cited, is the ported test
    suite (full suite green at 1,477,523 counted checks,
    0 failures — `TODO-impl.md`): evidence, not proof
    (plan §5.1 item 3).
  - **Assumed** — a premise of the whole effort (plan §1,
    §5.1 item 4): mutex/latch atomicity, page write-back
    landed-or-absent, counters never overflow. Stated once,
    used by no model-internal proof.
  - **Gap** — the correspondence does not hold exactly, or
    a piece of it is not discharged anywhere. All gaps are
    collected in §6; none is hidden in a table row.

The two platform assumptions of plan §5.1 item 4 apply to
every row below and are not repeated per row: a held
mutex/latch critical section is one model step, and page
write-back is landed-or-absent (the F-11 decision recorded
in `Proofs/Durable.lean`'s header).

---

## 1. Runtime steps (`Proofs/Model.lean`, `Label`)

Model definitions are in `Proofs/Model.lean` (`Label` at
line 531, `nextState` at line 586) unless noted otherwise.

| Model step | Implementation (Lean port) | Correspondence claim | Status |
|---|---|---|---|
| `begin T` — `S(T) := commitSeq`, `T` registered active; requires `T` fresh (nonzero, never begun, `< 1000` active) | `DbInner.beginSnapshot` (`JomoDB/Db.lean`) called from `Tx.begin` (`JomoDB/Tx.lean`); design `01` §4 | Snapshot assignment is the current commit sequence, taken atomically with registering `T` active — one `modifyGet` under the status lock, exactly the model's atomic step (the port's comment names the dirty-read hazard of a get/set pair) | Argued |
| `get T k v` — label carries `v = readKey s T k` (visibility at `S(T)` overlaid with `T`'s staged writes) | `Tx.get` (`JomoDB/Tx.lean`) → `VersionStore.get` / `VersionStore.resolve` (`JomoDB/VersionStore.lean`); `Tx.get` consults the transaction's staged entries before the walk | The walk computes the model's visibility function: `committedBy` is §3.2's creator test (unknown = committed at 0; committed iff csn ≤ snapshot; active/aborted never), and `walkSegment`'s three outcomes (`visible` / `absent` / `undecided`, `WalkOutcome`) are the walk's stop rules, incl. the hoisted self-deleter case (self-delete tested before the creator test, `01` §5.1). Model-internal equivalence of the function forms is machine-checked (`Proofs/Visibility.lean`: `visibleVersion_eq_walkV`, `contentAt_eq_stateAt`); the walk code itself is IO and is not tied | Argued |
| `scan T lo hi result` — label carries `result = scanResult s T lo hi` | `Tx.scanRange` (`JomoDB/Tx.lean`) → `VersionStore.scanRange` / `scanFirstVisible`, with the staged overlay applied by `Tx.overlayStagedEntries` (design `07` §7.2) | Range read is the per-key visibility function over `[lo, hi)` overlaid with staged writes — the same walk, driven by the scan cursor | Argued |
| `stage T k v` — logical effect of `put`; requires `T` holds `k`'s lock | `Tx.put` → `Tx.stagePut` (`JomoDB/Tx.lean`); deferred forms spill via `Tx.ensureSpillFile` / `spillAppendPut` | Staging records the write's logical effect; resident, spill-staged and contagion-deferred forms are one model step (the model collapses them, plan §3.1). Publication behaviour is identical across forms | Argued |
| `stageDelete T k` — logical effect of `delete_` | `Tx.delete_` → `Tx.stageDelete` (`JomoDB/Tx.lean`) | As `stage`, for the delete mark | Argued |
| `stage` (streaming collapse) — `stream_put` is `stage`, stream reads are `get`/`scan` (OD-P3) | `Tx.streamPut` / `PutStream.write` / `PutStream.finish`, `Tx.streamGet`, `Tx.streamScanRange` (`JomoDB/Stream.lean`); design `08` | A streamed write is staged via `Stream.stageStreamed` and published by the same apply/commit path; chain assembly is a storage detail below the model's abstraction. The open-time FCW check of design `09` is the `applyWrite` guard at stream open (§1, `applyWrite` row) | Argued |
| `acquire T k` — granted if free or already `T`'s, else `T` waits on `k` | `LockManager.acquire` (`JomoDB/LockManager.lean`) via `Tx.acquireLock` (`JomoDB/Tx.lean`); design `02` | Requests WAIT (the no-wait rule is retired, design `02`): grant, or the transaction blocks in the manager's wait loop — the model's `waiting` entry. Re-acquisition by the holder is a no-op grant in both | Argued |
| `applyWrite T k` — version created / deleter mark set under the lock, subject to the FCW guard (design `09`) | `Tx.applyPut` / `Tx.applyDelete` (`JomoDB/Tx.lean`), guard `Tx.checkWriteConflict`; deferred entries applied by `Tx.applyDeferredEntries` (commit phase 1) | The version is created when the write is applied, always while `T` holds the lock: immediately for resident entries, at commit for deferred ones — the model collapses both moments. `checkWriteConflict` is the FCW test verbatim: fail iff the head's creator (and, for a put, its deleter) is another transaction committed with csn `> S(T)`; on failure there is no `applyWrite` step — the caller aborts the transaction (`Error.TxAborted`) | Argued |
| `commit T` — atomic: `commitSeq += 1`, `status T := committed`, locks released | `Tx.commit` (`JomoDB/Tx.lean`): apply deferred entries, append the Commit record, `LogManager.flushUpTo` past it, then `DbInner.publishCommitted` (`JomoDB/Db.lean`), End record off the critical path; design `01` §4.3 rule 1, `03` §2.4 | Publication is the single instant versions become visible: csn allocation and the `committed@csn` status write are one `modifyGet` under the status lock, after the WAL flush — the model's atomic `commit` step, with the flush being P2's concern (plan §3.1). The two failure paths (Commit-append / flush failure) publish **nothing** and let the WAL decide at recovery — they are not a third outcome in the model, they are the durable side's `crash`-free analogue of an undecided commit, and recovery's loser/winner split (Commit record present or not) is exactly the model's | Argued |
| `abort T` — `status T := aborted`, created versions removed, deleter marks cleared, locks released (atomic collapse of ARIES undo) | `Tx.rollback` → `Tx.abortTransaction` / `abortTransactionImpl` (`JomoDB/Tx.lean`): Abort record, write set undone in reverse order (CLR logging via the entry finish path, split closures as dummy CLRs — `Tx.appendDummyClr`), End record, `DbInner.publishAborted` **after** the undo, locks last; design `06` §3, `04` §6.2, `01` §4.3 rule 2 | The undo-then-publish path is observationally the model's atomic abort: an aborted creator/deleter is invisible to every reader (§3.2), so the intermediate states (Abort durable, undo in flight) answer every `get`/`scan` exactly as the pre-abort state does, and the final state answers as the post-abort state. The second implementation path — publish-aborted-**without**-undo — is obligation (a), §5.1 below | Argued |
| `timeoutAbort T` — a waiting `T`'s wait times out; it aborts | `LockManager.acquire` returns `.timeout` (`LockResult`); `Tx.lockFailureError` maps it to `Error.TxAborted` and the caller runs the abort procedure; design `02` | A timed-out waiter takes the abort path and no other step — the model's step | Argued |
| `deadlockAbort T` — `T` is in a waits-for cycle and is the victim by the `02` criteria | `LockManager.runDetection` / `detectDeadlocks` (`findCycle`, `pickVictim`, `reverifyCycle`, `flagVictim` in `JomoDB/LockManager.lean`), driven periodically from `DbInner` (`JomoDB/Db.lean`, the detector call in the scheduler wiring); the flagged victim's wait returns `.deadlockVictim` | The detector finds a waits-for cycle over the same relation the model checks (holder/waiter lists) and flags one victim by the `02` criteria (plan §3.1: fewest update records, then fewest locks, then largest TxId); the victim then takes the abort path. Detector fairness/liveness is not claimed (plan §5.2) | Argued |
| `dropOutcome T` — `status T` forgotten to `unknown`, two arms (plan §3.1, design `01` §4.3 rule 3) | `DbInner.dropStatusOutcomesBelow` (`JomoDB/Db.lean`), called at a vacuum round's end (`JomoDB/Vacuum.lean`); horizon is `DbInner.oldestActiveSnapshot` (design `01` §7) | Committed arm: an outcome with csn ≤ horizon drops unconditionally — every live snapshot is at or past the horizon, so `unknown` (committed at 0) is exact for every reader that can still exist; the model's horizon is the same quantity (min `S(T')` over active `T'`, or `commitSeq`). Aborted arm: drops only after a **complete** collection pass over the round-start aborted set, and only once every recorded deferral is below the oldest active op ticket — the model's three side conditions, one for one. The model's horizon lemma for both arms is machine-checked (`Proofs/Publication.lean`); that the implementation's conditions are these is argued here | Argued |
| `beginCollectionRound` — snapshot the aborted set, open a pass (bookkeeping) | A vacuum round's start (`JomoDB/Vacuum.lean`): the round state snapshots `abortedAtStart` and the horizon, read once at round start | The round-start aborted set is the model's snapshot; it feeds only the aborted arm of `dropOutcome` in both | Argued |
| `completeCollectionPass` — the pass over the round-start set ran complete (bookkeeping) | The round-end drop call passes `completePass = !cutShort && !batchAbortedLeftovers` (`JomoDB/Vacuum.lean`) | The flag is set exactly when no phase was cut short and no aborted trace was left in a retained spill batch — the model's "ran complete" | Argued |
| `recordDeferral T n` — record a batch-release deferral of `n` for aborted `T` (bookkeeping) | `DbInner.deferAbortedOutcomeDrop` (`JomoDB/Db.lean`), registered when a severing batch release names the outcome; re-checked inside `dropStatusOutcomesBelow` against `oldestActiveOpTicket` | A deferral blocks the aborted-arm drop until the operation epoch has drained past its release point — the model's `deferral < oldest active ticket` condition | Argued |
| `issueTicket n` / `retireTicket n` — op ticket becomes active / retires (bookkeeping) | Operation tickets taken via `withOpTicket` (e.g. `VersionStore.resolve` holds one across its batch streaming, `01` §5.2); `DbInner.oldestActiveOpTicket` reads the oldest live one | Tickets pin in-flight reads so the aborted-arm drop and the deferred chain frees (§5.3) can name their drain point; the model carries them only as the drop's side condition | Argued |

---

## 2. Durable steps (`Proofs/Durable.lean`, `DLabel`; `Proofs/DurableInv.lean`, `WLabel`)

The S0.6 labels are `Durable.dnext`'s (`Proofs/Durable.lean`
line 331). The S4.1 extension (`WLabel`,
`Proofs/DurableInv.lean` line 231) lifts the S0.6 writer
steps and adds checkpoint completion, truncation, and the
open ladder; rows that only restate an S0.6 row in global
LSNs are marked as such.

| Model step | Implementation (Lean port) | Correspondence claim | Status |
|---|---|---|---|
| `appendRec r` — record appended to the volatile tail | `DbInner.appendLogRecord` (`JomoDB/Db.lean`): encode, `LogManager.append`, and the in-memory ATT transition under the append mutex (design `03` §4.1) | Every runtime record reaches the log through this one funnel, in execution order; the record's bytes are the shipped codec's (tied, §3) | Argued |
| `flushLog` — every pending record becomes durable | `LogManager.flushUpTo` (`JomoDB/LogManager.lean`): fsync up to the target LSN, advancing the flushed watermark (`flushedLsn`) | The durable stream is exactly the appended stream up to the flushed frontier — the model's `pending`/`segs` split at the same frontier | Argued |
| `rotateSeg` — close the current segment, open a new one (a flush point) | `LogManager.rollSegmentLocked` (`JomoDB/LogManager.lean`): sealed segments are synced before they are closed at rollover | Segment boundaries are flush points and records never straddle segments (padding instead) — the model's segment list is the file sequence | Argued |
| `writeBack p stamp` — begin writing page `p` back; guard: the log is already flushed past `stamp` (the WAL rule) | `BufferPool.writeBackFrame` (`JomoDB/BufferPool.lean`): the WAL hook flushes the WAL up to the page's pageLSN before the positioned write (design `04` §5) | The model's guard is the implementation's hook: no page is written before the log that describes it is durable. The write's *resolution* (landed vs absent) is the `crash` row's business | Argued |
| `landWriteBack p` — an in-flight write-back completes without a crash | Completion of `BufferPool.writeBackFrame` (checksum sealed, dirty cleared) | The durable page becomes the written image with its stamp — the model's `.stable stamp` state | Argued |
| `publishMeta m` — begin publishing meta `m` to the non-current copy (generation = current + 1) | `DbInner.writeMetaLocked`, reached via `publishCheckpointMeta`, `republishMeta`, `swapRootPageId` (`JomoDB/Db.lean`): alternate copy, next generation, fsync before return (design `03` §6.1, §6.3) | Publishes go to the copy the last open did **not** load from, at generation + 1, and are durable when the call returns — S4.1's F8 component (ii) is this discipline, machine-checked about the model (`Proofs/DurableInv.lean`) | Argued |
| `endPublish` — an in-flight publish completes without a crash | Return of the fsync inside `writeMetaLocked` | As `landWriteBack`, for the meta copy: the published copy becomes selectable | Argued |
| `crash metaRes pageRes` — volatile tail lost; in-flight writes resolve as the label says | Process crash (no implementation function — the environment's step) | The resolutions are the model's only nondeterminism on the durable side: a meta publish resolves intact or torn (the A/B selection makes torn survivable, design `03` §6.1); a page write-back resolves landed or absent — **assumed**, not architectural (a single 4 KiB `pwrite` is not atomic; F-11, `Proofs/Durable.lean` header, and gap G6 in §6) | Assumed |
| `lift l` (WLabel) — an S0.6 writer step carried into the extended model | The S0.6 rows above | The extension inherits S4.1 behaviour by construction (`wnext` is defined through `dnext` for liftable labels) — model-internal, machine-checked | Tied |
| `writeBack p stamp` (WLabel) — as the S0.6 row, with the WAL rule against the global frontier `deleted + flushedUpto` | `BufferPool.writeBackFrame` (as above) | The global restatement is the same rule after truncation has shifted indices; S0.6's local form is not preserved by truncation, the global form is (`Proofs/DurableInv.lean` header) | Argued |
| `endCkpt bound` (WLabel) — a checkpoint completes: EndCheckpoint appended and the whole tail flushed, carrying its truncation bound | `Checkpoint.runCheckpoint` steps 1–4 (`JomoDB/Checkpoint.lean`): Begin appended and flushed (its LSN is `B`), ATT/DPT snapshotted, snapshot pages flushed, End appended via `appendEndCheckpoint` and flushed — the checkpoint is complete exactly when the End record is durable | The model's single step collapses the protocol's four steps; the collapse is sound for the durable facts F8 states (End durable ⟹ snapshot durable ⟹ bound licensed), because the intermediate states differ only in volatile bookkeeping. The snapshot *payload* the step publishes is machine-checked separately (`Proofs/SnapshotModel.lean`, and gap G2 in §6) | Argued |
| `publish m role` (WLabel) — a meta publish; `role = some (T, E)` marks the truncation-licensing publish | `DbInner.publishCheckpointMeta` (`JomoDB/Db.lean`) — checkpoint step 5 (`JomoDB/Checkpoint.lean`): names the completed checkpoint `E`, the redo start, and the log start the truncation is about to produce, fsynced before returning | The licensing publish is the ordinary publish with the checkpoint's fields; its fsync is what licenses the unlinks that follow — the model's `role` is exactly this distinction | Argued |
| `truncate` (WLabel) — delete the leading segments wholly below the named bound, never the current segment | `LogManager.truncateBelow` (`JomoDB/LogManager.lean`) — checkpoint step 6: unlinks sealed segments entirely below `min bound flushedLsn`, then syncs the parent directory | Segment-granular, never the current segment, clipped to the flushed frontier, and only after the naming publish is durable — the model's step and F8 (iii) retention. The bound's *value* is §4's checkpoint row | Argued |
| `openRung1` (WLabel) — open, rung 1: load from the selected copy | `Open.openExisting` (`JomoDB/Open.lean`): read both copies, `selectMetaPage`, proceed with the winner | Rung 1 of the §6.5 ladder (design `03` §6.5): one torn copy is costless — the other serves. Selection itself is tied (§3) | Argued |
| `openRung2` (WLabel) — both copies invalid, log present: reconstruction begins (a read; no durable change) | `Open.openExisting`'s ladder branch: `Recovery.findLastEndCheckpoint` over the retained segments; failure (`Error.Corrupt`) iff the log holds no EndCheckpoint and no segment stands | Rung 2 reconstructs the restart state from the retained log's last EndCheckpoint; the no-EndCheckpoint sub-case is the empty-snapshot scan, **not** a failure — the characterisation is machine-checked about the model ladder (`Proofs/FailureChar.lean`: `ladderSucceeds_iff`, open fails iff event F) | Argued |
| `republishRung2` (WLabel) — fresh generation-1 copies in both slots, naming the retained log's last EndCheckpoint (atomic in the model) | The recovery-end checkpoint's publish (one copy) followed by `DbInner.republishMeta` (the other copy, same content) in `Open.openExisting` | The implementation performs the republish **sequentially**; the model's atomic step abstracts that a crash during it lands back in rung 2 (the log is untouched and still reconstructible), so no observable state is skipped. Argued here and in `Proofs/DurableInv.lean`'s header — see also gap G7 | Argued |

---

## 3. Machine-checked pure ties

These are the only model↔implementation connections that
are **proved**, not argued (plan §5.1 item 2). Each is a
lemma about the implementation's own pure functions.

| Tie | What is proved | Where |
|---|---|---|
| Log record codec | `decodeLogRecord ∘ encodeLogRecord = id` on well-formed records, plus the framing/prefix lemma (a stream whose first record is an encoding decodes to exactly that record) | `Proofs/LogRecordTie.lean` (S1.3) |
| Meta page codec + selection | `decodeMetaPage (encodeMetaPage m) = .ok m`; the A/B selection law for `selectMetaPage` (valid copy with the higher generation wins); the tree-page seal/verify checksum law | `Proofs/MetaPageTie.lean` (S1.5) |
| CRC32C | The CRC laws the codecs' checksums rest on, incl. the standard test vector | `Proofs/Crc.lean`, `Proofs/CrcVector.lean` (Stage 1) |
| `spliceSpans` | The proof-side structural splice `spliceModel` **equals** the implementation's `JomoDB.spliceSpans` (`JomoDB/PageDiff.lean`), and the forward/backward splice and diff laws for `JomoDB.diffPageSpans` — mandatory (F-10): without it, the redo results would be about a model splice, not the shipped one | `Proofs/SpliceTie.lean` (S1.6) |
| Segmented valid prefix | The pure scanner `scanStep`, mirroring `LogReader.Scanner.next` (`JomoDB/LogManager.lean`) branch for branch and iterating the shipped decoder `JomoDB.decodeRecord?`, computes a **record prefix**: records decode from the stream bytes at their LSNs via the shipped decoder, LSNs strictly increase, and the scan is maximal under the five stop conditions (segment-end padding, verified zero padding, torn tail, CRC/decode failure, stream end) | `Proofs/ValidPrefix.lean` (S1.4) — the scanner's control-flow mirror is argued by the branch-for-branch construction; the prefix property is proved. Its agreement with the abstract prefix of §4 is gap G4 |

---

## 4. Recovery passes

The byte-level passes are proved individually, each against
its own model function (§6.2 items 4–7). The model functions
of `Proofs/Analysis.lean` / `RedoCompose.lean` /
`RedoHistory.lean` / `Undo.lean` are defined over the
implementation's own decoded record type
`JomoDB.LogRecord` (the codec-tied format of §3), mirroring
the implementation's passes; the theorems are
machine-checked about the mirrors, and the mirroring itself
is argued here, pass by pass. The headline's own recovery
route is the *semantic* route of `Proofs/P2Statement.lean`;
the relation between the two routes is gap G5.

| Pass | Model (file) | Implementation (Lean port) | Correspondence claim | Status |
|---|---|---|---|---|
| Analysis | `Analysis.analyzeFrom` / `trueTables`; per-record step `Analysis.applyRec`, seed `Analysis.adopt` (`Proofs/Analysis.lean`) | `Recovery.analyzeLog`, `Recovery.applyAnalysisRecord`, `Recovery.adoptSnapshot` (`JomoDB/Recovery.lean`); seeded from `Open.openExisting` (the named EndCheckpoint verified by direct positioned read, design `04` §8) | The model's per-record step is `applyAnalysisRecord` branch for branch (DPT first — a page-touching record inserts its page at the record's LSN if absent — then the per-type ATT rules; `txId = 0` never touches the ATT), and `adopt` is `adoptSnapshot`, incl. resolving an Aborting entry's `undoNextLsn` from the record at its last LSN. Proved about the mirror: the scan from `B` yields the true ATT/DPT at the prefix end (`scanFrom_eq_trueTables`). The driver's restart rule (a newer EndCheckpoint mid-scan restarts the scan, design `04` §4.2) is **absorbed**, not mirrored step by step — under snapshot correctness every restart lands on the same tables, by the master lemma (see gap G8) | Argued (mirror); theorems Tied about the mirror |
| Redo | `RedoCompose.redoEffect` / `redoFold` (composition law); `RedoHistory.gatedFold` (repeat history) | `Recovery.applyForward`, `Recovery.installPageImage` (`JomoDB/Recovery.lean`), driven by `Recovery.runRecovery` from `redoStartLsn`, per-page from the DPT recLSN | `redoEffect` is `applyForward`'s effect with the pageLSN gate removed; the gated fold restores the gate (`applyForward`'s pageLSN test, `installPageImage`'s identical test, the driver's per-page `lsn < recLSN` skip). Span effects go through the shipped `spliceSpans` (tied, §3). Proved about the mirrors: per-record effects compose to the prefix's semantic write effect, in off-stamp form (`RedoCompose` — the naive image equality is false, by PageImage restamping), and the gated fold equals the execution's pages exactly (`RedoHistory.redo_repeat_history`) | Argued (mirror); theorems Tied about the mirror |
| Undo | `Undo.undoWalk` / `undoChain` (`Proofs/Undo.lean`) | `Recovery.runRecovery`'s undo part: losers seeded from the ATT entry's `undoNextLsn`, stepped by `Recovery.appendUndoRecord` and the recovery undo sink (`Recovery.mkRecoveryUndoSink`), global order by descending `undoNextLsn` | The walk is the implementation's chain discipline: at a CLR the next position is the CLR's `undoNextLsn` (skipping the compensated record); at an Update / PageImage / PageRewrite / Abort record it is the record's `prevLsn`; stop at 0. The implementation interleaves losers globally, but each loser's subsequence is exactly its own chain walk — what is modelled. Proved about the mirror: the walk visits exactly the loser's uncompensated update records, in reverse order, and terminates (`chain_spec`, `undoChain_update_mem_iff`) | Argued (mirror); theorems Tied about the mirror |
| Checkpoint (protocol) | `DurableInv`'s `endCkpt` + `publish` + `truncate` steps; the bound as `Truncation.CkptBound` / `boundOf` (`Proofs/Truncation.lean`) | `Checkpoint.runCheckpoint` (`JomoDB/Checkpoint.lean`), steps 1–6 of design `03` §4.1 | The bound the implementation computes is the model's three-term bound, term for term: `bound := min redoStart B`, then `min` over the ATT snapshot's `firstLsn` — `Truncation.boundOf` (plan §2, design `03` §5.1). Publish (step 5, naming the log start the truncation is about to produce) precedes the unlinks (step 6), and the publish's fsync licenses them. That the three terms suffice is machine-checked (`Proofs/Truncation.lean`: redo, analysis and undo needs all preserved); that `CkptBound` is the projection of the writer model's checkpoint state is gap G3 | Argued |
| Truncation | `Truncation.truncate` under `TruncOk`; `DurableInv`'s `truncate` step | `LogManager.truncateBelow` (§2 row) | Whole segments only, below `min(bound, flushedLsn)`, never the current segment; what recovery reads from any need point ≥ the bound is identical before and after (`validPrefix_suffix_preserved` and companions, machine-checked about the model) | Argued |
| Meta publish | `DurableInv`'s `publish` / `endPublish`; selection `Durable.selectedMeta` | `DbInner.writeMetaLocked` / `publishCheckpointMeta` / `republishMeta`; `MetaPage.selectMetaPage` at open | Publish discipline (alternate copy, generation + 1, fsync) as in §2; selection at open is the tied codec law (§3) applied to the two copies as read | Argued; selection Tied |
| Open ladder | `DurableInv`'s `openRung1` / `openRung2` / `republishRung2`; `FailureChar.LadderSucceeds` | `Open.openExisting` (`JomoDB/Open.lean`): rung 1 via `selectMetaPage`; rung 2 via `Recovery.findLastEndCheckpoint` + reconstruction, then analysis, recovery, and the both-copies republish | The ladder's three rungs are the implementation's control flow: valid copy → load it; both invalid but log present → reconstruct from the last EndCheckpoint (or the empty-snapshot scan); otherwise `Error.Corrupt` = event F. The iff is machine-checked about the model ladder (`FailureChar.ladderSucceeds_iff`); the step-level converse carries the no-publish-in-flight condition, proved necessary by a pinned counterexample and discharged at every post-crash open point (`FailureChar.isPublishing_of_crash`) | Argued; the iff is Tied about the model |
| Recovery end | `Idempotence.CrashedRecovery` appends (§6) | `Recovery.runRecovery`'s own appends (CLRs, Abort/End records) and the recovery-end checkpoint (`RecoveryDb.takeCheckpoint` with `clean_shutdown = false`, called from `Open.openExisting`) | A recovery that crashes mid-undo leaves exactly a per-transaction prefix of its recovery append stream in the log; re-running recovery on the extended prefix yields the same content. Proved at the record level where CLRs are first-class (`Idempotence.dropout_of_crashed`, `resume_of_crashed`) and at the semantic route under the bookkeeping classification (gap G1) | Argued |

---

## 5. The three named obligations

Plan §5.2 names three soft spots that are argued, not
machine-checked. Each gets the same treatment: what the
model assumes, what the implementation does, why they
agree, and what would break the agreement.

### 5.1 (a) The publish-aborted-without-undo path

**What the model assumes.** The `abort` step is atomic:
`status T := aborted`, `T`'s created versions are removed
from their chains and its deleter marks cleared, in one
step (plan §3.1). There is no model state in which an
aborted outcome coexists with live versions naming the
transaction.

**What the implementation does.** There are two abort
paths. The ordinary path (`Tx.abortTransactionImpl`) is
undo-then-publish: Abort record, write set undone in
reverse order with CLR logging, End record, and only then
`DbInner.publishAborted` — its comment states the reason:
a reader resolving the transaction as aborted must never
meet a version the undo has not yet removed. The
**exception** is commit phase 1's I/O-failure path
(`Tx.commit`, design `07` §7.3): applying the deferred
entries failed with an I/O error *before* the Commit
record was appended, so no Commit record for the
transaction can ever reach the WAL, and the path resolves
the transaction as ABORTED for visibility by calling
`DbInner.publishAborted` **without running runtime undo**
— the versions the phase managed to apply stay physically
in their chains, with the creator resolved as aborted.
(`DbInner.publishAborted`'s own comment names this as the
one exception to undo-then-publish.) The later commit
failure paths (Commit-append / flush failure) are *not*
this path: they publish nothing, because the record may
already be durable — the WAL decides at recovery.

**Why they agree.** Per reader answer, as plan §3.1
requires. A version whose creator (or deleter) is aborted
is invisible at every snapshot: `committedBy` returns
false for `.aborted`, in both the creator and the deleter
test of `VersionStore.walkSegment` — the same §3.2
function the model reads with. So for every `get`/`scan`
the leftover cells answer exactly as the model's erased
cells do: the walk skips them (creator test fails) or
stops absent (an applying deleter mark), and no snapshot
can observe a difference between "physically present,
creator aborted" and "removed". The physical retirement
is deferred, not skipped: vacuum's collection pass
retires the aborted versions and clears the aborted
deleter marks of exactly this path, and the aborted arm
of `dropStatusOutcomesBelow` is gated on that complete
pass (plus the deferral drain) before the outcome itself
may be forgotten — the model's aborted-arm conditions are
precisely the licence for forgetting an outcome whose
versions were left in place. At recovery the two paths
are indistinguishable by construction: neither left a
Commit record, so both are losers, and recovery's undo
removes what runtime undo did not.

**What would break the agreement.** (i) Any read path
that resolves an aborted creator/deleter as visible —
e.g. a status entry lost by a non-atomic table update
reading back as `unknown` (committed at 0): the port's
`beginSnapshot` comment names this exact hazard and the
atomic `modifyGet` that excludes it. (ii) Forgetting the
aborted outcome (the `dropOutcome` aborted arm) before a
complete collection pass has physically retired the
versions and marks — after the drop the ID reads as
`unknown` = committed at 0, and the leftover versions
would become *visible*: this is why the model's deferral
and complete-pass conditions exist, and why the
implementation re-checks the deferral inside the drop
itself. (iii) A Commit record reaching the WAL on the
phase-1 path after all — the path's soundness rests on
phase 1 preceding the append, which `Tx.commit`'s
control flow fixes.

### 5.2 (b) ww predecessor agreement around aborted versions

**What the model assumes.** The dependency graph's ww
edge reads version order on **post-removal** chains:
`Tj →ww Ti` when `Tj` created a version whose immediate
predecessor in the key's version order was created by
`Ti` (plan §3.3, and its closing note: "aborted
transactions' versions are removed from chains atomically,
so ww edges are read on post-removal chains"). Aborted
transactions are not vertices of `G(E)` at all — vertices
are the committed projection.

**What the implementation does.** Aborted versions are
**left in place** (invisible) in the leaf's version
segment — and, once the in-leaf segment fills, in spill
batches — until vacuum physically retires them. A later
writer under the key lock creates its version over the
physical head, whatever its creator's outcome; the FCW
guard (`Tx.checkWriteConflict`) tests that head's creator
and deleter: an aborted (or unknown) head passes, a head
committed with csn `> S(T)` fails.

**Why they agree.** The predecessor relation the graph
uses is a relation between **committed creators** (both
endpoints must be vertices). Read the implementation's
physical chain and delete the aborted creators' versions
from it: the resulting sequence is the model's chain,
because (1) creation order is chain order in both — a
version is created only by the key-lock holder, over the
then-head, and the model's `applyWrite` pushes onto the
same head position; (2) the model's removal happens at
the abort step, the implementation's retirement later,
but removal of an element from a sequence does not change
the relative order of the survivors, and no step of
either system ever lets a new version be inserted
*between* two existing ones — new versions go on the
head. So the immediate predecessor of any committed
version, among committed creators, is the same version in
both readings, and a deleter mark set on a committed head
is the same ww edge in both. The FCW guard is what keeps
this from being merely order-theoretic: it guarantees the
head a writer succeeds — committed, aborted, or its own —
is never a version committed after the writer's snapshot
in the model's reading, and `checkWriteConflict` performs
literally that test on the physical head (an aborted head
passes in both readings; in the model the aborted head is
already gone and the test lands on the version below,
whose creator committed no later — chain csn-monotonicity,
machine-checked at S2.2 — so the guard's verdict is the
same).

**What would break the agreement.** (i) A vacuum or spill
operation that reorders, rather than merely removes,
versions of a chain — severing must preserve the committed
subsequence (the whole-batch rule for spill severing,
design `05` §4.1, exists to keep a batch's internal order
atomic). (ii) An aborted version becoming visible (the
status hazards of §5.1) — it would enter the graph as a
phantom vertex in the implementation reading while the
model has no such vertex. (iii) A writer creating a
version anywhere but at the head (e.g. a split
redistribution that rewrites history rather than moving
the standing versions) — splits move cells; they do not
re-create them, and the correspondence rests on that.

### 5.3 (c) Read-path chain stability (the deferred-free rule)

**What the model assumes.** The `get`/`scan` steps read a
resolved version's overflow chain **as one step**: the
label's observation is the visibility function applied to
the chain as it stands at the step, materialisation
included. There is no model state in which a reader holds
a chain head whose pages are being freed or reused.

**What the implementation does.** Resolution and
materialisation are split by the leaf latch.
`VersionStore.resolve` walks the in-leaf segment under
the latch (`Tree.visitChain`), copies the spill link out
under the latch, and streams spill batches **after** the
latch is released (`walkBatches`); `VersionStore.get`
materialises the visible version's overflow chain via
`OverflowChains.readChain` after the leaf latch's
evaluation point — its comment gives the reason this is
safe for the chain's own pages: "the chain is write-once,
so its bytes are stable". Write-once covers mutation, not
**reclamation**: a chain can be freed while a reader is
streaming it. The dangerous free is the abort path's: a
conversion chain was referenced, until the aborting
transaction's undo de-converted it, by a *committed*
version's cell, and a reader may have copied its head
PageID out of that cell and still be streaming it under
no latch — its only pin is its liveness as an active
transaction (`Tx.abortTransactionImpl`'s comment states
this exactly).

**Why they agree.** Since C++ commit `74364fc`, chains
created by an aborting transaction are not freed at the
abort: `abortTransactionImpl` registers each created
chain with `DbInner.deferChainFree`, and
`DbInner.releaseDeferredChainFrees` drains only the
prefix of the deferral list whose bound every
then-active transaction has passed — a chain is freed
only once **no transaction active at the abort remains**
(the drain is pumped at every transaction end: commit and
rollback both call it). Any reader that could have copied
the head was active at the abort, so it has ended before
the free; any later reader resolves the current cell
contents under the latch and cannot name the freed head.
That is precisely the model's atomicity, recovered as a
lifetime discipline: within the window the model treats
as one step, the chain is unfreeable. Design `06` §3.4 /
§5.3 states the rule; all other chain-release sites were
audited safe in that commit (plan §5.1 item 3). The
spill-batch side has its own pin of the same shape: a
streaming walk holds an operation ticket for the whole
stream (`VersionStore.resolve`), which keeps the batch
pages from reuse mid-walk (`01` §5.2) — the model's
`issueTicket`/`retireTicket` bookkeeping is the same
device seen from the drop side. This entry is argued, not
machine-checked: the deferral is an implementation
lifetime mechanism with no observable semantics change,
so there is no model behaviour to tie it to (plan §5.1
item 3).

**What would break the agreement.** (i) Freeing a created
chain at the abort itself (the pre-`74364fc` behaviour —
the latent race the FCW gate exposed) or at any site that
bypasses the deferral: a contemporary reader would stream
freed pages, or worse, pages already reused for another
chain, and return bytes no model step can produce.
(ii) Draining the deferral list against a weaker bound
than "every transaction active at the abort has ended" —
e.g. draining on the aborting transaction's own end
alone. (iii) Reusing a freed chain head while a ticketed
batch stream is in flight — excluded by the ticket, not
by the deferral; the two pins protect different page
sets and neither substitutes for the other.

---

## 6. Gaps named, none hidden

Every place the correspondence is argued rather than
checked, or does not hold exactly. Items G1–G3 and G5 are
recorded in TODO-PROOF.md's boundary statement; G4 is
recorded in `Proofs/ValidPrefix.lean`'s header and is
**not** separately named in the TODO boundary — it is
listed here so that it is named in the inventory as the
TODO's "two-route tie" item requires. G6–G11 are stated in
the headers of the modules they concern and collected
here for completeness.

- **G1 — the S0.6 record abstraction lumps CLR with
  updates.** `Durable.LogRec` carries only a kind and a
  page; the one full-record → Durable projection
  (`SnapshotModel.proj`) classifies by redo treatment, so
  `kindOf .clr = .update`. Feeding a crashed recovery's
  appends to the semantic route through that projection
  is **false**, and the counterexample is pinned,
  kernel-checked, in `Proofs/Idempotence.lean` §1
  (`naive_falsified`, `naive_not_linked`): the CLR images
  masquerade as fresh runtime updates and a phantom commit
  becomes visible. The proved form therefore classifies
  recovery appends as bookkeeping for the semantic route
  (`P2.isRuntimeRec r = false` — the runtime model
  produces no recovery records; its abort is the atomic,
  record-free `abortEffect`), while the mechanism results
  (dropout / resume) are proved at the record level where
  CLRs are first-class. The classification step is argued,
  not tied. This is a limitation of the S0.6 abstraction
  at exactly the point where recovery appends enter the
  log — not a defect of the recovery design.
- **G2 — the snapshot index-space seam.**
  `Proofs/SnapshotModel.lean` discharges S4.3's snapshot
  correctness **exactly as stated** only when the writer
  model's `deleted = 0`: `Analysis` reads every LSN field
  in the retained log's own index space (its fold tags
  records from base 0), while the writer model — like the
  implementation — keeps global LSNs, and truncation
  shifts the retained log's index space by the deleted
  count. In general the strongest proved form is
  `snapCorrect_global`: the stored snapshot is correct
  against the global stream (of which the retained log is
  the `deleted`-shifted suffix) — which is the form the
  implementation itself maintains, since its analysis tags
  records from the log's true start LSN. Restating
  `Analysis` with a base offset is a named bridge, not
  done.
- **G3 — the `CkptBound` projection is not formalised.**
  `Proofs/Truncation.lean` proves safety from a local
  structure `CkptBound` (redoStart, beginLsn `B`, the ATT
  snapshot's first LSNs). S4.1's writer model carries only
  the bound `T` and the named EndCheckpoint index
  (`truncBound` / `lastTrunc`); `SnapshotModel` now
  carries the snapshot contents the components are made
  of, so the projection is statable — but no theorem yet
  derives `CkptBound` from the full writer model. The
  three terms' agreement with the implementation's
  computation is argued in §4, not tied.
- **G4 — byte-level vs abstract `validPrefix`.**
  `Proofs/ValidPrefix.lean` (S1.4) proves the shipped
  scanner computes a record prefix of the segment bytes,
  and records in its header that substituting that
  byte-level prefix for `P2Statement`'s abstract
  `validPrefix` in Theorem P2-det is "Stage 4 work
  (S4.1/S4.6), where the writer model lives… recorded here
  so the gap is named, not hidden". No Stage 4 module
  discharges that substitution: the headline is proved
  about the abstract prefix (at the record abstraction
  every durable record is intact by construction, so the
  abstract prefix is the whole durable stream), and the
  byte-level prefix is proved to be *a* record prefix with
  the five stop conditions — but the lemma that the two
  agree when the durable model's segments are the
  encodings of its record lists is not in the tree. The
  codec ties (§3) make the agreement plausible record by
  record; they do not compose it into the substitution.
- **G5 — the two-route tie, in general.** The headline's
  left-hand side is the semantic recovery route
  (`Proofs/P2Statement.lean`: replay the prefix's own
  steps, erase losers, read at a fresh snapshot); the
  byte-level pipeline (analysis → gated redo → CLR undo
  over real pages) is Stage 4's refinement of that route.
  Each pass is proved against its own specification (§4),
  and this document argues the routes agree — but no
  single theorem composes the pipeline into the semantic
  route end to end. This inventory **is** the discharge of
  the two-route tie, at the argued tier.
- **G6 — torn data pages.** Page write-back
  landed-or-absent is a premise (F-11), and the
  implementation as written has a real behaviour outside
  it: a torn page with no PageImage at or after its recLSN
  makes `open` fail with `Error::Corrupt` (design `03`
  §3.2, `04` §5) — there is no rescue path for a span
  update against a torn page, because redo needs the
  page's before-image. `Proofs/Durable.lean`'s header
  documents the fetch-failure paths in detail. The
  model's crash resolution has no such outcome, so the
  correspondence holds only inside the assumed region;
  the checkpoint protocol's ordering is designed to make
  the case unreachable in practice, which is a design
  argument, not a proved impossibility.
- **G7 — rung-2 republish atomicity.** The model's
  `republishRung2` is one atomic step; the implementation
  writes the two copies sequentially (recovery-end
  checkpoint publish, then `DbInner.republishMeta`). A
  crash between the two writes is argued safe (it lands
  back in rung 2; §2) — an argument about crash points the
  model does not represent, not a step-level tie.
- **G8 — the analysis restart rule is absorbed, not
  mirrored.** `Recovery.analyzeLog` restarts its scan when
  it meets a newer EndCheckpoint mid-scan (design `04`
  §4.2). `Proofs/Analysis.lean` does not model the restart
  as a step; it proves the two endpoints (seeded scan from
  a named/last checkpoint; the §6.5 reconstruction) and
  the master lemma that any correct seed scanned to the
  end yields the true tables — so every restart lands
  where the model says, but the restart *step* has no
  model counterpart.
- **G9 — step granularity.** Model steps are atomic;
  implementation operations span several locks and phases
  (`Tx.commit` alone takes the claim mutex, the log, the
  status lock, and the tree, in phases). Each row of §1–§2
  argues where the model step's boundary falls inside the
  implementation operation (e.g. publication = the
  `publishCommitted` instant, not the whole `commit`
  call). There is no single simulation relation making
  these choices once and for all; an interleaving that
  observes an intermediate state the row's argument did
  not consider would be a correspondence failure of that
  row, findable by testing/review (plan §5.2, the A4
  remark).
- **G10 — the FSM is out of scope on both sides.** The
  free-space map is excluded from the theorems (it is
  rebuilt by the reachability walk at open; its snapshot
  is an optimisation, never a correctness input — plan
  §4.1; the implementation rebuilds it in
  `Open.openExisting` via `DbInner.rebuildFsm`). Named
  here so the exclusion is visible in the inventory; it
  is a scoping decision, not a defect.
- **G11 — counters and LSNs: `Nat` vs `UInt64`.** The
  model counts in `Nat` (premise A3: counters never
  overflow); the implementation's LSNs, csns and TxIds are
  `UInt64`. `Proofs/SnapshotModel.lean` guards the one
  place the extended model mints an LSN-valued field
  (`hist.length + 1 < 2^64`); everywhere else the
  correspondence reads the model's `Nat` as the premise's
  idealisation of the machine counter.

## 7. What this inventory does not do

- It does not prove anything. The machine-checked tier is
  exactly §3 plus the model-internal theorems of Stages
  0–4; everything else here is argument, labelled as such.
- It does not cover the probability layer (S5.1, OD-P1
  Option A: event F is unreachable under the premises —
  the corollary of S4.1's F8 invariant and
  `FailureChar.open_begins_of_F8` — plus the crash-window
  enumeration) or the final boundary restatement (S5.3).
- It does not claim liveness or fairness (a transaction
  can wait forever if never granted and never chosen; the
  detector's fairness is not part of P1), performance, or
  the C++ implementation directly (plan §5.2).
- If the implementation deviates from the design semantics
  (a bug), the theorems still hold of the design and the
  deviation is a correspondence failure, to be found by
  testing/review — the ported test suite is exactly that
  check, and its findings feed back per Ryo's instruction
  (plan §5.2).
