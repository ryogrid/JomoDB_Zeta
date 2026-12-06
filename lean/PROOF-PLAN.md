# JomoDB_Zeta — proof plan

Formal verification plan for the two properties Ryo commissioned on
2026-12-04:

- **P1 (isolation).** Under concurrent transactions of fewer than
  100 operations each, where users mostly `Commit` but sometimes
  `Rollback`, and some transactions abort as key-lock deadlock
  victims: serializability is guaranteed **except** for snapshot
  isolation's write skew and read skew.
- **P2 (recovery).** At any crash timing, recovery of the system
  state up to the last completed checkpoint is possible in most
  cases (≥ 99 % probability). The free-space map is regenerable
  and is **not** a recovery target.

**Revision status.** This is the revised plan, rewritten after two
independent reviews (`PROOF-PLAN-REVIEW-semantics.md`,
`PROOF-PLAN-REVIEW-feasibility.md`, 2026-12-04). Both reviews found
the original draft's headline statements defective, and the
falsification protocol (§5.3) was applied to the plan itself before
any proving started:

- The original P1 headline ("every cycle contains a dangerous
  structure") was **false** for the design as it stood on
  2026-12-04 — the interposition cycle of design `01` §2 was a
  counterexample (semantics F1), and the strongest true form
  then was "dangerous structure **or an interposition edge**"
  (a further strengthening, "dangerous structure or a
  *single-rw* interposition cycle", was likewise falsified by
  a chained four-transaction cycle). **Update (2026-12-05):**
  Ryo resolved OD-P0 by changing the design — first-committer-
  wins was adopted (design `09`; C++ commit `ba5c32d`, OD-5
  superseded), which makes interposition impossible, so the
  commissioned headline is restored as Theorem P1 (§3.3). The
  interposition analysis is retained in §3.3 and in
  `TODO-PROOF.md` as the record of why the design changed.
- The original P2 headline (recovered content *equals* the state
  at the last completed checkpoint) is **false** — recovery
  returns the prefix-end state (semantics F7). The headline is
  now the prefix-end statement (§4.1); the commissioned guarantee
  survives as the no-loss corollary (§4.3).

§9 is the revision record: how each review finding was resolved.
Progress is managed in `TODO-PROOF.md` (task list derived in §8).
The implementation port is tracked in `TODO-impl.md`; if the
ongoing test-suite port finds implementation bugs, the fixes land
in the implementation first and are reflected into the proof work
afterwards, per Ryo's instruction — the proof effort never patches
the model to hide an implementation discrepancy (falsification
protocol, §5.3).

All newly stated theorems are about a **model** of the design
semantics, plus machine-checked ties to the implementation's pure
codecs where that is feasible. The exact proven/unproven boundary
is §5.2; read it before citing any result of this effort.

---

## 1. Premise set (granted by Ryo, 2026-12-04)

The theorems are proved under these hypotheses, stated once here
and carried as explicit antecedents (never as per-lemma axioms):

- **A1** The disk never fills.
- **A2** In-memory data never corrupts.
- **A3** No counter (TxId, commit sequence, LSN, generation) ever
  overflows its type; the deployment horizon is bounded
  accordingly.
- **A4** Data destruction caused by JomoDB_Zeta bugs is out of
  scope. (The theorems are about the *design semantics*; §5 is
  explicit about what this does and does not cover.)
- **A5** Configuration parameters and constants are within the
  ranges the system tolerates.
- **A6** Memory is finite but sufficient, unless usage grows
  without bound.
- **A7** Fewer than 1000 transactions are ever concurrently
  active.
- **A8** An I/O error panics: the process is fail-stop.
- **A9** Corruption that CRC cannot detect is excluded: any
  durable byte string that differs from what was written is
  either never read as valid data, or is outside the model.
- **A10** Once data is persisted, it does not corrupt unless the
  region is overwritten.

Plus the two bounds from the commission itself:

- **B1** Every transaction has fewer than 100 operations.
- **B2** Fewer than 1000 concurrent transactions (same as A7).

§3.4 states where B1/B2 are actually needed. Short version: the
P1 graph theorem does not need them; they make the model's
execution space finite in principle and bound its decidable
predicates. The executable searches of Stage 0 run over *tiny*
executions, not over the commissioned bounds (§3.4).

Two platform assumptions sit beside the premise set, stated once
and used by no model-internal proof (§5.1 item 4, §5.2): mutex /
latch atomicity, and — pending the Stage 0 decision of §4.1 —
the page write-back atomicity treatment (landed-or-absent).

---

## 2. What the design actually guarantees (ground truth)

From `design-mvcc/01-mvcc-2pl.md` (the declared semantics):

- **Snapshots.** `Db::begin` assigns `S(T)` = the commit-sequence
  counter's current value (§4.2). Publication — under the
  status-table mutex, after the Commit record is WAL-flushed —
  allocates the next sequence and records `committed@csn`
  (§4.3 rule 1). Publication is the visibility point and the
  linearization point for status lookups.
- **Reads are pure snapshot reads.** `Get`/`ScanRange` take no
  key locks. Visibility is the §5.1 walk, newest-first over the
  key's logical chain, with the per-version evaluation order the
  implementation uses (`src/tx/version_store.cpp`
  `walk_segment`; the landed Lean `VersionStore` port agrees):
  **(1) self-deleter test first** — a version whose deleter is
  `T` itself yields *absent* and stops the walk, even when the
  version's creator is invisible to `T`'s snapshot (the
  interposed-head case of design §5.1's exception sentence;
  since the FCW adoption below, a guarded write can no longer
  create that configuration, but the walk order itself is
  unchanged and the model mirrors it exactly); **(2) creator
  test** — own version, or creator
  committed with `csn ≤ S(T)`; active/aborted/later-committed
  creators are skipped; **(3) deleter test** — a deleter
  committed with `csn ≤ S(T)` makes the key *absent* and stops
  the walk; a mark by an active, aborted, or later-committed
  deleter does not apply and the version stands. `unknown`
  status reads as committed at 0 (the frozen sentinel, §4.3
  rule 3 — sound only because outcomes are dropped solely under
  the two-armed horizon rule below and in `05` §4).
- **Writes are strict 2PL acting on the latest state, guarded
  by first-committer-wins.** `Put` / `Delete` take the key's
  exclusive lock on first write, hold it to the terminal
  transition, and act on the newest version at application
  time — but only after the FCW check of design `09` passes:
  if the chain head's creator (or, for `Put`, its deleter)
  committed with `csn > S(T)`, the write aborts the whole
  transaction with `TxAborted` instead of superseding a
  version the writer's snapshot could not see. The check sits
  inside the apply paths (immediate and commit-phase deferred
  application alike), `stream_put` checks at open, and there
  is no configuration knob (OD-F1–F7). FCW was adopted on
  2026-12-04/05 (C++ commit `ba5c32d`), superseding OD-5,
  which had rejected first-writer-wins and made interposition
  legal; interposition is therefore no longer a behaviour of
  this design. Lock acquisition **waits**: it can block,
  time out (`tx_lock_wait_timeout_ms`), or be aborted by the
  deadlock detector (`02`: victim = fewest Update records, then
  fewest locks held, then youngest TxId).
- **Scans are phantom-free** in this design (snapshot content of
  `[start, end)`), unlike the original JomoDB port, whose scans
  took key locks and admitted phantoms. "Phantom-free" describes
  the read behaviour; scans still generate predicate
  antidependency edges in the serialization graph (§3.3), as
  they must.
- **Outcome dropping has two arms** (§4.3 rule 3;
  `src/core/db_inner.cpp` `drop_status_outcomes_below`).
  A *committed* outcome may be forgotten once `csn ≤ horizon`
  (the oldest active snapshot). An *aborted* outcome may be
  forgotten only when the ID was in the round-start aborted set,
  a vacuum collection pass over it ran complete, and any
  batch-release deferral recorded for the ID has drained past
  the oldest active op ticket. The aborted arm exists because
  aborted transactions' cells and batch records can outlive
  their outcome (vacuum retires them), and because one abort
  path — commit phase 1's I/O failure — publishes `aborted`
  **without** runtime undo (§3.1 records how the model treats
  this).
- **Declared weakening.** §2/§10 state plainly: full
  serializability is *not* guaranteed; write skew is the named
  price. Until the FCW adoption, §2's text also presented the
  interposition (lost-update) behaviour as a distinct
  weakening, and the anomaly table at `01` line 864, which
  lists only write skew, was incomplete relative to §2. With
  FCW adopted (design `09`), interposition is excluded by the
  write guard, so the declared weakening is again exactly
  snapshot isolation's: P1 is the characterisation theorem of
  §3.3 — which anomalies explain *every* non-serializable
  committed history of this design. The interposition episode
  is recorded in §3.3 as the reason the design changed.

From `design-mvcc/03` and `04`:

- **WAL/checkpoint.** Physiological records with FPI (§2–3);
  fuzzy checkpoint writes `BeginCheckpoint(B)` … `EndCheckpoint(E)`
  carrying ATT/DPT snapshots, the redo start LSN, root page ID
  and page count (§4). A checkpoint is *complete* when its End
  record is durable (flushed) — the meta publish that names it
  follows and may lag (§4.1 steps 4–5; recovery re-adopts a newer
  EndCheckpoint found during the analysis scan, so the statement
  of P2 quantifies over the last End record in the durable valid
  prefix, not only the one the meta page names).
- **Truncation.** After a checkpoint completes, segments below
  `T = min(redo start LSN, min first LSN over the ATT snapshot,
  B)` may be deleted, segment-granular, never the current
  segment, and only after the meta page naming the new log start
  is fsynced (§5.1–5.2). Two precisions the proof must carry
  (semantics F8): the published start is a *prediction*
  (`log_start_for_bound`); `truncate_below` re-walks against the
  flushed watermark at its own time, so the actual first
  retained segment can be one segment further than the named
  start — the invariant is **named start ≤ actual start, and no
  record ≥ T is ever deleted**, not equality. And every
  truncation bound satisfies `T ≤ B ≤ E` of its own checkpoint,
  so a checkpoint's End record is never inside a segment its own
  truncation deletes.
- **Meta.** Two alternating copies (pages 0/1), generation-ordered,
  checksum-validated (§6.1–6.3). A publish always targets the
  copy that is **not** the one the current state was loaded from
  (the other-copy rule) — so a publish *repairs* an invalid
  non-current copy before any truncation it licenses, and the
  sole valid copy is never the write target while it is sole.
  Fast restart loads the named EndCheckpoint's snapshots and
  scans from `B` (§6.4).
- **Unreadable meta.** The §6.5 ladder: one valid copy → use it;
  both invalid but WAL intact → reconstruct from the last
  EndCheckpoint in the retained log; **both invalid and the
  retained log cannot support reconstruction → open fails with
  `Error::Corrupt` (rung 3)**. Rung 2's worst case matters to
  the failure-event definition (§4.1): *no* EndCheckpoint in
  the retained log is **still recoverable** (empty-snapshot
  scan), because it implies no truncation ever advanced past
  segment 1, so the full history is present. Reaching rung 3
  therefore requires losing both meta copies *and* the
  checkpoint record (or the segments reconstruction needs) —
  three independently written and fsynced locations.
- **Recovery.** ARIES analysis/redo/undo (`04`): analysis from
  the checkpoint snapshot, redo repeats history gated by page
  LSNs, undo walks losers' prev-LSN/CLR chains writing CLRs, so
  a crash *during* recovery is itself recoverable (§7). The
  clean-shutdown fast path (§8) verifies the named EndCheckpoint
  by direct read and skips the rescan when its ATT/DPT are empty.

---

## 3. P1 — formalisation

### 3.1 The abstract execution model

A pure state machine in `Proofs/Model.lean`, following the
original port's architecture (inductive `Step` relation over a
`State`, executions as finite step sequences — chosen over a
step function because invariant induction needs each case's
hypotheses in the constructor).

**Representation discipline** (feasibility F-4/F-20 — load-bearing
for everything executable in Stage 0): every state component is
a *finite* representation — association lists with lookup
functions, never bare functions — and every side condition and
edge/validity predicate is a `Bool`-valued function of lists.
`Step` is then decidable, candidate executions can be *run* by
the kernel, and Stage 0's probes and brute-force searches are
actual computation rather than proof-term construction. Model
definitions use structural recursion or explicit folds only —
never `partial def`, so equation lemmas exist (F-18).

`State` components:

- `content`: per key, a version chain (list, newest first) of
  `(creator : TxId) (deleter : TxId) (value : ByteArray)`,
  held as an association list `Key → List Version`.
- `status`: association list `TxId → TxStatus` — `active |
  committed (csn) | aborted | unknown` (`unknown` reads as
  committed at 0). Lookup of an absent ID yields `unknown`.
- `commitSeq : Nat` — the publication counter (A3: modelled as
  `Nat`, overflow excluded by premise).
- `locks`: association list `Key → TxId` — the exclusive
  key-lock holder.
- `waiting`: association list `TxId → Key` — a transaction
  blocked acquiring a lock (it takes no steps until granted,
  timed out, or chosen as victim).
- per-transaction info (association list by TxId): `S(T)`,
  staged writes (read-your-writes overlay, incl. the
  deferred/chain-resident forms collapsed to their logical
  effect), op count, update-record count and lock count (the
  detector's victim criteria need the first two).
- The transaction registry (list of active TxIds), bounded by
  A7/B2.
- `burned`: the TxIds ever begun (a plain list; duplicate-free
  in every reachable state), consulted by `begin` — see the
  correction note below.
- Collection-round bookkeeping for the aborted arm of
  `dropOutcome` (§2): the round-start aborted set (list of
  TxIds, snapshotted by a `beginCollectionRound` step), a
  pass-complete flag (set by a `completeCollectionPass` step),
  per-ID deferral points (association list `TxId → Nat`), and
  the issued/active op tickets (list of `Nat`) from which the
  oldest active ticket is computed. These components exist
  *only* to carry rule 3's aborted-arm side conditions; no
  other step reads them.

**Correction (S2.1, 2026-12-05).** As first written, this
section's `begin` required only state-local freshness (`T`
absent from `status`, the infos and the registry), and
`dropOutcome` erases exactly that evidence, so a dropped ID
could begin a second episode — falsifying invariant 4 of
§6.1.1 for the model as formalised (kernel-checked
counterexample; the implementation's allocator is monotone,
so this was a formalisation gap, not an implementation
discrepancy). Per Ryo's decision (2026-12-05), `State` gained
the `burned` component above: `begin` also requires
`T \notin burned` and adds `T` to `burned`; nothing else
about `begin` changes. The pre-amendment counterexample is
retained as a non-execution
(`Model.lockedHeadActive_counterexample_historical`).

`Step` constructors (labels carry the observable result):

- `begin T` — requires `T` fresh (nonzero, never begun —
  `burned` above — and absent from `status`/infos/registry)
  and `< 1000` active; sets `S(T) := commitSeq`.
- `get T k v` / `scan T lo hi result` — no lock; `v`/`result`
  must equal the visibility function of §3.2 applied to `T`'s
  snapshot overlaid with `T`'s staged writes. (The observation
  is *in the label*, so read correctness is a theorem about the
  function, not an assumption — the original port's
  `NoDirtyReads` pattern.)
- `stage T k v` / `stageDelete T k` — the logical effect of a
  `put`/`delete_` call: requires the lock step below to have
  happened for `k`; records the staged write. Streaming writes
  (`stream_put`) are modelled as `stage` (OD-P3, §7): their lock
  discipline and publication are identical; the chain assembly
  is a storage detail below the model's abstraction.
- `acquire T k` — if `locks k` is free or already `T`, grants
  (and is a no-op re-acquisition); else sets `waiting T := k`.
  A waiting transaction may instead take `timeoutAbort T` or be
  selected by `deadlockAbort`. The waits-for relation and the
  victim test are decidable checks over the finite registry /
  `waiting` / `locks` lists (F-4).
- `applyWrite T k` — at the moment `T` first writes `k` under
  the lock (immediately for resident staged entries, at commit
  for deferred ones — the model collapses both to: the version
  is created when the write is applied, always while `T` holds
  the lock and is the only active creator/deleter at the chain
  head, design invariant 4). **FCW guard** (design `09`,
  OD-F1–F7): the step is enabled only when the chain head at
  that moment passes the first-committer-wins test — the
  head's creator is `T` itself, or is not committed with
  `csn > S(T)` (an aborted or `unknown` creator passes), and,
  for a `put`, the head's deleter mark likewise is `T`'s own,
  absent, or not committed with `csn > S(T)`. When the test
  fails there is no `applyWrite` step: the transaction takes
  an `abort` step instead (the implementation returns
  `TxAborted` and aborts the whole transaction). Design `09`'s
  `stream_put` open-time check is the same test at stream
  open; the model collapses a stream to its logical write, so
  the `applyWrite` guard subsumes it. Effect of the step:
  pushes a new head version with `creator = T`, or sets the
  head's `deleter = T` for a delete. The superseded version is
  whatever the chain head is *at that moment* (latest state) —
  but, by the guard, never a version committed after `T`'s
  snapshot: interposition is not a model behaviour.
- `commit T` — requires `T` active; atomically: `commitSeq += 1`,
  `status T := committed commitSeq`, release `T`'s locks, clear
  `waiting`. (The WAL flush preceding publication is P2's
  concern; P1 needs only that publication is atomic and ordered
  — design §4.3 rule 1.)
- `abort T` (user `Rollback`, timeout, FCW write conflict, or
  internal abort) and
  `deadlockAbort T` — `deadlockAbort` additionally requires `T`
  to be in a waits-for cycle and to be the victim by the `02`
  criteria (fewest update records, then fewest locks, then
  largest TxId) among that cycle. Effect of any abort: `status
  T := aborted`, `T`'s created versions are removed and its
  deleter marks cleared (the model's collapse of ARIES undo —
  sound for P1 because an aborted creator/deleter is invisible
  to every reader by §5.1, and undo restores exactly that
  logical state), locks released. **Scoped exception:** the
  implementation's commit-phase-1 I/O-failure path publishes
  `aborted` *without* runtime undo, so the implementation has
  reachable states where an aborted outcome coexists with live
  cells/batch records naming the transaction — states the
  model's atomic erasure cannot represent. This is a
  correspondence obligation, not a model step (§5.1 item 3):
  model abort must be argued observationally equivalent to
  *both* implementation paths (undo-then-publish, and
  publish-without-undo followed by vacuum retirement), per
  reader answer. The cost is named in §5.2: chain contents
  around aborted transactions (hence ww predecessor relations
  and vacuum behaviour over them) are correspondence-argued,
  not model-proved.
- `dropOutcome T` — forgets `status T` to `unknown`, in two
  arms mirroring §4.3 rule 3 (§2):
  - *committed arm:* `status T = committed csn` with
    `csn ≤ horizon`, where `horizon` = the minimum `S(T')`
    over active `T'` (or `commitSeq` if none is active);
  - *aborted arm:* `status T = aborted`, `T` is in the
    round-start aborted set, the pass-complete flag is set,
    and every deferral recorded for `T` is `< ` the oldest
    active op ticket (vacuously true if no deferral is
    recorded). The `beginCollectionRound` /
    `completeCollectionPass` / deferral-recording steps that
    feed this arm are bookkeeping steps with no other effect.
  This step is what licenses the `unknown = committed@0`
  reading inside the model instead of assuming it; §6.1.4's
  horizon lemma is stated for both arms.

**Invariant (chain csn-monotonicity).** Along any key's
version chain, the creators' commit sequence numbers weakly
decrease from head to tail, and strictly decrease across
distinct creators: for adjacent versions `v` (newer) and
`u` (immediately older) whose creators both committed,
`csn(creator u) ≤ csn(creator v)`, with strict inequality
when the two creators are distinct transactions.
Justification: chain order is creation order, and creation
is serialised by the key lock — a version is created only
by the lock holder, and the previous head's creator has
reached its terminal step before the lock changes hands
(§6.1.2). When `T` creates the new head over `u` with
`creator u ≠ T`, the FCW guard has just verified that `u`'s
creator did not commit after `S(T)`, i.e.
`csn(creator u) ≤ S(T)`; and `T`'s own publication allocates
a fresh sequence, so `csn(T) > S(T)`. Hence
`csn(creator u) < csn(T)`. In the remaining case
`creator u = T` — `T` stacking a second version over its
own — the two versions share a creator and commit at one
csn, so the decrease there is weak (equality). Induction
over creations gives the invariant for the whole chain.
This is the model-level fact the FCW adoption buys: it is
what makes the ww case of the §3.3 cycle argument a
contradiction rather than an exception (§6.1.5–6.1.6) —
that argument only ever compares versions of distinct
transactions.

**Correction (S2.2, 2026-12-06).** As first written, this
invariant required the strict inequality over ALL adjacent
pairs. S2.2 falsified that form for the model
(kernel-checked): a transaction may stage and apply two
writes to one key in a single episode, stacking two of its
own versions that commit at one csn, so the strict
inequality demands `1 < 1` (execution
`Model.doubleCreateLabels`; pin
`Model.chainCsnMonotone_falsified`). The justification
silently assumed the applying transaction differs from the
head's creator — the gap is the diagonal case, not a model
or design discrepancy (the model's apply paths are the
design's). The strongest true form — weak decrease in
general, strict across distinct creators — is what is
stated above, and per Ryo's decision (2026-12-06) it is
the formal invariant: `Model.ChainCsnMonotone` in
`Proofs/Model.lean`, proved at S2.2
(`Model.chainCsnMonotone_of_reachable`). The S0.3 strict
statement survives only as `Model.ChainCsnMonotone_strict`
in `Proofs/LockLemmas.lean`, the object of the
falsification pin, and in TODO-PROOF.md's
falsified-originals section.

An **execution** is a finite list of steps from the initial
state (empty content, `commitSeq = 0`, no transactions). A
**history** is its label projection. The **committed
projection** keeps the operations of transactions that take a
`commit` step.

### 3.2 The visibility function

`visibleVersion (S : Nat) (self : TxId) (chain) : Option value`
— the §5.1 walk as a pure function over the model's `status`,
with the implementation's per-version evaluation order
(semantics F3; `version_store.cpp` `walk_segment`, design
§5.1's exception sentence, and the landed Lean `VersionStore`
port all agree):

1. **Self-deleter test (hoisted).** If the version's deleter
   is nonzero and equals `self`, the answer is *absent* and
   the walk stops — before any creator test, so a head the
   reader itself deleted does not fall back to an older
   visible version. (In the pre-FCW design this ordering was
   load-bearing for heads whose creator the reader's snapshot
   could not see; the FCW guard now prevents a transaction
   from marking such a head at all. The order is retained
   because the function mirrors the implementation's walk
   exactly, and the ordinary self-deleted-head case still
   needs it.)
2. **Creator test.** Skip the version if its creator is not
   `self` and is active, aborted, or committed with
   `csn > S` (`unknown` counts as committed at 0, so it
   passes).
3. **Deleter test.** On a version that passed (2): no mark →
   the version is the answer; a deleter committed with
   `csn ≤ S` → *absent*, stop; a mark by an active, aborted,
   or later-committed deleter does not apply → the version
   stands and is the answer.

`get`/`scan` observations are defined from it plus the staged
overlay (own staged write wins; own staged delete yields
absent). This function — not the tree — is what P1 is about;
§5.2 is explicit that tying it to `VersionStore.lean`'s walk
is correspondence, not proof (but note the port already
implements exactly this order, so the correspondence entry
starts from a matching text).

### 3.3 Dependency graph and the theorem

The graph is a function of the **execution**, not of the bare
committed projection (feasibility F-6): version order per key
is the chain order at each version's creation, which
`applyWrite` records as it goes; the projection alone throws
that order away. For an execution `E` with committed
projection `H`, the serialization graph `G(E)` has the
committed transactions as vertices and `Bool`-valued edge
predicates:

- **ww** `Ti → Tj`: `Tj` created a version of some key `k`
  whose immediate predecessor in `k`'s version order was
  created by `Ti` (including `Tj` setting a deleter mark on
  `Ti`'s head version).
- **wr** `Ti → Tj`: `Tj` read (by `get` or `scan`) a version of
  some key created by `Ti`.
- **rw** `Ti →rw Tj` (antidependency): `Ti` read key `k` (by
  `get`, or by `scan` over a range containing `k`) and the
  version `Ti` observed was **not** created by `Tj`, while
  `Tj` created the next version of `k` after the one `Ti`
  observed (or created `k`'s first version after the point
  `Ti`'s snapshot cuts the chain, or set a deleter mark on the
  observed version — a mark that does not apply at `Ti`'s
  snapshot, the version having stood for `Ti`). Two
  observation cases need care
  (semantics F5): if `Ti` observed *absent* because the head
  was a tombstone (deleter committed ≤ `S(Ti)`), the edge is
  defined against that deleted head version — `Tj`'s new
  version succeeds it, and no edge runs to the deleter whose
  mark applies (the absent observation is a consequence of
  that delete, not an antidependency against it); if `Ti`
  observed *absent* because no
  version was visible, `Tj` must have created the first
  version of `k` whose creator committed after `S(Ti)`. Scan
  reads generate rw edges for keys in the range that `Tj`
  inserted, updated, or deleted (predicate antidependencies —
  well-defined here because scans are snapshot reads, §2).

**Correction (S0.4, 2026-12-05).** As first formalised at
S0.5, the deleter-mark arm above fired against the tombstone
anchor unconditionally — including when the mark *applies*
at the reader's snapshot. The Stage 0 exhaustive search
falsified that form: with `T1` writing keys 1, 2,
delete-marking its own key-1 version, and committing (csn
1), a reader `T2` at snapshot 1 scans key 1 absent (the mark
applies) and key 2 present, and commits — the arm recorded
`T2 →rw T1` although `csn(T1) = 1 ≤ S(T2) = 1`, closing a
2-cycle with no dangerous structure, and the (RW) fact of
§6.1.5 fails for exactly this arm in exactly this case. Per
Ryo's decision the **definition** is corrected as written
above (the arm is restricted to non-applying marks — the
anchor was visible to the reader) and the theorem is
unchanged; the falsified form is recorded in
TODO-PROOF.md's falsified-originals section, and the
counterexample is retained as a negative artefact
(`Proofs/Pinning.lean`, artefact 4). The search was re-run
under the corrected definition before Gate 0 (TODO-PROOF.md
S0.4).

Note on the model's abort (§3.1): aborted transactions'
versions are removed from chains atomically, so ww edges are
read on post-removal chains. The implementation leaves aborted
versions in place (invisible) until vacuum; the correspondence
inventory owes one sentence on why predecessor relations agree
(§5.1 item 3).

**Dangerous structure** (Fekete et al.'s SI characterisation,
adapted): edges `Ta →rw Tb` and `Tb →rw Tc` — with **no**
`Tc ≠ Ta` side condition (semantics F2: the degenerate
`Ta = Tc` reading is the standard one, and the canonical
write-skew 2-cycle `T1 →rw T2 →rw T1` is exactly that case) —
where `Tc` is the first of the three to commit (least `csn`).

**Interposition edge (historical — the pre-FCW design).** A
ww edge `Ti →ww Tj` (creation or deleter mark) with
`csn(Ti) > S(Tj)` — `Tj` superseded a version whose creator
committed *after* `Tj`'s snapshot was taken. This was the
graph-level trace of design §2's interposition: the write
acted on a latest state the writer's snapshot could not see.
Its canonical minimal cycle was the single-rw/ww-closed
2-cycle of design §2's example: `T1 →rw T2 →ww T1` with
`T2`'s ww edge interposing (`T1` read `k = 10`, `T2`
committed `k = 100`, `T1` superseded the 100 with 11). Under
the FCW guard of §3.1, no model execution produces an
interposition edge: a ww edge `Ti →ww Tj` means `Tj`'s
guarded write passed over `Ti`'s head version, so the guard
gives `csn(Ti) ≤ S(Tj)` (chain csn-monotonicity, §3.1). The
definition is retained only as the vocabulary of the
falsification record below.

**Falsified forms (recorded per §5.3) — and their
resolution.** Against the design as it stood on 2026-12-04
(OD-5: first-writer-wins rejected, interposition legal), the
two review rounds established:

- *Form A (the commissioned headline): every cycle contains a
  dangerous structure.* **False for that design.** The
  interposition 2-cycle above has exactly one rw edge, hence
  no dangerous structure. Root cause: the Fekete argument's
  closing step rests on first-committer-wins, which that
  design explicitly rejected (OD-5).
- *Form B: every cycle contains a dangerous structure or a
  single-rw interposition cycle.* **False for that design.**
  Chained interposition needs more than one rw edge: with
  genesis versions of `x, y, z, w` committed at csn 1 — `A`
  reads `x`, `B` writes `x, y` and commits; `C` (snapshot ≥ B)
  reads `z`, writes `y` and commits; `D` writes `z, w` and
  commits; `A` writes `w` and commits — the cycle
  `A →rw B →ww C →rw D →ww A` has two rw edges, no two
  consecutive (no dangerous structure), and is not single-rw;
  its only interposition edge is `D →ww A`.

**Resolution (OD-P0, 2026-12-04/05).** Rather than accept
the interposition exception as the proved boundary, Ryo
revisited the design: first-committer-wins was adopted per
design `09` (OD-F1–F7) and landed in C++ commit `ba5c32d`,
on top of the chain-free race fix `74364fc`; OD-5 is
superseded and interposition is no longer legal. The
interposition exception is therefore **withdrawn**: the
model's `applyWrite` carries the FCW guard (§3.1), the two
executions above are not executions of the guarded model
(their final writes take `abort` steps instead), and Form A
— the commissioned headline — is again the theorem. The
falsifications stand in this record (and in `TODO-PROOF.md`)
as the reason the design changed; Stage 0 keeps both
executions as pinned regression artefacts, now exhibiting
that the guard blocks them.

**Theorem P1 (statement to formalise — the commissioned
form).** For every execution of the model (under the premise
set of §1): **every cycle in `G(E)` contains a dangerous
structure.**

The proof shape (§6.1.6 — with FCW adopted, this is again
the Fekete-style argument, whose closing step the guard now
supplies): let `Tc` be the cycle's first committer. Its
incoming edge cannot be ww (source would have smaller `csn`)
or wr (source's `csn ≤ S(Tc) < csn(Tc)`), so it is
`Tb →rw Tc`, and the rw fact (§6.1.5) gives
`S(Tb) < csn(Tc)`. The edge into `Tb`, from `Ta`, is then:
rw → dangerous structure (`Tc` is first of the three, being
first in the cycle); wr → impossible (`csn(Ta) ≤ S(Tb) <
csn(Tc)` contradicts `Tc`'s minimality); ww → impossible by
the FCW guard: `Ta →ww Tb` means `Tb` superseded `Ta`'s
version under the guard, so `csn(Ta) ≤ S(Tb) < csn(Tc)`,
again contradicting `Tc`'s minimality (this is exactly the
step that produced an interposition edge before FCW).
Stage 0 pins this statement by exhaustive search over tiny
executions (≤ 4 transactions, ≤ 4 keys, genesis versions
allowed) **with the FCW guard in force**, before any proving
(§8, S0.4).

**Anomaly classification.** A cycle witnessing
non-serializability is *explained* if it contains a dangerous
structure. The named anomalies:

- **WriteSkew** — a dangerous structure of the A5B shape:
  `Tb` and `Tc` are both writers with disjoint write sets,
  `Tc` writes a key `Tb` read in its snapshot, and `Tb`
  writes a key `Tc` read in its snapshot (canonical form: the
  2-cycle `T1 →rw T2 →rw T1`). This is design §2's named
  price.
- **ReadSkew** — a dangerous structure not of the write-skew
  shape: the antidependency chain runs through the middle
  transaction's snapshot reads being overtaken by `Tc`'s
  commit. Boundary fact, recorded as before: *pure* read skew
  over `get`/`scan` alone (Berenson's A5A) **cannot occur in
  this design** — all reads of a transaction come from one
  fixed snapshot, so its reads never straddle another
  transaction's commit. (Design §2's "11 supersedes 100"
  example, which the original draft of this plan filed under
  ReadSkew, is the interposition cycle of the record above,
  not a dangerous structure at all — and is no longer
  reachable.) ReadSkew exhibits are pinned by the Stage 0
  search / Stage 3 classification task, not asserted from the
  literature.
- **Interposition (lost update, P4 shape) — eliminated.**
  Formerly a third shape: a cycle whose explanation was an
  interposition edge. It was deliberately admitted by the
  pre-FCW design (OD-5); the FCW adoption (design `09`,
  commit `ba5c32d`) excludes it at the write step, so it is
  no longer an anomaly of this design. Exhibits (the 2-cycle
  and the chained 4-cycle above) survive only as the
  falsification record.

The proof obligation is then exactly the commission's
sentence, with the exception list as commissioned:
non-serializable committed behaviour occurs only via cycles,
every cycle is explained, and every explanation is one of
the two named shapes (a case split on the dangerous
structure). OD-P0 (§7) is resolved: the design branch was
taken, and the proof effort proceeds against the FCW design.

*Optional corollary (demoted, droppable — feasibility F-3):*
if `G(E)` has no dangerous structure, `H` is
conflict-equivalent to the serial history
ordered by `csn`. This is **not** an equivalent restatement
of the headline: it additionally needs a topological-order /
history-equivalence construction and an argument that `csn`
order respects this graph's edges despite backward rw edges.
It is a separate end-of-Stage-3 task (S3.5), explicitly
allowed to be dropped; the commission's sentence is
discharged by the headline + classification.

### 3.4 Where the bounds are needed

- **B1 (< 100 ops)** and **B2/A7 (< 1000 concurrent)** are
  **not** hypotheses of the graph theorem: the cycle argument
  of §3.3 is bound-free and holds for arbitrary finite
  executions. They are used for: (i) decidability *in
  principle* of the model's predicates over a given execution
  (a history under the bounds has < 100 × 1000 = 100 000
  steps, so `G(E)`, its edges, and cycle existence are
  computable) — this licenses executable sanity checks, but
  the searches anyone actually runs are the tiny ones of
  S0.4 (≤ 4 transactions, ≤ 4 keys, ≤ ~10 steps); nobody
  schedules a 100 000-step search (F-5); (ii) bounding
  waits-for cycles (≤ number of active transactions) in the
  deadlock-step well-formedness — a finite check under the
  finite representations of §3.1; (iii) nothing else. The plan
  states the theorem bound-free and records the bounds as
  model-finiteness facts, so the proven statement is strictly
  stronger than the commissioned one.
- **A3** licenses `Nat` for TxId/csn/LSN. **A7** also bounds
  the registry in the model state. No other premise is
  load-bearing for P1 (A1/A6/A8–A10 belong to P2; A4/A5 are
  global).

---

## 4. P2 — formalisation

### 4.1 The recovery statement (deterministic part)

Model the durable world separately from §3's runtime model.
`open` and `recover` in this section are **model functions**
over the durable state (feasibility F-9) — the implementation's
`Recovery.runRecovery` is IO over `partial def` scanner loops
and cannot be a theorem's subject. The implementation enters
the statement only through the tied pure functions:
`validPrefix` (via the implementation's `decodeLogRecord`),
meta selection (via the `MetaPage` codec), and the page-effect
function (via `PageDiff.spliceSpans`, whose tie is mandatory —
§5.1 item 2, F-10).

- `DurableState` = the DB file's page images, the WAL segment
  byte streams (segments kept distinct — see `validPrefix`),
  and the two meta copies — each component either intact or,
  for a component being written at the crash instant, torn in
  a CRC-detectable way (A9). In-flight page writes are
  governed by the WAL rule (a page is written back only after
  the log is flushed past its page LSN), which the model takes
  as a step invariant of the *writer* side, exactly as the
  original port isolated `DurableStateOk`.
- **Torn data pages — a Stage 0 decision** (F-11). The crash
  model above lets an in-flight *page* write resolve to
  torn-detectable, and that case does not obviously survive:
  redo of a span `Update` record needs the page's before-image,
  and the implementation's recovery rescues an unfetchable page
  only for `PageImage`/`PageRewrite` records (`loadImage`
  fallback), not for span updates against a torn page. So
  either `DurableStateOk` rules the configuration out, or
  P2-det is false as stated. **Recommendation, to be decided
  and recorded in Stage 0 (S0.6)** after checking
  `recovery.cpp`'s fetch-failure paths: model page write-back
  as *landed-or-absent, never torn* — a named platform
  assumption (a single 4 KiB `pwrite` is not architecturally
  atomic, so this is an assumption, not a fact), carried in
  §5.2's assumed list beside mutex atomicity. The alternative
  (admit torn pages, restrict the theorem) stays available to
  the falsification protocol if the Stage 0 probe exhibits a
  recovery failure.
- `crash` = stop the execution at any step; the durable state
  is whatever the flush/write steps have made durable, with
  in-flight writes resolved nondeterministically among
  {landed, torn-detectable, absent} (A10: landed data is then
  stable), subject to the torn-page decision above.
- `validPrefix` = the decodable, CRC-verifying prefix of the
  retained log, computed over the **segmented** byte model
  (feasibility F-12): LSN is a stream offset, but the
  implementation's scanner stops segment-locally, under five
  distinct conditions (segment-end padding, verified
  zero-length padding, torn tail, CRC/decode failure, stream
  end). Stage 1 defines `validPrefix` over segments
  reproducing those stop conditions (S1.4) and proves it is a
  record prefix; the flattened-stream reading is *not* used,
  so no correspondence gap is opened here. Because it iterates
  the implementation's own `decodeLogRecord` (the pure-codec
  tie of §5.1), this is a statement about real bytes, not only
  about the model.
- `lastCompletedCheckpoint(d)` = the greatest LSN `E` in
  `validPrefix d` that is an `EndCheckpoint` record (whether or
  not the meta page names it — analysis re-adopts it, §2).
- `committedContentOfPrefix(R)` — the theorem's right-hand
  side, defined **semantically, not as a replay fold**
  (feasibility F-7, semantics F9): the P1-model content
  obtained by applying, in `csn` order, the writes of exactly
  the transactions that have a Commit record in the record
  list `R` (aborted and still-active transactions contribute
  nothing) — i.e. `stateAt`-style content (§6.1.3), read
  through the §3.2 visibility function. There is one
  definition, over the full prefix; no LSN-cutoff/commit-set
  mixture. Stating the RHS this way is what makes P2-det a
  statement that can be *false*: byte-level recovery, read
  back through visibility, must equal the semantic committed
  content, and the genuinely hard lemma — per-record
  physiological effects (span splices, FPIs, CLRs) compose to
  the semantic write effect — is forced into the open as
  §6.2.5, where the work actually lives. (Defining the RHS as
  a fold over the same per-record effect function as the
  recovery passes would make §6.2.7 near-reflexive and hide
  shared bugs.)

  **Correction (2026-12-06, OD-P8 — Ryo's decision: R2).**
  The S0.7 artefact (`Proofs/P2Statement.lean`) implemented
  this definition by reading the FINAL execution state's
  status table at the prefix cut. That reading deviates
  from the definition above and is FALSE: a transaction
  that commits after the prefix and then has its outcome
  dropped by the status-table GC reads `unknown`, which
  the visibility function treats as committed-at-0, so
  the artefact's RHS counts a phantom write that recovery
  correctly erases (kernel-checked counterexamples in
  `Proofs/Recovery.lean`: `p2Det_falsified`,
  `p2Det_falsified_deleter`, `noLoss_falsified`). The
  definition above — committed set = transactions with a
  Commit record in `R` — is the intended reading and is
  reinstated: the corrected statement is stated against a
  prefix-time committed set, with the falsified S0.7 form
  kept on record. This is a proof-statement defect, not
  a design or implementation defect: the implementation
  never reads a final status table at a prefix cut, and
  its GC is horizon-guarded.

**Theorem P2-det (statement to formalise — headline).** For
every execution, every crash point, and every resulting
durable state `d` satisfying the model's durability
invariants (WAL rule, meta A/B protocol, truncation only
below the §5.1 bound and only after the naming meta is
durable): if model `open` on `d` does not fail, then the
recovered database content — read through the model's
visibility function at a fresh snapshot — equals
`committedContentOfPrefix(validPrefix d)`.

The FSM is absent from both sides (it is rebuilt by the
reachability walk at open; its snapshot is an optimisation,
never a correctness input — design `03` §2.6/`05`).

`open` failing is the §6.5 rung-3 event, characterised exactly
(semantics F8 items 3–4 folded in):

**Failure event F.** `open` fails on `d` iff both meta copies
are invalid (checksum/magic/version) **and** the retained log
cannot support §6.5 reconstruction — where "cannot support"
means: a segment needed for the reconstruction scan is
missing (in the both-copies-invalid branch, positions are read
against the first *present* segment, there being no meta to
name a log start). The case *no EndCheckpoint in the retained
log* is **not** a failure by itself: it implies no truncation
ever advanced past segment 1, the full history is present, and
rung 2 recovers by the empty-snapshot scan. F's second disjunct
is therefore reachable only in conjunction with missing
segments, and §6.2.9's iff is stated that way.

### 4.2 The probability model — the plan's main open decision

Under the premise set, analyse F. A meta copy becomes invalid
only if its bytes differ from a valid encoding (A9: then it is
detected, never misread). By A10, durable bytes that are not
being overwritten do not change. A crash can therefore damage
at most the copies *being written at the crash instant* — and
the A/B protocol never writes both copies at once, and never
overwrites the copy the current state was loaded from before
its successor is durable. The same argument applies to the
EndCheckpoint's segment (segments are append-only; the record
is damaged only if the crash tears its own append, in which
case it is not in the valid prefix and the *previous*
checkpoint becomes the last completed one — the statement
quantifies over the last completed checkpoint in the prefix,
so this is absorbed, not a failure). A segment the
reconstruction needs goes missing only by truncation, which
by the §5.1 protocol deletes only below the bound and only
after the naming meta is durable.

The unreachability claim the proof needs is an **inductive
invariant over all steps including open/recovery**
(semantics F8 item 1 — a single-crash argument over a pristine
execution does not suffice): at every durable state,
(i) at least one meta copy is valid; (ii) the copy `open`
loaded from is never the next publish target; (iii) the
retained log contains the EndCheckpoint of the last
checkpoint that truncated (hence of the last completed
checkpoint the meta can name). The candidate counterexample
executions each fail for a citable reason: torn publish of
checkpoint N+1 followed by truncation past E_N is impossible
(publish is checkpoint step 5 and returns failure before any
unlink; every bound satisfies `T ≤ B ≤ E`); a crash leaving
one copy invalid is repaired by the next publish, which
targets the non-current — i.e. invalid — copy, and a second
crash during that publish lands back in rung 1; a crash during
the §6.5 rung-2 republish (both copies rewritten, sequentially,
fresh generation-1 copies) leaves at worst both-invalid + WAL
intact, which is rung 2 again, and the republish truncates
nothing, so it is idempotent; a crash during truncation itself
is safe because the naming meta is already fsynced and
`truncate_below` deletes only whole segments with
end ≤ min(bound, flushedLsn), never the current segment, so
the named EndCheckpoint is never in a deleted segment.
§6.2.2 states the invariant in this inductive form.

**Conclusion of the analysis: under A1–A10 as literally
stated, F is unreachable and recovery to the last completed
checkpoint is deterministic (probability 1).** The ≥ 99 %
figure in the commission therefore has no content *inside*
this premise set; it can only be about the residue the
premises exclude (hardware-level torn writes that defeat the
A/B argument, undetected corruption — A9 excludes it, loss of
multiple independent durable locations to a common cause).
The plan does **not** paper over this, and it records the
following sentence verbatim, here and in the final boundary
statement (S5.3): **no OD-P1 option yields an unconditional
proved "≥ 99 %"** — every route either proves the strictly
stronger in-model statement (probability 1) or proves a
formula whose numeric reading is an empirical premise. Three
candidate resolutions are put to Ryo as OD-P1 (§7):

- **Option A — deterministic-minus-enumerated-windows.**
  Prove P2-det, and prove F unreachable under the premises;
  report the result as "probability 1 within the model", with
  the excluded residue listed by name, and with the crash-window
  enumeration of Option C included (it is the same proof
  work). The 99 % is then discharged as *stronger than
  commissioned*, and the honest boundary is that the real-world
  < 1 % lives entirely in the excluded events (A9 violations
  and common-cause loss of ≥ 3 independent durable locations,
  §6.5's own accounting).
- **Option B — exogenous damage model.** Add one explicit
  parameter: at a crash, each durable location under write
  has an independent probability `p` of being torn beyond
  CRC detection, and each *idle* durable location an
  independent probability `q` of being lost. The arithmetic
  must be stated correctly (feasibility F-13): two idle
  losses (both metas, `q²`) do **not** cause F — rung 2
  reconstructs from the checkpoint. F needs a third
  independent loss (the segment holding the last
  EndCheckpoint, or enough segments to break the retained
  run), so the leading term is `q³`-shaped, plus torn-write
  `p` terms at the enumerated windows (meta publish of the
  *sole* path to the newest checkpoint — shown in §4.1's
  analysis to still fall back to the previous checkpoint, so
  that term is in fact 0). Even then, B proves the *formula*
  `P(F) ≤ f(p, q)`, not the number 99 %: reading "< 1 %" off
  it requires instantiating `q` (roughly `q ≲ 0.2` for a `q³`
  bound), which is an empirical claim no proof can supply —
  it would be recorded as Ryo's empirical premise. And the
  independence premise itself does heavy lifting: all the
  "independent durable locations" are files on one disk under
  one filesystem, so independence across meta A, meta B, and
  WAL segments excludes common-cause loss by fiat — precisely
  the dominant real-world failure mode. If Ryo wants B, the
  plan states it as: theorem = formula; "99 %" = his
  instantiation of `q`, with that warning attached.
- **Option C — crash-window enumeration (measure dropped).**
  The deliverable is the enumeration of crash windows —
  during meta publish, during truncation unlink/dir-sync,
  during recovery itself, during fresh-database creation —
  each shown safe, or out of scope because no checkpoint has
  completed yet. An earlier draft of this plan also proposed
  a uniform measure over crash positions; that is dropped
  (feasibility F-14): LSN-uniform and step-uniform are
  *different* measures (the plan previously called them
  equivalent — they are not), the choice between them has no
  empirical basis, and under the premises the failure set is
  empty under *any* measure, so the measure machinery buys
  nothing over A beyond the enumeration, which A already
  includes.

The plan's recommendation is **A, with C's window enumeration
included**, and B only if Ryo wants a numeric formula with
named parameters (with the F-13 caveats attached). This is
the single decision that changes the meaning of P2;
everything else in §4 is independent of it.

### 4.3 What "recovery possible" means, precisely

`open` succeeds (no `Error::Corrupt` from the §6.5 ladder)
and the post-recovery database content — read through the
model's visibility function at a fresh snapshot — equals
`committedContentOfPrefix(validPrefix)` (§4.1's headline).
The originally commissioned form of P2 — "recovery of the
system state up to the last completed checkpoint" — is **not**
an equality with the checkpoint state (semantics F7: any
transaction that commits after the EndCheckpoint with records
in the prefix is reflected in the recovered content, and if it
overwrote a key the checkpoint state held, the two contents
differ; this is the common case, not an edge case). It
survives as the corollary it actually is:

**No-loss corollary.** Every transaction committed at or
before `lastCompletedCheckpoint d` is reflected in the
recovered content, unless superseded by a later transaction
also committed in the valid prefix. No checkpoint-committed
work is lost.

§6.2.7's target is the headline equality; the corollary is
§6.2.7's second half (task S4.6c).

---

## 5. Strategy: connecting the model to the implementation

### 5.1 The chosen route

The original JomoDB port's proof effort (8 rounds, ~39 000
lines of `Proofs/`, 2026-11-30 – 12-01) is the controlling
precedent. Its outcome:

- Model-level theorems (isolation in the ANSI RR reading,
  crash recovery as committed-prefix fold) were **proved**, in
  strongest-true form, after the literal statements were
  **falsified** and the falsifications pinned as executable
  counterexamples.
- Exactly **three checkboxes remain open**, all blocked on one
  missing piece: there is no IO execution/refinement relation
  for the implementation's operations. `Tree.locateLoop` is a
  `partial def` over IO with latch coupling, which yields no
  equation lemmas; the descent loop, the buffer-pool
  abstraction, and `tree_ops_model` stand unproved for that
  single reason (`TODO-PROOF.md` Stage 0 item 6, Stage 2
  Cluster D).

A full refinement proof for JomoDB_Zeta — which adds real
threads, a background scheduler, waiting locks with a detector
thread, and spill files to the same IO structure — is
**infeasible** on any reasonable budget, and this plan does not
propose it. The route is:

1. **Prove the theorems about the model** (§3, §4), where the
   model is a faithful transcription of the *design documents'*
   semantics (01 §4–5, 02, 03 §4–6, 04), which are also the
   implementation's specification.
2. **Machine-check the pure ties.** The parts of the
   implementation that are pure functions get real lemmas, as
   in the original port's Stage 1: `LogRecord` encode/decode
   round trips and framing, `MetaPage` encode/decode and
   selection, `Page` seal/verify checksum, `Crc32c` laws — and
   `PageDiff.spliceSpans`, which is **mandatory, not
   OD-gated** (feasibility F-10: without it, §6.2.5/§6.2.7
   would be about the model's own splice, not the shipped
   one, and must not be described as being about redo). These
   tie P2's `validPrefix`, `lastCompletedCheckpoint`, meta
   selection, and the redo page-effect function to the shipped
   code. Stage 1 begins with the original port's
   de-privatisation sub-step (F-8): the codec helpers are
   currently `private` (22 markers in `LogRecord.lean`, 19 in
   `MetaPage.lean`, 25 in `Page.lean`); dropping the markers
   is visibility-only, no body changes, diff-verified.
3. **Argue the correspondence, in writing, per operation.**
   A correspondence inventory (model step ↔ implementation
   function ↔ design section), maintained in
   `Proofs/Correspondence.md`, covering: snapshot assignment
   (`DbInner.beginSnapshot`), publication (`Tx.commit` /
   `publishCommitted`), visibility (`VersionStore` walk vs
   §3.2's function — the walk's three outcomes, stop rules,
   and the hoisted self-deleter case), lock discipline
   (`LockManager` grant/wait/victim vs the model's
   acquire/deadlock steps), abort = ARIES undo (`Tx.rollback`,
   `Recovery` undo) **including the publish-aborted-without-
   undo path** (§3.1: observational equivalence to the model's
   atomic abort, argued per reader answer, for both paths),
   the agreement of ww predecessor relations despite the
   model's atomic removal of aborted versions (§3.3),
   read-path chain stability: the model's `get`/`scan` steps
   read a resolved version's overflow chain as one step,
   while the implementation resolves the version under the
   leaf latch and materialises the chain after releasing it —
   sound only because a resolved chain cannot be freed or
   reused underneath the reader, which since C++ commit
   `74364fc` is backed by the deferred-free rule (design `06`
   §3.4/§5.3): chains created by an aborting transaction are
   freed in `DbInner` only once no transaction active at the
   abort remains (all other chain-release sites were audited
   safe in that commit). This entry is argued, not
   machine-checked — the deferral is an implementation-
   lifetime mechanism with no observable semantics change, so
   there is no model behaviour to tie it to,
   checkpoint/truncation (`Checkpoint.runCheckpoint`,
   `LogManager.truncateBelow` vs the §5.1 bound — stated in
   the named-≤-actual form of §2), recovery
   (`Recovery.runRecovery`'s three passes vs §4.1's headline).
   Each entry states the claim and the evidence (code path,
   design section, and the ported C++ test suites that
   exercise it — the implementation's ~1.39 M-check suite,
   incl. the tree invariant checker, is empirical support, not
   proof).
4. **Two platform assumptions**, as in the original port:
   mutex/latch atomicity (a held `Std.BaseMutex`/`Condvar`
   critical section is one model step), and — if Stage 0's
   S0.6 decision adopts the recommendation — page write-back
   landed-or-absent (§4.1). Each is stated once as a
   ∀-quantified antecedent of the correspondence claim — not
   an axiom, and used by no model-internal proof.

### 5.2 The proven/unproven boundary (to be restated in TODO-PROOF.md)

- **Machine-checked:** P1 and P2-det about the model; the
  pure codec and splice ties of item 2; the falsification
  checks of §5.3 (the model *admits* a write-skew execution;
  the interposition and chained-interposition executions of
  the §3.3 record are *not* executions of the guarded model —
  their final writes are disabled by the FCW guard and take
  `abort` steps instead — and, by the Stage 0 search over
  guard-respecting executions, no tiny execution has a cycle
  escaping the §3.3 characterisation).
- **Argued, not machine-checked:** that the implementation's
  IO executions follow the model's steps (the correspondence
  inventory), including the named soft spots: the
  publish-aborted-without-undo path (§3.1), ww predecessor
  agreement around aborted versions (§3.3), and read-path
  chain stability under the deferred-free rule (§5.1 item 3).
  This is the same
  residual the original port carries as its three open
  checkboxes; it is named, not hidden.
- **Assumed:** the premise set of §1, mutex atomicity, and
  (pending S0.6) page write-back landed-or-absent (§5.1
  item 4). A4 in particular means: if the implementation
  deviates from the design semantics (a bug), the theorems
  still hold of the design and the deviation is a
  correspondence failure, to be found by testing/review — the
  ongoing test-suite port is exactly that check, and its
  findings feed back per Ryo's instruction.
- **Not claimed:** liveness (a transaction can wait forever if
  never granted and never chosen; the detector's fairness is
  not part of P1), performance, an unconditional proved
  "≥ 99 %" for P2 (§4.2's verbatim sentence), and the C++
  implementation (the theorems transfer to it only through the
  Lean port's own C++↔Lean correspondence, which is
  `PORTING.md`'s subject, not this plan's).

### 5.3 Falsification protocol (inherited from the original port)

If a stated claim turns out false *for the model*, do not
silently weaken it: pin an executable counterexample execution,
prove the strongest true restatement, and record both in
`TODO-PROOF.md` for Ryo's decision. This protocol was already
applied to this plan (§3.3 Forms A/B, §4.1's original form).
Stage 0 includes deliberate probes:

- (i) attempt the pure serializability statement — it must
  fail; the pinned write-skew execution is the regression
  artefact;
- (ii) attempt Form A (dangerous structures only) — against
  the *unguarded* model it must fail on the interposition
  2-cycle, and Form B (plus single-rw cycles only) on the
  chained 4-cycle; these two artefacts are the regression
  record of the pre-FCW design. Against the guarded model
  (the FCW guard of §3.1 in force), the same two executions
  must fail to be executions — the interposing writes are
  disabled and abort — and Form A itself is then *validated*,
  not just asserted, by exhaustive search over tiny
  guard-respecting executions (S0.4): every cycle in every
  searched execution contains a dangerous structure. Each
  pinned artefact is three-part: an
  execution term, a *computed* graph (via the `Bool` edge
  functions), and a proof that the computed cycle is a cycle
  in the relational sense (F-21);
- (iii) attempt P2 with "last completed checkpoint" read as
  "the checkpoint the meta page names" — the lagging-meta
  case (End durable, publish torn) is the expected
  counterexample that justifies the §4.1 reading. This probe
  needs a durable-state object, so Stage 0 carries a
  *minimal* writer/crash durable model (S0.6: `DurableState`
  + flush/crash steps, enough to exhibit End-durable /
  publish-torn) rather than waiting for Stage 4's full model
  (F-21).

---

## 6. Lemma decomposition

### 6.1 P1 (dependency order)

1. **Model basics.** Execution/state well-formedness; steps
   preserve: chain order by creation, creator/deleter written
   once (design invariants 1–2), at most one active
   creator/deleter at a chain head while its lock is held
   (invariant 4).
2. **Lock lemmas.** A version is created only by the lock
   holder; a superseding writer acquired the lock after the
   previous writer's terminal step; hence **version order per
   key agrees with creators' commit order** (for committed
   creators), and a deleter mark's transaction committed after
   the version's creator. With the FCW guard at the creation
   step this yields the named invariant of §3.1: **chain
   csn-monotonicity** — creator csns weakly decrease from
   head to tail along every key's chain, strictly across
   distinct creators. (**Correction (S2.2, 2026-12-06):**
   as first written, this item claimed the strict decrease
   over all adjacent pairs; that form was falsified at S2.2
   on the same-creator diagonal and the corrected form
   adopted — see §3.1's correction note.)
3. **Visibility = snapshot state.** Define `stateAt (csn)`
   (the fold of committed versions with `csn' ≤ csn`). Prove
   every `get`/`scan` label equals the §3.2 function, and the
   function equals `stateAt S(T)` overlaid with own writes.
   (The model's Theorem-A analogue; induction over executions
   with the §6.1.1 invariants.)
4. **Publication ordering.** If `csn(Ti) ≤ S(Tj)` then `Ti`'s
   commit step precedes `Tj`'s begin step; status lookups are
   consistent with the step order (publication is the
   linearization point); `dropOutcome` never changes any
   active transaction's §3.2 answers — the horizon lemma,
   stated for **both arms**: the committed arm by the
   `csn ≤ horizon` condition directly; the aborted arm because
   an aborted creator/deleter is invisible to every reader
   regardless of whether its outcome is remembered, with the
   arm's three side conditions carried as the step's
   preconditions (§3.1) and their *necessity* belonging to the
   correspondence argument (they mirror the implementation's
   rule for states the model collapses).
5. **Edge/commit-order facts.** ww and wr edges go from lower
   to higher `csn` — precisely: **(W)** `Ta →wr Tb` implies
   `csn(Ta) ≤ S(Tb)`; **(WW)** `Ta →ww Tb` implies
   `csn(Ta) < csn(Tb)` (from item 2, including the deleter-mark
   case). **(RW)** for an rw edge `Tb →rw Tc` with `Tb ≠ Tc`:
   `csn(Tc) > S(Tb)` — `Tc`'s version is the next after the one
   `Tb` observed, so had `csn(Tc) ≤ S(Tb)` held, the §3.2 walk
   would have reached `Tc`'s version (or stopped absent on
   its deleter) instead of returning the observed version; the
   proof must discharge the tombstone-absent, never-existed,
   and staged-overlay observation cases of §3.3 explicitly.
   **(FCW)** a ww edge `Ta →ww Tb` implies
   `csn(Ta) ≤ S(Tb)`: `Tb`'s `applyWrite` passed the FCW
   guard over the head version `Ta` created, and the guard is
   exactly the negation of `csn(Ta) > S(Tb)`. Equivalently,
   no interposition edge (§3.3) exists in any model
   execution; combined with (WW) it gives
   `csn(Ta) ≤ S(Tb) < csn(Tb)` — the predecessor's creator
   committed no later than the superseding transaction's
   snapshot, which is chain csn-monotonicity (§3.1) read
   edge-wise.
6. **Cycle theorem** (the Fekete-style argument; its closing
   step is the FCW guard, which the design has had since
   design `09` — before the adoption this step produced an
   interposition edge instead of a contradiction, §3.3). In
   any cycle, let `Tc` be the first committer (least `csn`
   on the cycle's vertex list). Its incoming edge is not ww
   (by (WW) the source would have smaller `csn`) and not wr
   (by (W) the source's `csn ≤ S(Tc) < csn(Tc)`), so it is
   `Tb →rw Tc`, and (RW) gives `S(Tb) < csn(Tc)`. The edge
   into `Tb` from `Ta` is: rw → the dangerous structure
   `Ta →rw Tb →rw Tc`, with `Tc` first among the three since
   it is first in the cycle (`Ta = Tc` allowed — the
   2-cycle); wr → contradiction (`csn(Ta) ≤ S(Tb) < csn(Tc)`
   by (W) and (RW), against `Tc`'s minimality); ww →
   contradiction (`csn(Ta) ≤ S(Tb) < csn(Tc)` by (FCW) and
   (RW), against `Tc`'s minimality). Hence every cycle
   contains a dangerous structure. ∎ (sketch — Stage 3 states
   it against the pinned definitions of S0.4/S0.5.)
7. **Classification.** Every dangerous structure is WriteSkew
   or ReadSkew by the §3.3 split (case analysis on the middle
   transaction's write set and read/write overlap).
   Non-vacuity exhibits, all pinned as computed artefacts:
   the design §2 write-skew execution; a ReadSkew-branch
   dangerous structure (located by the Stage 0 search or
   constructed in Stage 3 — the branch must be shown
   inhabited, not merely defined). The interposition 2-cycle
   and chained 4-cycle of §3.3 are pinned separately as
   *negative* artefacts: not executions of the guarded model.

### 6.2 P2 (dependency order)

1. **Codec ties** (§5.1 item 2): `decodeLogRecord ∘
   encodeLogRecord = id` on well-formed records; framing
   (length/CRC) implies the valid prefix is a prefix of
   records; `MetaPage` decode/selection round trips; page
   checksum seal/verify; `spliceSpans` applied-tie (mandatory,
   F-10). (Methods and several lemma *scripts* transfer from
   the original port's Stage 1; the Zeta formats differ — v2
   pages, the ARIES record set — so the lemmas are re-proved,
   not copied as proofs.) The segmented `validPrefix` of
   §4.1 (five stop conditions) is defined and proved a record
   prefix here (S1.4).
2. **Durability invariants.** Steps of the writer model
   preserve the F8 invariant, stated inductively over all
   steps including open/recovery: (i) at least one meta copy
   is valid; (ii) the copy `open` loaded from is never the
   next publish target; (iii) the retained log contains the
   EndCheckpoint of the last checkpoint that truncated. Plus
   the component rules: WAL rule (page durable ⇒ log durable
   past its page LSN); meta copies alternate by the
   other-copy rule; truncation deletes only segments wholly
   below the §5.1 bound computed from a durable EndCheckpoint,
   only after the meta naming the new log start is durable,
   and the carried log-start fact is the §2 form — named
   start ≤ actual first retained segment, and no record
   ≥ bound is ever deleted.
3. **Truncation safety.** From the bound's three terms: the
   retained prefix from `min(redoStart, B)` still contains
   every record redo needs; from the ATT term, every record
   undo of a snapshot loser needs; `B` itself survives for
   analysis. (§5.1's exactness argument, formalised.)
4. **Analysis correctness.** The scan from `B` (or the §6.5
   reconstruction scan) over the valid prefix yields the true
   ATT/DPT at the prefix end: a transaction is a loser iff it
   has records in the prefix and no Commit; its outcome
   (committing/committed) matches its records; the DPT's
   recLSNs are the true first-dirty LSNs.
5. **Redo = repeat history.** Applying the prefix's records
   in order (page-LSN-gated, FPI as full images) to the
   durable pages yields the pages the execution had produced
   at the prefix end. The load-bearing sub-lemma is the
   composition law: per-record physiological effects (span
   splices via the tied `spliceSpans`, FPI installs, CLR
   effects) compose to the *semantic* write effect of §4.1's
   `committedContentOfPrefix` — this is where the proof can
   fail if the design is wrong, and it is deliberately not
   definitional. Split into round-sized tasks (S4.4a/S4.4b).
6. **Undo correctness & termination.** Walking a loser's
   chain from its last record via prev-LSN/CLR undo-next
   reaches its first record (all ≥ the truncation bound, by
   3) and the CLR-compensated result removes exactly the
   loser's effects; nested top actions (split undo as tx-0
   redo-only) preserve completed structural work.
7. **Recovery = committed content.** Compose 4–6:
   `recover(d)`, read through visibility, equals
   `committedContentOfPrefix(validPrefix d)` whenever `open`
   succeeds (S4.6a); idempotence — `recover` of a durable
   state produced by a crashed recovery equals `recover` of
   the original (S4.6b; CLRs are records too, and 4–6 are
   stated over arbitrary valid prefixes, so this is
   corollary-shaped but listed separately because P2 says
   "any crash timing"); and the no-loss corollary of §4.3
   (S4.6c).
8. **Failure characterisation.** `open` fails on `d` iff
   event F (§4.1) — both directions: the ladder succeeds
   whenever a valid meta copy or a reconstructible log exists
   (constructive: the reconstruction of §6.5 rung 2, including
   the no-EndCheckpoint worst case), and fails only at rung 3
   in the conjunction form §4.1 states.
9. **Probability layer.** Per OD-P1: under Option A/C, the
   corollary that F is unreachable under the premises (from
   2's invariant: at any crash, at least one meta copy is
   valid and the retained log supports reconstruction — so
   rung 2 always applies) plus the window enumeration; under
   Option B, the measure bound over the chosen sample space,
   with the F-13 arithmetic and caveats.

### 6.3 Reuse from the original port

- **Architecture**: `Proofs/Model.lean`'s pattern (inductive
  `Step`, labels with observations, `Execution` as lists,
  platform assumption as antecedent) — copy the *design*,
  rewrite the content (Zeta's semantics differ: snapshot
  reads vs lock reads, waiting locks, publication csns).
- **Lemma libraries**: `Proofs/Bytes.lean` (byte split/join,
  load/store round trips), `Proofs/Crc.lean` (updateRange
  congruence/composition), the CRC test-vector method, and
  `Proofs/KeyOrder.lean` (`compareBytes` is the lexicographic
  order — Zeta uses the same key order) transfer with little
  change; both repos are Ryo's, same package name, so files
  can be copied and adapted (OD-P6). Calibration
  (feasibility §4): these files are worth perhaps 3–5k of the
  original's ~39k lines — the genuinely reusable part is
  small, and the effort estimate of §7 R3 is set accordingly.
- **Discipline**: the no-`sorry` rule, `#print axioms` audit
  (`Proofs/AxiomAudit.lean`) re-run each round, and the
  falsification protocol (§5.3) are adopted unchanged.
- **Not reusable**: the original port's Theorem A/B proofs
  themselves (different isolation semantics — ANSI RR with
  locking reads and phantoms vs SI with first-committer-wins;
  different WAL — no truncation, D8(b) rebuild vs ARIES with
  meta/truncation). Its Theorem B was a committed-prefix fold
  with the RHS *defined* as the fold; §4.1's semantic RHS
  (F-7) deliberately does not repeat that choice.

### 6.4 Lean technical approach

- Lean core only (the package has no Mathlib/Batteries
  dependency; the original port proved this sufficient).
  `Nat` for all counters (A3). Histories are `List Step`.
- **Finite representations and `Bool` predicates throughout**
  (F-4/F-20): model state components are association lists
  (§3.1); graph edges and validity predicates are `Bool`
  functions of lists, coerced to `Prop` where a proof needs
  them — never `Prop`s with `Decidable` instance arguments.
  This is what makes Stage 0's probes and searches compute.
- **Cycles as vertex lists** (F-1): a cycle is a nonempty
  `List TxId` with an adjacency predicate over consecutive
  pairs including wrap-around — list form makes the least-csn
  extraction (the cycle theorem's first step), the
  three-consecutive-vertices extraction, and the Stage 0 graph
  computations all concrete. A small hand-rolled graph layer
  (path concatenation/decomposition over lists, least-element
  extraction) is its own Stage 3 task (S3.1); the plan budgets
  it at original-port scale (1.5–3k lines) rather than zero.
- **No `partial def`** in model definitions (structural
  recursion / explicit folds only, so equation lemmas exist),
  and **no proof lemma may unfold a `partial def`** (F-18) —
  the implementation's `partial def`s (`Scanner.next`,
  buffer-pool/lock loops, tree descent) live on the
  argued-correspondence side of the boundary; unfolding one is
  exactly the original port's three-open-checkboxes failure
  mode, and it will be tempting at S4.4.
- A `Proofs` library target must be added to `lakefile.lean`
  (the original port had one; this repo's lakefile does not
  yet) — first task of Stage 0. **Import graph** (F-19):
  `Proofs` imports only the codec modules it ties
  (`JomoDB.LogRecord`, `JomoDB.MetaPage`, `JomoDB.Page`,
  `JomoDB.PageDiff`, `JomoDB.Crc32c`) by name, not the
  `JomoDB` root — the root transitively elaborates every
  `Type 1` structure and `partial def` in the implementation,
  which is harmless for soundness but costly for build time
  and couples the proof build to every implementation module.
  No universe problem arises for the theorems themselves: the
  model types are plain `Type` data and nothing in §3/§4
  needs `DbInner`.
- Environment lessons carried over from the original port:
  `crc32c` does not kernel-reduce (`decide` will not discharge
  it — use the symbolic table-entry method); range loops are
  `Std.Legacy.Range.forIn` (route through the `forIn_eq`
  simp set to `List.foldl` inductions); this toolchain has no
  `set` tactic and no `norm_num`.

---

## 7. Risks and open decisions

- **OD-P0 (headline decision) — the interposition exception.
  RESOLVED (2026-12-04/05): Ryo took option (ii), revisit the
  design.** §3.3 records the history: the design's rejection
  of first-committer-wins (OD-5) made the
  lost-update/interposition anomaly a third, independent
  exception beside write skew and read skew, and the
  strongest true form of P1 for that design was "every cycle
  contains a dangerous structure or an interposition edge".
  Ryo instead commissioned the FCW design study
  (design-mvcc/09-first-committer-wins.md) and adopted FCW
  with all of its recommendations OD-F1–F7; the change landed
  in C++ commit `ba5c32d`, on top of the chain-free race fix
  `74364fc` (a latent read-path race the FCW gate exposed;
  design `06` §3.4/§5.3). OD-5 is superseded, interposition
  is no longer legal, the interposition exception is
  withdrawn, and Theorem P1 is the commissioned
  dangerous-structures-only form (§3.3). The model's
  `applyWrite` carries the FCW guard (§3.1). (This decision
  replaced the original draft's OD-P4, whose framing ("the
  exception list could shrink to write skew alone") was
  falsified by semantics F1 for the pre-FCW design:
  interposition was independent of both skew shapes — it was
  eliminated by changing the design, not by shrinking the
  list.)
- **OD-P1 (main P2 decision) — the probability model.**
  §4.2's analysis: under the premises, the failure event is
  unreachable and the honest statement is probability 1
  within the model; no option yields an unconditional proved
  "≥ 99 %". Options: **A** deterministic + window enumeration
  (recommended), **B** exogenous `(p, q)` damage parameters
  with a formula bound (with the F-13 arithmetic and
  independence caveats of §4.2 attached), **C** folded into A
  (enumeration kept, measure dropped). Ryo's choice fixes
  what Stage 5 proves.
- **OD-P2 — how much correspondence to machine-check.**
  Baseline is now: pure codec ties **plus** the mandatory
  `spliceSpans` tie (§5.1 item 2, F-10). The remaining
  option: extend ties to the `VersionStore` visibility walk
  over an abstract chain (P1's §3.2 tie). That extension is
  real work and shrinks the argued-not-checked region;
  recommend: only if Stage 2 finishes early.
- **OD-P3 — streaming operations in the P1 model.**
  Recommend: model `stream_put` as `stage`/`applyWrite` (same
  lock, same publication; design `08` gives it put's
  semantics) and stream reads as `get`/`scan`; the one-open-
  stream exclusion is an API discipline with no isolation
  content. Alternative: omit streaming from the model and
  scope P1 to the four basic operations — weaker claim about
  the shipped API.
- **OD-P5 — status-outcome dropping in the model.**
  This plan's §3.1 already takes the faithful branch: both
  arms of rule 3 are modelled, with the collection-round
  bookkeeping the aborted arm needs. Alternative: model only
  the committed arm and carry the aborted arm as a
  correspondence obligation — simpler horizon lemma, but then
  the model's `dropOutcome` is not design §4.3's rule, and
  the gap must be argued where readers meet dropped aborted
  outcomes. Recommend the faithful version as written; the
  decision is put to Ryo at the S0.2 gate because it changes
  S0.3's model.
- **OD-P6 — copying original-port proof files.** Bytes/Crc/
  KeyOrder lemma files are Ryo's own code in `ryogrid/JomoDB`;
  recommend copy-and-adapt into this repo's `Proofs/` with a
  provenance note, rather than re-deriving.
- **OD-P7 — scope exclusions to confirm.** Liveness/fairness
  of the deadlock detector (victim *correctness* — the
  aborted transaction is in a real cycle and matches the
  `02` criteria — **is** in the model; that some victim is
  eventually chosen is not claimed), lock-timeout aborts
  modelled as nondeterministic aborts of waiting transactions
  (the timeout's wall-clock value has no semantic content),
  and vacuum's safety (it only touches versions no live
  snapshot can see — needed by §6.1.4's horizon lemma only
  through the drop rule, not through vacuum's own proof).
- **Risk R1 — the cycle characterisation's exact form.**
  This was the original draft's fatal spot: the Fekete step
  is historically fiddly (the literature itself needed the
  Cahill corrections), *and* the pre-FCW design was not SI,
  so the argument had to be re-derived and the headline
  weakened — until the FCW adoption (OD-P0) made the design
  SI-shaped again and restored the commissioned form
  (§3.3, §6.1.6). Mitigation: Stage 0 pins the form by
  exhaustive search over tiny executions (S0.4) *before* any
  proving, run with the FCW guard in force, with Forms A and
  B's falsifications (against the pre-FCW design) kept as the
  regression record; if the search finds a guard-respecting
  cycle escaping the commissioned form, the falsification
  protocol fires again in Stage 0, where it is cheap — not
  in Stage 3, where the original draft would have discovered
  it.
- **Risk R2 — model/implementation drift during the port.**
  The test-suite port is still running; a bug found there
  changes implementation behaviour, not the design. Per
  Ryo's instruction the proof reflects fixes after the fact;
  the correspondence inventory (§5.1 item 3) is the place
  drift would surface, and it is reviewed at each stage gate.
- **Risk R3 — size.** Planning figure: **55–75k lines**
  (feasibility F-16), calibrated on the original effort —
  ~39k lines and a 2,091-line TODO for two theorems about a
  strictly simpler system (no graph theory, no cycle argument,
  no truncation, no meta ladder, no checkpoint snapshots),
  of which only ~3–5k lines of lemma libraries transfer.
  Stage 3 alone is an original-theorem-sized effort; Stage 4
  is at least the original's Theorem B. (The FCW adoption
  simplifies Stage 3 — the cycle argument is again the
  standard Fekete closing step, with no interposition case
  split, and §6.1.5's (IP) fact collapses into the (FCW)
  guard fact — but the planning figure is left unchanged; no
  new estimate is claimed.) The stage gates in §8
  exist so Ryo can stop or re-scope at each boundary with the
  proven/unproven state written down; Stages 0–3 (P1 complete)
  are the first deliverable unit, and Stage 4's commitment is
  sequential after them (§8).

---

## 8. Task list

The full task list lives in `TODO-PROOF.md` and is
authoritative; this section is the stage map. Commit-sized
tasks, in dependency order; `[parallel]` marks tasks that can
run concurrently with their neighbours. Stage gates: a stage
closes with the axiom audit (`#print axioms`) re-run and the
boundary statement (§5.2) refreshed in `TODO-PROOF.md`.

- **Stage 0 — statement formalisation and form pinning.**
  Setup and import graph (S0.1); the OD decision gate
  **before** the model tasks it affects (S0.2, per F-22 —
  OD-P5 changes the model, OD-P2 changes Stage 1/4 scoping);
  model core with finite representations and the FCW guard
  (S0.3); the
  cycle-form pinning search (run with the guard in force)
  and falsification probes (S0.4);
  P1 stated (S0.5); the minimal durable model, the torn-page
  decision, P2 stated, the lagging-meta probe (S0.6–S0.7).
- **Stage 1 — pure ties** [parallel with Stage 2].
  De-privatisation (S1.1); Bytes/Crc libraries (S1.2);
  LogRecord ties (S1.3); segmented `validPrefix` (S1.4);
  MetaPage/Page ties (S1.5); the mandatory `spliceSpans` tie
  (S1.6).
- **Stage 2 — P1 model invariants.** Well-formedness (S2.1);
  lock/version-order (S2.2); visibility = `stateAt` (S2.3);
  publication ordering + two-armed horizon lemma (S2.4).
  Gate 2 freezes the P1 model: Stage 4's durable model work
  (S4.1) must not freeze before this gate, because P2's model
  reuses P1's content/status machinery (F-17).
- **Stage 3 — P1 graph theorem.** Graph layer (S3.1);
  edge/commit-order facts (S3.2); cycle theorem (S3.3);
  classification + exhibits (S3.4); optional form-2 corollary
  (S3.5, droppable). **Gate 3 closes the first deliverable
  unit (Stages 0–3): P1 complete, audited, boundary written.**
- **Stage 4 — P2 recovery correctness** (commitment
  sequential after Gate 3's review). Durability invariants
  (S4.1); truncation safety (S4.2); analysis (S4.3); redo,
  split (S4.4a/S4.4b); undo (S4.5); recovery = committed
  content, split (S4.6a/S4.6b/S4.6c); failure characterisation
  (S4.7).
- **Stage 5 — probability layer + correspondence.**
  Probability deliverable per OD-P1 (S5.1); correspondence
  inventory complete (S5.2); final audit and boundary
  (S5.3), including the verbatim no-unconditional-99 %
  sentence.

---

## 9. Revision record (2026-12-04)

How the two reviews were resolved. Semantics review wins on
semantic questions, feasibility review on Lean-execution
questions, per the revision brief.

**Semantics review.**
- F1 (critical) — accepted in full. Interposition added as the
  third anomaly shape (§2, §3.3); Theorem P1 restated;
  §6.1.6's argument re-derived without first-committer-wins;
  OD-P4 replaced by OD-P0. One refinement beyond the review's
  letter: the review's required restatement ("dangerous
  structure or an interposition *cycle*") is made precise at
  the level of the interposition **edge**, because the
  single-rw reading of "interposition cycle" is itself
  falsified by the chained 4-cycle of §3.3 (Form B). The
  2-cycle is retained as the canonical minimal exhibit, and
  the proof sketch (§6.1.6) goes through for the edge form:
  the ww case of the first-committer argument *produces* an
  interposition edge directly.
- F2 — accepted: `Tc ≠ Ta` dropped (§3.3).
- F3 — accepted: §3.2 rewritten with the hoisted self-deleter
  test; §2's summary reworded to match; the landed Lean
  `VersionStore` port already implements this order.
- F4 — accepted in the (a)+(b) split: the aborted arm is
  modelled with its three side conditions and the minimal
  collection-round state (§3.1, §6.1.4); the
  publish-aborted-without-undo path is scoped as a
  correspondence obligation with its cost named (§3.1, §5.1
  item 3, §5.2), since the model's atomic-erasure abort
  cannot represent the implementation's intermediate state.
- F5 — accepted: rw edges defined for tombstone-absent and
  never-visible observations (§3.3); (RW) in §6.1.5 must
  discharge those cases.
- F7/F9 (critical) — accepted: headline and corollary swapped
  (§4.1, §4.3); the single definition is
  `committedContentOfPrefix` over the full prefix (§6.2.7
  retargeted).
- F8 — accepted: the unreachability argument restated as an
  inductive invariant over all steps including recovery
  (§4.2, §6.2.2); the log-start invariant weakened to
  named ≤ actual (§2, §6.2.2); F and §6.2's iff absorb the
  §6.5 no-EndCheckpoint worst case (§4.1).

**Feasibility review.**
- F-1 — cycles as vertex lists; graph layer is its own task
  (S3.1), budgeted (§6.4).
- F-2 — the dangerous-structure form is pinned in Stage 0 by
  exhaustive search (S0.4) — now merged with semantics F1's
  requirement to re-run the cycle argument from scratch: the
  search validates the *surviving* form (dangerous structure
  or interposition edge), with Forms A/B as falsified
  artefacts.
- F-3 — form 2 demoted to an optional, droppable corollary
  (§3.3, S3.5).
- F-4/F-20 — finite association-list representations and
  `Bool`-valued predicates throughout (§3.1, §6.4);
  `deadlockAbort`'s side condition is a finite check.
- F-5 — §3.4(i) reworded: bounds give decidability in
  principle; real searches are tiny.
- F-6 — the graph is a function of the execution (§3.3).
- F-7 — the P2 right-hand side is defined semantically
  (§4.1), converging with semantics F7/F9.
- F-8 — de-privatisation is an explicit Stage 1 sub-step
  (S1.1) with marker counts.
- F-9 — §4.1 states `open`/`recover` are model functions.
- F-10 — the `spliceSpans` tie is mandatory (§5.1, S1.6);
  OD-P2 reduced to the visibility-walk extension.
- F-11 — torn data pages decided in Stage 0 (S0.6) against
  `recovery.cpp`'s fetch-failure paths; recommendation
  recorded (§4.1).
- F-12 — `validPrefix` is defined over the segmented byte
  model with the five stop conditions (S1.4); no flattening
  gap.
- F-13 — Option B's arithmetic corrected (leading term
  `q³`-shaped; rung 2 reconstructs after two losses) and its
  independence caveat stated (§4.2).
- F-14 — Option C's "equivalently" removed; the measure is
  dropped, the window enumeration kept (§4.2).
- F-15 — the verbatim sentence stands in §4.2 and is required
  in S5.3's boundary statement.
- F-16 — R3 carries the numeric planning figure (55–75k
  lines) with the calibration (§7).
- F-17 — S3.2/S4.4/S4.6 split into round-sized tasks (now
  S3.1–S3.5, S4.4a/b, S4.6a/b/c); Stages 0–3 re-gated as the
  first deliverable unit; Stage 4's model freeze sequenced
  after Gate 2 (§8).
- F-18 — `partial def` banned in model definitions and in
  lemma unfoldings (§6.4).
- F-19 — narrow codec-module imports decided in S0.1 (§6.4).
- F-21 — the lagging-meta probe is made completable in
  Stage 0 by pulling a minimal writer/crash durable model
  into S0.6 (the review's first option).
- F-22 — the OD decision gate (S0.2) sits before the model
  core (S0.3).

**Post-revision update (2026-12-05).** The F1 resolution
above was overtaken by a design change, not by a further
review: Ryo resolved OD-P0 by adopting first-committer-wins
(design `09`; C++ commits `74364fc` — the chain-free race
fix the FCW gate exposed — and `ba5c32d` — FCW itself, OD-5
superseded). The interposition exception the F1 resolution
introduced is withdrawn; Theorem P1 is again the
commissioned Form A; the model's `applyWrite` carries the
FCW guard and §3.1 states the chain csn-monotonicity
invariant the guard buys; §5.1 item 3 gains the read-path
chain-stability correspondence entry backed by `74364fc`'s
deferred-free rule. The F1/F-2 record above stands as the
history of how the plan reached that point. Effort figures
are unchanged (§7 R3 notes the Stage 3 simplification
without re-estimating).

*End of plan. Decisions OD-P1–OD-P7 (§7) remain Ryo's
(OD-P0 is resolved, §7); the
recommended options are marked. Nothing in this plan modifies
the implementation; any implementation change the proof work
turns out to need (e.g. dropping a `private` marker for proof
visibility, as the original port did in its Rounds 1–2) is
proposed in TODO-PROOF.md and made only with review.*
