# 09. First-Committer-Wins: A Design Study

This document studies one change: adopting **first-committer-wins**
(FCW) — also called first-updater-wins — as the write-write conflict
rule, replacing the current rule under which a writer that holds a
key's exclusive lock supersedes the newest version of the key
unconditionally. It is a study, not a decision. It specifies the
change precisely enough to implement from, prices it, and lists
every point the existing documents leave unspecified as a numbered
open decision (OD-F1…OD-F7, section 9) with options, trade-offs,
and a recommendation marked as a recommendation only. Nothing in
the other design documents changes unless and until the owner
adopts FCW; section 7.3 lists the edits adoption would then make.

Why the question is open at all: `01-mvcc-2pl.md` section 2 states
the current contract plainly — `Put` and `Delete` act on the
**latest** state of the key, not on the writer's snapshot, so if
`T` read `k = 10`, another transaction then committed `k = 100`,
and `T` writes the `11` it derived from its snapshot, `11` becomes
the newest version and later readers never see the `100`. This
*interposition* is deliberate today: `01` section 11, OD-5,
rejected first-updater-wins because the commission's
deadlock-detection requirement presupposes waiting locks, and
blocking preserves the "the lock decides" mental model. The cost
of that choice has since been priced by the proof work in `lean/`:
the serializability theorem for this design cannot be stated in
its commissioned form ("every cycle in the serialization graph
contains a dangerous structure"). Interposition produces cycles
whose only anomaly is a **ww edge `Ti →ww Tj` with
`csn(Ti) > S(Tj)`** — a version written by `Tj` superseding one
whose creator committed after `Tj`'s snapshot — so the theorem
needs an "interposition edge" exception next to snapshot
isolation's write/read skew (`lean/PROOF-PLAN.md` sections 1 and
3). FCW is exactly the rule that makes such an edge unproducible.
Section 8 states the effect on the proof; the rest of the document
is about the database, not the theorem.

Sibling documents: `01-mvcc-2pl.md` (the semantics this change
amends — sections 2, 5, 6, and OD-5), `02-deadlock-detection.md`
(the abort taxonomy the change reuses), `05-vacuum-and-fsm.md`
(retention, checked in section 4.3), `06-overflow-storage.md`
(chains, checked in section 4.4), `07-memory-limit-and-spill.md`
(staging and commit-phase application, sections 2.4 and 3.2 here),
`08-streaming-api.md` (the `stream_put` check point, section 2.5).

## 1. The rule, in one paragraph

When a transaction `T` applies a write to a key — a `Put`
inserting a new head version, a `Put` overwriting its own version,
or a `Delete` marking the head — it first tests the chain head it
is about to supersede or mark, as read under the key's exclusive
lock. If the head's creator is another transaction that
**committed with `csn > S(T)`**, the write conflicts: `T` aborts
immediately, with the same error and the same procedure as a
deadlock-victim abort. A second, separable test covers the head's
deleter mark (section 2.2); whether it is part of the rule is
OD-F2. Everything else — waiting locks, snapshot reads, the WAL,
recovery — is untouched (section 5). The rule is the classical
snapshot-isolation first-committer-wins: of two transactions that
write the same key with overlapping lifetimes, the one that
commits first wins, and the other aborts rather than silently
superseding a version its snapshot never saw.

## 2. The check

### 2.1 What is tested

The test input is the head state the apply paths already read:
`Tree::HeadState` (`src/tree/tree.hpp`; produced by
`Tree::head_state`, `src/tree/tree.cpp`), which carries the head
cell's `creator` and `deleter` transaction IDs. Both apply paths
obtain it under the key's exclusive lock — `apply_put`
(`src/core/tx.cpp`) right at its start, `apply_delete`
(`src/core/tx.cpp`) likewise — and the lock is what makes the
reading meaningful: the head cannot change between the read and
the write that follows it (`01` section 5.3's premise).

The **creator arm** of the check is:

```
conflict(T, head)  ⇔  head.exists
                   ∧  head.creator ≠ T
                   ∧  status(head.creator) = committed@csn
                   ∧  csn > S(T)
```

where `status(x)` is the status table's answer
(`DbInner::status_of`, `src/core/db_inner.hpp`) and `S(T)` is the
transaction's snapshot (`TxState::snapshot`, assigned once at
`Db::begin` by `DbInner::begin_snapshot`). The check needs the raw
`TxStatus`, not the boolean of `committed_by`
(`src/tx/version_store.cpp`): `committed_by` answers "committed at
or before the snapshot" and returns false alike for active,
aborted, and committed-after, while the check must distinguish
exactly the committed-after case from the other two (section 2.3).

Two consequences of the definition are worth stating. A head
committed at or before `S(T)` passes — that is the ordinary,
uncontended supersede, and it is the common case. And a
transaction whose snapshot is current (`S(T)` equal to the latest
commit sequence) can never conflict: FCW costs a writer only the
staleness of its own snapshot.

### 2.2 The deleter dimension

The head cell can also carry a deleter mark: some transaction
deleted this version, and if that deleter committed, the key is
absent in the latest state. The **deleter arm** is the symmetric
test:

```
conflict(T, head)  ⇔  head.deleter ≠ 0
                   ∧  head.deleter ≠ T
                   ∧  status(head.deleter) = committed@csn
                   ∧  csn > S(T)                      (Put only)
```

The scenario it governs is **resurrection**. `T` reads `k` and
sees its snapshot value. `U` deletes `k` and commits, with
`csn(U) > S(T)`. `T` then writes `k` — a value derived from what
it read. Today (`01` section 5.3, last table row) the `Put`
inserts a new head over the tombstone: the key comes back, and
`U`'s committed delete is silently lost to every later reader —
the mirror image of the section 2 lost update, with the delete as
the lost write. With the deleter arm, `T`'s `Put` conflicts and
`T` aborts.

The arm is `Put`-only, for a mechanical reason: `apply_delete`
already returns `Error::NotFound` for any head with
`deleter ≠ 0`, so a `Delete` never reaches a mark over a
tombstone. One ordering sub-question remains for `Delete`: if the
head's *creator* committed after `S(T)` and the head also carries
a committed deleter mark, today's answer is `NotFound` (the key
is absent in the latest state). Running the creator arm first
would abort `T` instead — the conservative reading, since the key
saw committed write activity after `T`'s snapshot. Section 9,
OD-F2, covers the deleter arm and this ordering together.

Whether the deleter arm matters to the proof depends on how the
model classifies a `Put` over a post-snapshot tombstone. If
`Delete` is a write operation in the model's operation set — it
is, in `lean/PROOF-PLAN.md`'s — then the resurrection above
produces an edge from the deleter to `T` of the same shape the
creator arm exists to exclude, and omitting the arm would keep an
interposition-shaped exception alive in deleter clothing. This is
stated as a model-dependent expectation, not a proved fact; if
OD-F2 goes the exclusion way, the proof round's Stage 0
exhaustive search is where the classification gets pinned.

### 2.3 Which head states are reachable under the lock

The check's correctness rests on a small claim: by the time `T`
holds the key's exclusive lock and reads the head, the head's
creator and deleter can only be in a few of the status table's
states. The argument is the abort/lock protocol's, and it is the
same argument that makes `01` section 5.3's writer's-view table
exhaustive.

- **Own versions pass by construction.** `head.creator == T` is
  `apply_put`'s existing `overwrite_own` case (and the
  self-deleted row of the 5.3 table); `head.deleter == T` on an
  own head is the same transaction re-writing a key it deleted.
  Neither is a conflict — a transaction always sees its own
  writes. (A non-own deleter on an own head is unreachable: the
  deleter field is written only under the lock, and `T` has held
  the lock continuously since it created the head.)
- **An active non-own creator or deleter is unreachable.** Both
  fields are written only by the lock holder (`insert_version` and
  `mark_head_deleted` are called only from the apply paths, under
  the lock; recovery is not concurrent with transactions). For
  another transaction's mark to be the head when `T` acquires the
  lock, that transaction must already have released the lock,
  which happens only at its terminal transition. Commit publishes
  its outcome (`DbInner::publish_committed`, after the Commit
  record's flush) before the terminal transition releases locks;
  abort publishes (`publish_aborted`) only after its undo has
  fully run. So under the lock, a non-own creator/deleter is
  never observed mid-flight: it is committed, aborted, or unknown.
- **An aborted creator is reachable in exactly one case, and is
  not a conflict.** The normal abort undoes the transaction's
  writes before publishing and before releasing locks, so an
  aborted creator's cell is physically gone before any other
  writer can hold the lock. The single exception is commit
  phase 1's I/O failure (`07` section 7.3), which publishes the
  aborted outcome *without* undo; those versions stay in the chain
  under the aborted status entry's protection until vacuum
  collects them (`05` section 4, rule 3). A writer can therefore
  meet an aborted head creator — and must be allowed to supersede
  it: the version is invisible to every snapshot, superseding it
  is today's behaviour, and treating aborted as a conflict would
  make the key unwritable until vacuum happens to pass. The
  check's `committed@csn` requirement already excludes this case;
  no special-casing is needed, but the case is why the check
  cannot be written as "not `committed_by`".
- **Unknown reads as committed at 0, and passes.** A creator with
  no status entry — a version recovered from disk, whose creator
  committed before the previous shutdown — resolves as committed
  at sequence 0 (`01` section 4.3), and `0 <= S(T)` for every
  `T`. Pre-existing data is therefore never a conflict source,
  including databases written before FCW existed (section 4.4).

Summarised, for a head read under the lock by writer `T`:

| Head state | Verdict |
|---|---|
| No chain | pass (insert) |
| Creator = `T` (deleter 0 or `T`) | pass (own version) |
| Creator committed, `csn <= S(T)`, deleter 0 | pass (ordinary supersede) |
| Creator committed, `csn > S(T)` | **conflict** (creator arm) |
| Creator aborted (phase-1-I/O-failure residue only) | pass |
| Creator unknown (committed at 0) | pass |
| Deleter committed, `csn <= S(T)` | pass (key already deleted at `T`'s snapshot) |
| Deleter committed, `csn > S(T)` | **conflict** iff the deleter arm is adopted (OD-F2); pass otherwise (resurrection) |

### 2.4 Where the check lives, and the apply points

One placement covers every write path: a single helper in
`src/core/tx.cpp`, beside the apply paths, taking the `TxState`
and the already-read `Tree::HeadState` and returning an
`ErrorState` when the check fires. It is called from exactly two
places:

- **`apply_put`**, after the `head_state` read and **before** the
  value-conversion step and before any write-set entry is pushed.
  The ordering matters: the conversion (`06` section 3.4) writes
  an overflow chain and a cell rewrite under its own write-set
  entry, and a conflict discovered after it would have to be
  undone like any other partial write. Checking first makes a
  conflicted `Put` an operation that applied nothing — no WAL
  records, no chains, nothing for the abort to undo on this key.
- **`apply_delete`**, after the `head_state` read and before the
  `kDeleteMark` write-set entry is pushed (and, per OD-F2's
  ordering question, possibly before the `NotFound` return).

Because both immediate and deferred application funnel through
these two functions, the placement decides the timing question
for every path at once:

- **Immediate application** (`Tx::put` / `Tx::delete_` with a
  memory-staged entry) calls `apply_put` / `apply_delete` inside
  the operation, so the check runs at operation time, under the
  lock acquired moments earlier.
- **Deferred application** is the subtle case. A spill-staged or
  contagion-deferred entry is applied only in commit phase 1, by
  `apply_deferred_entries` (`src/core/tx.cpp`), through the same
  two functions — so the check re-runs there automatically. It
  must: for a deferred entry, no head read happened at call time
  at all (`Tx::put` stages, locks, and returns), and the head the
  commit phase meets can already have been a post-snapshot commit
  *at call time* — `U` committed `k = 100` after `T` began but
  before `T`'s `put` call; `T`'s lock acquisition does not wait
  (nobody holds the lock) and nothing at call time notices. Only
  the commit-phase application sees the head. What cannot happen
  is the head moving *between* call time and commit for reasons
  other than `T`'s own writes: the lock is acquired at call time
  and held to the terminal transition, so the only heads the
  commit phase can meet are the ones that were there at call time
  plus the results of `T`'s own earlier entries in the same phase
  (applied in operation order; own versions pass). A commit-phase
  conflict therefore reports a staleness that existed since the
  call — it is not a new race. Its consequence is governed by
  `07` section 7.3's existing commit-failure rules: a conflict is
  a non-I/O failure, so the commit takes the ordinary abort path
  (undo what the phase applied, publish aborted) and `commit()`
  returns `Error::TxAborted`.
- Whether deferred entries *additionally* get a fail-fast
  pre-check at call time is OD-F1; the check in the apply paths
  is the authoritative one under either option.

### 2.5 `stream_put`: open, finish, or both

`Tx::stream_put` (`src/core/tx.cpp`) acquires the key's exclusive
lock at open and holds it until the transaction's terminal
transition; `PutStream::finish()` then installs the assembled
value by staging an entry and calling `apply_put`. Two facts
decide the shape:

- Between open and finish, the head cannot move except by `T`
  itself — the lock is held throughout, and `08`'s stream
  exclusions forbid a same-key `put` / `delete_` by `T` while the
  stream is open. A check run at open therefore still holds at
  finish; the `apply_put` call inside `finish()` re-running the
  check (it does, by the placement of section 2.4) is a backstop
  that cannot fire.
- A check run *only* at finish discovers the conflict after the
  caller has streamed the entire value — potentially gigabytes
  (`08` section 2) — and after the library has written the
  overflow chain. Failing at open costs one `head_state` read
  under the just-acquired lock and no chain pages at all.

The study's shape is therefore: an explicit check at open (a
`head_state` read that `stream_put` does not perform today, plus
the shared helper), with the finish-time re-check inherited from
`apply_put` as a no-cost backstop. OD-F3 records the alternatives.

## 3. Abort semantics on conflict

### 3.1 The conflict abort is the lock-failure abort

When the check fires, the transaction aborts **immediately and
wholly**, by the exact path a lock failure takes today:

- `apply_put` / `apply_delete` returns
  `ErrorState{Error::TxAborted}`. `Tx::put` already aborts on any
  apply error (the M3 rule); `Tx::delete_` aborts on any apply
  error other than `NotFound` — the conflict error is a distinct
  value, so it is not swallowed by the `NotFound` carve-out.
  `PutStream::finish` and commit phase 1 likewise already abort
  on an apply failure (section 2.4). No call site needs a new
  control flow; the abort is `abort_transaction`, which appends
  the Abort record, undoes the write set newest-first with CLRs,
  publishes the aborted outcome after undo, and releases the
  locks.
- **Already-applied writes of the same transaction need no new
  handling**: they are undone by the ordinary abort, exactly as
  when a later operation in the transaction hits a deadlock
  victimisation today. The conflicting operation itself applied
  nothing (section 2.4's ordering), so the undo set is precisely
  the transaction's earlier operations.
- The error is `Error::TxAborted` — the taxonomy `02` already
  uses for every conflict-driven abort (deadlock victim, lock-wait
  timeout), whose header comment reads "the transaction was
  rolled back". No new enumerator is proposed in the base shape;
  OD-F5 records the alternative.

The alternative shape — failing only the operation and letting
the transaction continue, the way `Delete`'s `NotFound` behaves —
is OD-F6. It is not the base shape: a transaction that continues
after a lost-update conflict proceeds on the premise its aborted
write was meant to defend, and the proof's write step becomes a
branch instead of an abort.

### 3.2 The headline compatibility effect

This is the change a host program can observe, and it is the main
thing adoption asks of applications:

> **`put`, `delete_`, `stream_put`, and `commit` can now return
> `Error::TxAborted` in ordinary contention** — no deadlock, no
> timeout, no failure of any kind — whenever the transaction's
> snapshot predates another transaction's committed write to the
> same key.

Today `TxAborted` from a write means the lock manager gave up
(deadlock or timeout). Under FCW it additionally means "someone
committed this key after you began; retry with a fresh snapshot".
The retry burden moves to the application: a host that wants the
write to land must re-run the whole transaction (re-reading under
the new snapshot — re-issuing the same writes blindly would just
be the interposition FCW exists to prevent). Hosts that never
retry and treat `TxAborted` as fatal see strictly more failures
under contention than today, where the same interleaving waits
and then succeeds. This is a behavioural change inside an
unchanged API signature and an unchanged error taxonomy — the
public header does not change — but it is a real contract change,
and `01` section 2's rewrite (section 7.3) is where it would be
stated.

## 4. The new invariant, and what it does to the subsystems

### 4.1 Statement

Under FCW, for every key, the committed versions in its logical
chain are ordered by commit sequence: **walking the chain from
newest to oldest, the creators' commit sequences strictly
decrease.** Equivalently, no committed version ever sits above a
version whose creator committed later than it.

### 4.2 Argument

Inserts into a key's chain are serialised by the key's exclusive
lock, so it suffices to check one insert. When `T` inserts a new
head over the surviving head `v`: if `v`'s creator committed, the
check gives `csn(creator(v)) <= S(T)`. `T` itself, if it commits,
commits after its snapshot was taken, so
`csn(T) > S(T) >= csn(creator(v))` — the new head's creator csn
exceeds the superseded version's, which is the invariant for the
new top pair; pairs below are untouched. Overwriting an own
version inserts nothing. A version whose creator aborts is
removed by undo before any other writer can insert over it
(section 2.3), except the phase-1-I/O-failure residue, whose
versions never become visible and are collected by vacuum; the
invariant is stated for committed versions, and the residue is
invisible to every reader, so it cannot falsify any consequence
drawn below. The deleter arm (if adopted) extends the same
monotonicity to marks: a deleter that commits does so with
`csn > S(deleter) >= csn(creator of the marked head)`.

### 4.3 Consequences, per subsystem

- **VersionStore visibility — no mechanical change.** The walk of
  `01` section 5.1 tests each version independently and never
  assumed an order; it stays correct, merely over a better-ordered
  chain. Monotonicity would license an optimisation (once the
  walk passes a version whose creator committed at or before the
  snapshot, no older creator can fail the creator test) — it is
  noted here as available, not proposed: the walk's cost is
  already proportional to the versions it must pass, and the
  deleter test still has to run per version.
- **Vacuum — no mechanical change.** Retention (`05` section 4)
  is horizon-based: a version is collectable when no live snapshot
  at or above the horizon `H` can resolve to it, decided per
  version from its creator/deleter status. Today's rules already
  tolerate arbitrary creator order in a chain — they have to,
  because interposition produces out-of-order chains — so a
  monotone chain is a special case the existing rules handle
  unchanged. Monotonicity makes no version collectable earlier
  and none retained longer.
- **Recovery — no mechanical change.** ARIES redo/undo (`04`)
  work from page images, the ATT, and per-transaction log chains;
  nothing in analysis, redo, or undo consults the relative commit
  order of two transactions' versions of a key. The check is a
  runtime concurrency rule, not a persisted property: no WAL
  record, page field, or meta field encodes it, and recovery
  never re-runs it. A loser's undo (erase its inserted version,
  clear its deleter mark, `04` section 6.3) is well-defined
  whether or not FCW would have admitted the loser's write —
  which is also why databases written before adoption, whose
  chains may be non-monotone, open and recover unchanged.
- **Spill batches — the check is leaf-local; verified.** The
  check reads only the head cell. The head is always in-leaf:
  `01` sections 3.1 and 5.3 state it, and the mechanism keeps it
  so — `Tree::insert_version` (`src/tree/tree.cpp`) evaluates the
  spill rule before inserting and protects the head slot, spilling
  only versions below the head, and `head_state` reads only the
  leaf page. Batches hold strictly older versions, which the check
  never consults. FCW therefore adds no batch reads, no batch
  writes, and no change to the spill rule or to batch-resident
  undo (which already compensates by batch copy for versions a
  later insert spilled).

## 5. What does not change

- **Lock manager and deadlock detection** (`02`): untouched. The
  check runs after the lock is granted, while holding it; it
  never runs while waiting, adds no wait-for edges, and its
  aborts are not victim selections. Deadlock aborts and timeouts
  keep their current frequency drivers; FCW aborts are an
  additional, independent outcome of the apply step.
- **Snapshot reads**: `Get`, `ScanRange`, `stream_get`,
  `stream_scan_range` are untouched. `S(T)` is still assigned at
  `Db::begin`; read-your-own-writes and the staged overlay
  (`07` section 7.2) are untouched — a transaction's reads of its
  own writes never pass through the check.
- **WAL, checkpoint, meta page** (`03`): no new record type, no
  format change. A conflict abort writes exactly the records any
  abort at that point writes (Abort, CLRs for the operations
  already applied, End). The conflicting operation writes none.
- **Recovery** (`04`): unchanged, per section 4.3.
- **Vacuum and the FSM** (`05`): unchanged, per section 4.3.
- **Overflow storage** (`06`): unchanged. The check runs before
  the one place a `Put` creates chains speculatively (the
  conversion), so FCW strictly reduces wasted chain writes
  relative to a check placed later.
- **Memory limit and spill** (`07`): unchanged. Deferred entries
  use the existing commit-phase machinery; a conflict there is an
  ordinary non-I/O commit-phase failure under `07` section 7.3.
- **Streaming** (`08`): unchanged except, if OD-F3 adopts it, the
  open-time head read in `stream_put`. The one-stream rule,
  chain assembly, and error discipline are untouched.
- **Public API and error taxonomy**: no signature changes; no new
  `Error` enumerator in the base shape (OD-F5). The configuration
  surface is unchanged in the base shape; whether FCW gets a
  toggle key is OD-F4.

## 6. Cost

### 6.1 The check itself

Negligible, by construction. `apply_put` and `apply_delete`
already pay for `head_state` (a tree descent and a leaf read) on
every application. The check adds one `status_of` lookup — a
short critical section under the status-table mutex, the same
lookup `committed_by` performs per cell on every snapshot read —
and two integer comparisons. No extra page access, no WAL bytes,
no allocation. Against the cost of the write it guards (page
changes, physiological Update records, possible chains and
splits), the check is not measurable; no benchmark is expected to
move on uncontended or disjoint-key workloads.

### 6.2 Contention behaviour

The real cost is behavioural, and it is the mirror of section
3.2. Today, write-write contention on a key is resolved by
waiting: the second writer blocks, then succeeds against the new
head. Throughput degrades gracefully and no work is discarded.
Under FCW, the subset of that contention where the waiter's
snapshot predates the holder's commit — in a busy system, most
of it, since a transaction that waited usually began before the
holder committed — becomes abort-and-retry: the waiter's work on
*all* keys is discarded, not just the conflicting write, and the
retry re-executes the whole transaction. Three expectations
follow, stated qualitatively because the current bench suite has
no workload of this shape to measure against:

- **Read-modify-write on hot keys** becomes retry-bound. With
  immediate retry under a fresh snapshot, the retry passes the
  check (its snapshot now covers the conflicting commit) unless a
  third transaction commits the key in between; under a steady
  stream of committers to one key, a long transaction can lose
  repeatedly. There is no starvation guarantee — the same is true
  of deadlock victimisation today, but FCW makes the losing
  condition far more common on hot keys.
- **Blind writes are not exempt.** A transaction that never read
  the key still aborts if the key moved after `S(T)`. This is the
  classical FCW false positive, and the workload most exposed to
  it is the long-lived transaction: begin, wait on something
  outside the database, then write. Its snapshot is old, so its
  first write to any actively-written key conflicts. (Whether
  the snapshot rule itself should bend for such transactions is
  OD-F7; the base shape keeps `S(T)` as is.)
- **Disjoint-key and read-mostly workloads are unaffected**: no
  shared key, no conflict; readers never abort under either rule.

Adoption should come with a bench addition — a same-key
read-modify-write workload at several concurrency levels,
reporting abort rate alongside throughput — since the existing
benches cannot show the regression or its absence. Writing that
bench is part of the implementation delta (section 7.2), not of
this study.

## 7. Implementation delta

### 7.1 Code

The change is small and localised; estimates include the code
base's comment discipline.

| File | Change | Size |
|---|---|---|
| `src/core/tx.cpp` | New `check_write_conflict(state, head_state)` helper (creator arm; deleter arm per OD-F2), with the section 2.3 reachability argument as its comment | ~40–60 lines |
| `src/core/tx.cpp` | Call sites: `apply_put` (before the conversion step), `apply_delete` (after the head read) | ~10 lines |
| `src/core/tx.cpp` | `Tx::stream_put`: open-time `head_state` read + check, if OD-F3 adopts it | ~15 lines |
| `src/core/tx.cpp` | Deferred `delete_` call-time pre-check, only if OD-F1 adopts the fail-fast option (the head read already happens there) | ~5 lines |

Nothing else in the library changes. In particular:
`src/tree/tree.cpp` needs nothing (`head_state` already returns
creator and deleter); `src/core/db_inner.*` needs nothing
(`status_of` and `TxStatus::commit_sequence` already expose what
the check reads); `src/tx/version_store.cpp` needs nothing (the
check deliberately does not reuse `committed_by`, section 2.1);
the lock manager, WAL, checkpoint, recovery, vacuum, and
scheduler need nothing. The public header needs nothing under
OD-F5's base shape. If OD-F4 adopts a configuration toggle, add:
one field and one key in `src/common/config.hpp` / the parser
(~20 lines), one row in `00` section 4.4, and one entry in the
shipped `jomodb.conf`.

**Total: roughly 80–120 lines of implementation.**

### 7.2 Tests

- `tests/mvcc_test.cpp` (the semantics suite) gains the core
  cases: (1) the `01` section 2 example, inverted — `T` reads
  `k = 10`, `U` commits `k = 100`, `T`'s `put` returns
  `TxAborted`, and `k` still reads `100` afterwards; (2) no false
  positive — a `put` over a head committed at or before `S(T)`
  succeeds; (3) the creator arm for `delete_` — marking a
  post-snapshot head aborts; (4) the resurrection case, in
  whichever direction OD-F2 decides; (5) own-version overwrite
  and own-delete-then-rewrite still succeed; (6) a write over a
  recovered (unknown-status) head succeeds after a restart;
  (7) a multi-key transaction whose second key conflicts leaves
  no trace of its first key's write.
- `tests/tx_test.cpp`: a deferred (spill-sized) `put` whose head
  was committed after `S(T)` makes `commit()` return `TxAborted`
  with all of the transaction's earlier deferred and immediate
  writes absent afterwards.
- `tests/stream_test.cpp`: `stream_put` on a key committed after
  `S(T)` fails at open (OD-F3's shape) and the transaction is
  aborted; a `stream_put` over a pre-snapshot head finishes and
  commits normally.
- `tests/concurrency_test.cpp`: two racing writers on one key —
  exactly one commits; the loser ends `TxAborted` (not a hang,
  not a double commit), repeated over many rounds.
- `bench/`: the same-key read-modify-write workload of
  section 6.2.

**Total: roughly 250–400 lines of tests, plus the bench.**

### 7.3 Design-doc edits adoption would require

Per the owner's rule, design documents are rewritten in place,
with no revision-history framing — the texts below simply state
the new rule when adoption happens:

- `01` section 2: the isolation contract is rewritten — the
  interposition example and the "deliberately no
  first-writer-wins check" passage are replaced by the FCW rule
  and its abort consequence; the lost-update paragraph now states
  the application-level property FCW does give.
- `01` section 5.2: the `Put` and `Delete` bullets gain the check
  step between lock acquisition and the writer's-view table.
- `01` section 5.3: the writer's-view table gains the conflict
  outcome for the committed-head rows (a head committed after
  `S(T)` aborts instead of being superseded or marked).
- `01` section 6: the "This is *not* first-writer-wins" bullet is
  replaced by the FCW statement — waiting still decides who goes
  first; the snapshot decides whether the waiter's write may
  land.
- `01` section 11, OD-5: rewritten in place to record the adopted
  rule (the deadlock-detection argument is answered there: locks
  still wait, and deadlock detection still has its cycles; FCW
  adds a second, independent abort cause at apply time).
- `00` section 1: one bullet in the changed list records the
  conflict-rule change; section 4.4 gains a row only if OD-F4
  adopts a toggle.
- `08` section 2.1: the open-time head check is added to
  `stream_put`'s protocol, if OD-F3 adopts it.
- `lean/PROOF-PLAN.md` and `lean/TODO-PROOF.md`: updated under
  the proof round's own process (section 8), not as part of the
  C++ change.

## 8. Effect on the proof

Adopting FCW returns property P1 to its commissioned form:

- **The exception list shrinks to dangerous structures only.** An
  interposition edge is a ww edge `Ti →ww Tj` with
  `csn(Ti) > S(Tj)`. Such an edge exists only if `Tj`'s write
  superseded a head whose creator committed after `S(Tj)` —
  exactly what the creator arm forbids; the write aborts instead,
  and an aborted transaction contributes no ww edges. The
  deleter-clothed variant (section 2.2) is the one gap, and it is
  closed iff OD-F2 adopts the deleter arm. Write/read skew — the
  dangerous structure — remains possible, as it does under any
  snapshot isolation; FCW never claimed to remove it.
- **Model changes in `lean/PROOF-PLAN.md`**: (i) the write
  application steps of the model's `Step` relation gain the FCW
  guard — applying a put/delete against a head whose creator
  committed after the writer's snapshot transitions to the abort
  outcome instead of installing the version; (ii) the
  csn-monotonicity of section 4.1 becomes a stated model
  invariant, and it is the load-bearing one: the existing proof
  sketch (at the cycle's first committer, the incoming edge must
  be rw, and the next edge back is rw — a dangerous structure —
  or wr — a contradiction — or ww) previously ended in "ww → an
  interposition edge"; under the invariant the ww case is itself
  the contradiction, which is what closes the commissioned form;
  (iii) Stage 0's exhaustive search over tiny executions should
  be re-run with the guard in place, to confirm mechanically that
  no interposition cycle survives in the small space before the
  general proof leans on it; (iv) OD-P0 closes, in the FCW
  direction.
- **P2 is unaffected**: recovery's statement and proof never
  mention write-write conflict rules.

## 9. Open decisions

Each entry states the options, the trade-offs, and a
recommendation. The recommendations are this study's, not
decisions; adoption of the study's base shape means adopting the
recommended option of each.

- **OD-F1 — Check timing for deferred entries.** The check inside
  `apply_put` / `apply_delete` (section 2.4) is authoritative and
  runs both at operation time and at commit-phase application;
  the question is whether deferred entries *also* get a fail-fast
  check at call time. *Option A:* apply-paths only — a deferred
  conflict surfaces at `commit()` as `TxAborted`, after the
  transaction has done all its work. *Option B:* add the
  call-time pre-check (for deferred `delete_` the head read
  already happens; for deferred `put` it costs one extra
  `head_state` per deferred write). Because the lock is held from
  call to commit, the pre-check's verdict cannot be overturned
  before commit — it is a pure fail-fast. *Recommendation: A.*
  One placement, one code path, no extra head reads on the spill
  path; a commit-time `TxAborted` is already a possible outcome
  of `commit()` (open-stream abandonment), so hosts must handle
  it there anyway.
- **OD-F2 — The deleter arm, and the `Delete` ordering.**
  *Option A:* adopt the deleter arm (section 2.2) — a `Put` over
  a tombstone committed after `S(T)` aborts — and run `Delete`'s
  creator-arm check before its `NotFound` return. *Option B:*
  creator arm only — resurrection stays legal, and a `Delete` of
  an already-tombstoned post-snapshot head returns `NotFound`.
  Trade-off: A closes the lost-delete anomaly and (per the model
  caveat of section 2.2) keeps the proof's exception list clean,
  at the price of more aborts in delete-then-rewrite workloads;
  B is the smaller behavioural change and matches "FCW" as most
  narrowly defined (it speaks of *versions*, and a tombstone's
  version was committed before `S(T)`). *Recommendation: A.* The
  anomaly A removes is the same lost update as the creator arm's,
  one field over; adopting FCW for the proof and keeping a
  deleter-shaped exception would spend the change without buying
  the theorem.
- **OD-F3 — `stream_put` check point.** *Option A:* at open
  (explicit head read + check), with the finish-time re-check
  inherited from `apply_put` as backstop. *Option B:* at finish
  only, via `apply_put` alone. Trade-off: B is zero new code but
  discovers the conflict after the whole value has streamed and
  its chain has been written; A spends one head read at open to
  fail before any byte moves, and cannot go stale before finish
  (the lock is held; section 2.5). *Recommendation: A.*
- **OD-F4 — Configuration toggle.** *Option A:* FCW is
  unconditional — the isolation contract of `01` section 2 simply
  is the new rule. *Option B:* a configuration key (e.g.
  `tx.first_committer_wins`, default `true`) read at open,
  letting a database opt back into interposition. Trade-off: B
  eases rollout and A/B benchmarking, but makes the isolation
  contract configuration-dependent — two databases in one process
  could offer different guarantees — doubles the semantics the
  tests must cover, and the proof would have to state "FCW
  enabled" as a premise forever. The design has no other
  isolation knobs; the public API has none at all.
  *Recommendation: A.* Benchmarks can compare against the
  pre-change build.
- **OD-F5 — Error kind.** *Option A:* reuse `Error::TxAborted`,
  as for deadlock victims and lock timeouts. *Option B:* a new
  enumerator (e.g. `Error::WriteConflict`) so hosts can tell an
  FCW abort from a deadlock abort. Trade-off: both outcomes have
  the same correct host response (retry the whole transaction),
  and B edits the public header, which the enhancement round
  deliberately froze apart from the two size constants (`00`
  section 1, OD-7). *Recommendation: A.*
- **OD-F6 — Abort scope.** *Option A:* the conflict aborts the
  whole transaction immediately (section 3.1). *Option B:* the
  operation alone fails and the transaction continues, as
  `Delete`'s `NotFound` does. Trade-off: B is gentler on hosts
  but lets a transaction commit a state computed from a snapshot
  it now knows was superseded — the lost update returns as a
  silent partial success — and the proof's write step gains a
  "conflicted but continued" branch that reintroduces
  interposition for every transaction that ignores the error.
  *Recommendation: A.*
- **OD-F7 — Stale-snapshot false aborts.** FCW as specified tests
  against `S(T)`, fixed at `Db::begin`; a long-lived transaction
  that has read nothing still aborts on its first write to a
  moved key (section 6.2). *Option A:* keep the begin-time
  snapshot — the classical rule, and the one the proof models.
  *Option B:* refresh the snapshot of a transaction that has
  performed no reads when it takes its first write lock (a
  "first-write snapshot"), narrowing false aborts to transactions
  that actually read. Trade-off: B changes what `S(T)` means —
  reads after the first write would see the refreshed snapshot,
  so a transaction's read set is no longer fixed at begin; that
  is a different isolation design, with its own contract rewrite
  and its own proof model, bought to soften a cost section 6.2
  already prices. *Recommendation: A*, and record B as out of
  scope for this change rather than as a rejected alternative to
  FCW itself.
