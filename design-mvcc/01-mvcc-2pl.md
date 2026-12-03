# 01. MVCC with Two-Phase Locking

This document specifies how multi-version concurrency control (MVCC)
and two-phase locking (2PL) combine in the enhanced JomoDB. It
supersedes the concurrency-control parts of
`jomodb-design/06-transactions-and-locking.md` (SS2PL with no-wait).
Everything it does not mention stays as the current design has it:
per-key lock granularity, strict lock release at the terminal
transition, the abort procedure's shape, the error taxonomy, and the
commit durability point. Sibling documents: `00-overview.md`
(components and configuration), `03-wal-checkpoint-meta.md` (WAL
record set — physiological, with FPI), `04-aries-recovery.md`
(ARIES, ATT/DPT), `05-vacuum-and-fsm.md` (version garbage
collection). Deadlock handling is `02-deadlock-detection.md`.

## 1. Interpretation: what "MVCC + 2PL" means here

The commission says "the CC protocol is 2PL MVCC" and separately
requires deadlock detection. Two consequences pin down the reading:

1. **Lock requests now wait.** Deadlock is only possible when
   transactions block on each other. The current no-wait rule
   (`jomodb-design/06` section 2.3) is therefore retired: a
   conflicting lock request blocks until it is granted, times out
   (`tx.lock_wait_timeout_ms`, see `02`), or its transaction is
   chosen as a deadlock victim. This is the single largest
   behavioural change in this document.
2. **The two mechanisms split the work by operation kind.**
   - *Writes* (`Put`, `Delete`) are governed by **strict 2PL**:
     an exclusive per-key lock, acquired on first write to the key,
     held until the transaction's terminal transition, exactly as
     today — except that acquisition waits instead of failing.
   - *Reads* (`Get`, `ScanRange`) are governed by **MVCC**: they
     take no key locks at all and read the version of each key that
     is visible to the transaction's snapshot (section 5).

So "2PL" names the write-side discipline and the lock manager's
contract; "MVCC" names the version storage and the read-side
visibility rules. Alternatives that were considered — readers also
taking shared locks (MVCC as a storage detail only), and
statement-level snapshots — are listed as open decisions OD-2 and
OD-3 in section 11, because they change what a transaction
observes and the owner may prefer them.

## 2. What a transaction observes (the isolation contract)

The public API has no isolation knob, so this section is the whole
contract. A transaction `T`:

- At `Db::begin`, `T` is assigned a **snapshot sequence number**
  `S(T)` — the value of the global commit sequence counter at that
  moment (section 4). `S(T)` never changes afterwards.
- `Get` and `ScanRange` return the state of the store **as of
  `S(T)`**: the newest version of each key whose creator committed
  at or before `S(T)`, with deletes applied as of `S(T)` — overlaid
  with `T`'s own uncommitted writes (read-your-own-writes, as
  today). Commits by other transactions after `T` began are never
  seen by `T`'s reads.
- `Put` and `Delete` act on the **latest** state of the key, not on
  `T`'s snapshot: when `T` acquires the key's exclusive lock, every
  previously committed version of the key is final, and `T`'s write
  supersedes the newest one. An earlier `Get` in `T` may therefore
  have shown an older value than the one a later `Put` in the same
  `T` supersedes. This is inherent to the hybrid and is stated here
  so it is a decision, not a surprise.
- Reads never block and never abort because of a lock conflict.
  A read-only transaction can no longer be aborted by a concurrent
  writer (today it can: `jomodb-design/06` section 7). It writes
  no WAL records and its commit remains a no-op, as today.
- A `ScanRange` result is the snapshot content of `[start, end)`:
  repeatable within `T`, and free of phantoms — a key inserted and
  committed after `T` began does not appear, and a key deleted
  after `T` began still appears with its snapshot value. This
  *changes* the current behaviour (`jomodb-design/06` section 6
  explicitly allows phantoms); it is stronger, and it falls out of
  snapshot reads for free.

Net isolation statement, plainly: the result is **snapshot
isolation for reads combined with strict two-phase locking for
writes**. Concurrent write-write conflicts on a key are serialized
by the lock: the second writer waits for the first, then
supersedes its committed version. There is deliberately no
first-writer-wins check (section 6; OD-5 rejected
first-updater-wins), so this must not be read as the
application-level "no lost update" property of
read-modify-write: since `Put` acts on the latest state while
`Get` reads the snapshot, a value a transaction computed from
its snapshot can supersede a newer committed value for the same
key — if `T` read `k = 10`, another transaction then committed
`k = 100`, and `T` writes the `11` it derived from its snapshot,
`11` becomes the newest version, and later readers never see
the `100`. What "no lost update" means in this design is only
the mechanism-level statement: a committed version is never
silently dropped from the chain — superseding inserts a new
head cell and leaves the superseded version linked below it
(section 5.3), still visible to snapshots taken before the
superseding commit, until vacuum reclaims it under the rules
of section 7. What is *not* guaranteed, unlike the current
SS2PL design, is full serializability: two transactions that read overlapping snapshot
state and write disjoint keys can both commit where SS2PL would
have aborted one of them (write skew). Example: `T1` reads `a` and
`b`, then writes `a`; `T2` reads `a` and `b`, then writes `b`; if
each write's precondition was "the other key still holds its
snapshot value", both preconditions were checked against the same
snapshot and both transactions commit. Applications that need the
stronger guarantee today rely on reader aborts under no-wait;
after this change they must serialize such checks through a common
written key. This weakening is deliberate — it is the standard
price of non-blocking snapshot reads — and OD-2 records the
alternative.

## 3. Where versions live

### 3.1 Decision: in-page version chains

All versions of a key live **in the leaf page**, as a chain of
cells with the same key, newest first. This follows the direction
already fixed by `00-overview.md` ("physically the versions live in
tree pages; the version store is the logical layer that interprets
them") and by `03-wal-checkpoint-meta.md` section 2.3 (the version
metadata a write installs is ordinary page content, carried inside
the physiological Update records' spans — it needs no WAL fields
of its own). The **version store** of the overview is therefore
not a separate storage structure: it is the layer
(`version_store.hpp/.cpp`) that, given a key and a snapshot,
locates the key's cell chain in its leaf and evaluates visibility
(section 5). No other component duplicates version data.

The leaf cell format of `jomodb-design/02` section 3.2 gains two
fields, and its length fields widen (this is a page-format
change; the format-version bump in the meta page is handled by
`03`):

| Size | Field | Notes |
|---|---|---|
| 8 | key length `K` | the full length of the key; keys are byte arrays bounded by `storage.max_key_bytes` (section 3.3) |
| 8 | key chain head | PageID of the key overflow chain; 0 iff the whole key is stored in this cell (`06-overflow-storage.md` section 3.1) |
| 8 | value length `V` | the full length of the value; bounded by `storage.max_value_bytes` (section 3.3) |
| 8 | value chain head | PageID of the value overflow chain; 0 iff the whole value is stored in this cell (`06-overflow-storage.md` section 3.1) |
| 8 | creator transaction ID | the transaction that created this version; 0 = frozen (section 4.3) |
| 8 | deleter transaction ID | the transaction that deleted or superseded-by-delete this version; 0 = not deleted |
| varies | key bytes, or an in-page key prefix plus an overflow reference | the full key when it fits the cell; an oversized key lives in an overflow chain, and the cell carries a prefix for ordering plus the reference (`06-overflow-storage.md`) |
| varies | value bytes, or an overflow reference | the full value when it fits the cell; an oversized value lives in an overflow chain the cell references (`06-overflow-storage.md`) |

Cell content size is `48 + K + V` when the key and the value are
both stored in the cell. A cell that references overflow storage
carries only the prefix bytes and the chain-head field in place
of the full key or value, so its size stays small however large
`K` or `V` is; the chain layout belongs to
`06-overflow-storage.md`.
Internal-node cells are unchanged in kind: separators are
routing fences, not versions (`jomodb-design/03` section 7's
reasoning is untouched) — though a separator for an oversized
key is likewise a prefix with an overflow reference, as `06`
specifies.

Chain layout rules:

- All versions of a key are **consecutive slots in one leaf**,
  ordered newest first. A search locates the chain by a
  lower-bound binary search for the key; the chain is the run of
  slots with that key starting there.
- A split point is never chosen inside a chain: a key's versions
  move between pages only as a whole group. (A search lands in
  exactly one leaf for a key; a chain straddling two leaves would
  orphan its older half.) The split machinery of
  `jomodb-design/03` section 5 already chooses a split position
  between cells; the constraint is that the position must fall on
  a chain boundary, and the byte-fit search treats a chain as an
  indivisible unit.
- An update does **not** mark the superseded version's deleter
  field. Readers scan the chain newest-first and stop at the
  first visible version (section 5), so supersession needs no
  mark. The deleter field is written only by `Delete`. This keeps
  exactly one writer of each field: creator at insert, deleter at
  delete.

### 3.2 Alternatives considered

- **Separate version store (in-memory chains, newest version only
  in the page).** Rejected. It duplicates every superseded value
  outside the page layer, so the buffer pool, FPI, and ARIES redo
  would each need a second story for where a version's bytes are;
  the physiological WAL of `03` gets its simplicity precisely from
  "a version is page content". It would also make the version
  store a second authority that recovery must rebuild and keep
  consistent with the pages.
- **Version overflow pages** (newest version in the leaf, older
  versions moved to dedicated pages, chained by page ID).
  Rejected for this design's scale: it adds a second page type,
  cross-page chain walks under latches, and split/vacuum
  interactions, to save leaf space that the workload does not
  obviously need. (This alternative is about relocating older
  *versions*; it is distinct from the overflow storage of
  `06-overflow-storage.md`, which holds an oversized key or value
  belonging to any version, newest included.) If version chains
  prove long in practice, this is the first extension to revisit
  (OD-4).
- **In-page chains (chosen).** One storage authority (the page),
  one latch discipline (the tree's), WAL/FPI/ARIES treatment
  unchanged in kind — a version is bytes in a page, logged by
  spans like any other bytes. The cost is leaf space: every
  retained version occupies a full cell in the leaf, which is
  what vacuum (`05`) exists to reclaim.

### 3.3 Size limits: configuration-driven, with overflow storage

Keys and values are byte arrays, and their size limits are
configuration, not consequences of the page format:

- The maximum key size is `storage.max_key_bytes` and the
  maximum value size is `storage.max_value_bytes`
  (`00-overview.md` section 4.4). Each defaults to **10 GB**
  (10,737,418,240 bytes). The public header's `kMaxKeySize` and
  `kMaxValueSize` constants are the compiled-in form of those
  defaults; a configuration file overrides them at open time
  (the owner's decision of 2026-12-03; `00` section 1). The
  per-operation limit checks compare against the configured
  maxima from the open `Config`, not against constants baked
  into the cell format.
- No fixed in-page size guarantee remains. Whether a version's
  key and value sit inside the leaf cell depends only on whether
  they fit the cell; a key or value too large for the cell is
  stored in an overflow chain, and the cell carries a reference
  (plus, for a key, an in-page prefix for ordering), as
  specified in `06-overflow-storage.md`. A version chain
  therefore mixes the two shapes freely: small values are
  in-page cells, large ones are cells whose payload is a chain
  reference. The fixed cell fields of section 3.1 (48 bytes: two
  length fields, the key/value chain-head fields, and the
  creator/deleter IDs) decide only where
  the in-page/overflow boundary falls on a given page, never
  whether a key or value is accepted.

One physical bound does remain, and it is a bound on a key's
history rather than on any single key or value: a key's
version chain is indivisible across leaves (section 3.1 — a
split never divides one key's versions), so the retained
versions of one key must together fit in one leaf page. Each
retained version costs at least its 48-byte fixed part plus
its stored key bytes (a non-newest version's value lives in
its own overflow chain, `06-overflow-storage.md` section
3.4), so the bound is on the order of tens of versions for
small values. A `Put` that would grow a chain past that
bound fails with **`Error::BufferFull`** — the public
taxonomy's resource-exhaustion code: the bounded page
resource for this key's retained versions is exhausted and
the transaction is rolled back. It is deliberately not
`ValueTooLarge` or `KeyTooLarge` (neither the value nor the
key exceeds any limit) and not `TxAborted` (no concurrency
conflict is involved). Phase 3's vacuum reclaims the
versions no live snapshot can see, which relieves the bound;
until reclamation has run, a hot key updated without pause
can reach it, and the failed `Put` leaves the key's existing
versions fully readable.

This replaces the fixed-limit derivation of the old design
(1,024-byte keys; a 1,978-byte guaranteed value capacity with a
4,025-byte ceiling, both derived from what fits in one leaf).
The earlier open decision OD-1 — whether to accept a reduced
1,962-byte guarantee so that the version metadata could live in
the cell — was decided in favour of accepting the reduction and
then superseded the same day (2026-12-03) by the owner's
size-model correction above: under configuration-driven limits
with overflow storage, there is no fixed guaranteed in-page size
left for the metadata to eat into. The version metadata design
itself is unchanged: creator and deleter IDs still live in the
cell (section 4.1).

## 4. Version metadata and transaction status

### 4.1 What is stored where

A version carries exactly two pieces of metadata, both in its
cell: **creator** and **deleter** transaction IDs. Commit sequence
numbers are *not* stored in cells. Whether a transaction
committed, and at which sequence, is a fact about the transaction,
kept once in the transaction manager's **status table** — not
copied into every cell it touched. This keeps commit O(1) in page
writes: committing never rewrites the pages the transaction
dirtied (they were already written, under the WAL rule, when the
operations ran). Visibility evaluation (section 5) resolves a
cell's creator/deleter IDs through the status table.

### 4.2 Commit sequence numbers and snapshots

- A single counter, the **commit sequence**, lives in the
  transaction manager (an atomic `std::uint64_t` beside the
  existing transaction-ID counter in `DbInner`). It counts
  *published* commits (section 4.3). The counter holds 0 at open —
  meaning "nothing published yet" — and publication allocates by
  incrementing first, so the **first published commit sequence is
  1**. Sequence 0 is never a real commit: it is reserved for the
  frozen sentinel of section 4.3 (outcomes read as committed at
  0), which is what keeps "long-committed and forgotten"
  distinguishable from any actual publication.
- `Db::begin` reads the counter under the status-table mutex and
  stores it in the transaction state as its snapshot sequence
  `S(T)` (the overview's "MVCC snapshot timestamp"; it is a
  logical sequence, not a wall clock — commit order is the only
  order visibility ever compares, and a sequence gives it exactly,
  with no clock-skew cases).
- The transaction state (`TxState`) additionally carries the
  **created-version list**: the keys for which this transaction
  inserted a version cell, in operation order. (The old write
  set's before-images are gone: undo is ARIES's job now, driven
  by the WAL chain and CLRs — `04-aries-recovery.md`. The list
  exists so commit/abort bookkeeping and vacuum can find the
  transaction's versions without scanning pages.)

### 4.3 Status table, publication, and the frozen sentinel

The status table maps a transaction ID to one of:

- **active** — the transaction is in the live registry (the
  existing `DbInner` registry; read-only transactions register
  too — they hold a snapshot and therefore pin the vacuum
  horizon, section 7);
- **committed, with its commit sequence** (always ≥ 1; sequence 0
  is the frozen sentinel of rule 3 below, never a publication);
- **aborted**;
- **unknown** — no entry. Sound to read as "committed long ago"
  by the rules below.

Three protocol rules make "unknown" safe:

1. **Publication is the visibility point.** `Tx::commit` runs, in
   order: append the Commit record; flush the WAL past it (the
   durability point, unchanged); then, under the status-table
   mutex, allocate the next commit sequence and record
   `committed@csn`; then release the locks; then append the End
   record (`03` section 2.5 — End is deliberately off the critical
   path). A commit is durable at its flush and *visible* at its
   publication; publication always follows the flush, and both
   snapshot assignment (4.2) and status reads (section 5) take
   the same mutex, so a snapshot with `S(T) >= csn` is guaranteed
   to find the outcome in the table. The window between flush and
   publication is invisible outside the committing thread: the
   transaction still holds its locks, and readers resolve its
   versions as "creator active" — the correct pre-commit answer.
2. **Aborts clean up before their outcome can be forgotten.** A
   runtime abort runs the ARIES undo of `04` (CLRs restore the
   page bytes: created cells are removed, deleter marks are
   undone physiologically), so after abort processing no cell
   references the aborted transaction as a live creator/deleter.
   Recovery's undo does the same after a crash. The status table
   publishes the finished outcome `aborted` **only after that
   undo has fully completed**; until then the transaction's entry
   remains `active` (aborting), so no observer — vacuum in
   particular — can treat its versions as collectable while
   compensation is still outstanding. Vacuum is the backstop for
   anything left behind (`05` section 4, rule 3: a version whose
   creator's finished outcome is published `aborted` is
   collectable immediately).
3. **Outcomes are dropped only below the vacuum horizon.** A
   finished outcome (`committed@csn` or `aborted`) may be erased
   from the table only when `csn <= H`, where `H` is the vacuum
   horizon of section 7 (for aborted outcomes: once abort
   processing has completed). After erasure, "unknown" is read as
   *committed at sequence 0*: for the creator that yields
   "visible to every snapshot" and for a deleter "deleted for
   every snapshot" — both exactly true, because erasure required
   `csn <= H <= S(T)` for every live `T`, and future transactions
   have larger snapshots still. Cells whose creator is the
   sentinel ID 0 are the on-disk form of the same fact ("frozen"):
   recovery leaves pages whose surviving versions all behave as
   committed-at-0 (section 8), and vacuum may rewrite a
   long-committed creator ID to 0 when it visits the page, though
   nothing requires it to.

Transaction IDs are never reused while any cell or table entry
can reference them: the existing seeding rule (IDs continue past
the WAL maximum at open, `jomodb-design/05` section 5, carried
into `03`/`04` via the meta page) already guarantees this.

## 5. Visibility rules

### 5.1 Version visibility

For reader `T` with snapshot `S = S(T)`, a version `v` of a key
is evaluated newest-first within the key's chain. Define
`status(x)` = the status table's answer for transaction `x`
(active / committed@csn / aborted / unknown-as-committed@0), with
`status(T) = own`.

`v` is **visible** to `T` iff both hold:

- **Creator test.** `creator(v) == T` (own version), or
  `creator(v)` committed with `csn <= S`. (Active, aborted, or
  committed after `S`: not visible — keep walking the chain.)
- **Deleter test.** `deleter(v) == 0`, or `deleter(v)` is active
  (someone is deleting it but has not committed — the version
  still stands for `T`), or `deleter(v)` aborted, or
  `deleter(v)` committed with `csn > S` (deleted after `T`'s
  snapshot). If `deleter(v) == T`, or `deleter(v)` committed with
  `csn <= S`, the version is deleted as far as `T` is concerned:
  not visible, and **the walk stops** — no older version can be
  visible either, because the delete was applied to the newest
  version standing at its time, and anything older was already
  superseded before `T`'s snapshot… with one exception: if the
  deleter is `T` itself and `T` created a still-older state it
  must fall back to, the walk also stops — `T` deleted the key,
  so for `T` the key is absent until `T` writes it again. In all
  deleter-rejects cases the answer for the key is "absent", not
  "try older".

The walk therefore ends in exactly one of three ways: a visible
version (its value is the answer), a deleter-reject (key absent
for `T`), or the end of the chain (key absent for `T`).

Evaluation happens under the leaf's read latch (the version bytes
and the chain are page content; the latch protocol of
`jomodb-design/03` section 6 is unchanged), with status lookups
taking the status-table mutex briefly per cell. A creator that
commits *during* the evaluation is seen either as active or as
committed@csn — both are consistent answers, because publication
(4.3 rule 1) is the linearization point and the mutex orders the
reader's lookup against it.

### 5.2 Per operation

- **`Get(key)`** — no key lock. Descend to the leaf (read
  latches), walk the chain per 5.1, copy out the visible value.
  No visible version → `Error::NotFound`, transaction continues
  (unchanged API behaviour).
- **`ScanRange(start, end)`** — no key locks. Walk leaves left to
  right with latch coupling exactly as today
  (`jomodb-design/03` section 8), resolving each key's chain per
  5.1 and emitting the visible versions in key order. The old
  scan-time shared-lock callback disappears; the tree scan no
  longer interacts with the lock manager at all.
- **`Put(key, value)`** — acquire the exclusive lock on `key`
  (**waiting**; `02`), then, under the leaf's write latch, act on
  the chain head per the writer's-view table in 5.3. Append the
  physiological Update record(s) for the page changes (`03`
  section 2.3) as part of the operation, in the order: lock →
  WAL append → page change, as today.
- **`Delete(key)`** — acquire the exclusive lock (waiting), then
  per 5.3: if the key has no live latest version, return
  `Error::NotFound` and the transaction continues (unchanged);
  otherwise set the head version's deleter field to `T` and log
  the page change. No cell is inserted or removed by a delete.

### 5.3 The writer's view of the chain head

A writer holds the key's exclusive lock, so the chain head is
stable for it: no other active transaction can be the creator or
deleter of the head version (both fields are written only under
the exclusive lock — creator at insert, deleter at delete).
Exactly one row applies:

| Head state | `Put` | `Delete` |
|---|---|---|
| No chain (key absent) | insert cell, creator = `T` | `NotFound` |
| Head creator = `T`, deleter = 0 (own live version) | overwrite the value in place (cell rewrite; chain does not grow) | set deleter = `T` |
| Head creator = `T`, deleter = `T` (own, self-deleted) | insert a new cell at the head, creator = `T` (the self-deleted cell stays below it) | `NotFound` |
| Head creator committed/frozen, deleter = 0 | insert a new cell at the head, creator = `T`; the old head becomes the next chain link untouched | set deleter = `T` |
| Head deleter committed (key deleted in the latest state) | insert a new cell at the head, creator = `T` | `NotFound` |

Two rows deserve emphasis. *Put over a committed version inserts
a new cell* — it never edits the old version's bytes or deleter
field, because older snapshots may still be reading that version.
*Delete only ever marks* — physical removal is vacuum's job
(section 7), never the delete path's, for the same reason.

## 6. The 2PL side: locks

| Operation | Lock | Mode | Duration |
|---|---|---|---|
| `Get` | — | — | — |
| `ScanRange` | — | — | — |
| `Put` | the key | exclusive | first write to the key → terminal transition |
| `Delete` | the key | exclusive | first write to the key → terminal transition |
| `Commit` / `Rollback` | releases all of the transaction's locks in one step at the end, as today | | |

- **Strictness is unchanged**: locks are acquired on first access
  and released only at the terminal transition, in one step
  (`jomodb-design/06` section 2.4 carries over verbatim, with
  "no-wait" struck). Strictness is what makes the writer's-view
  table of 5.3 exhaustive: while `T` holds the lock, the head it
  is about to modify cannot be changed by anyone else, and no
  one else can be mid-write on it.
- **Write-write conflicts block.** A second writer waits on the
  lock (condition variable in the lock manager; `02` specifies
  the queues). When the holder commits, the waiter proceeds
  against the new head (the committed version — row 4/5 of 5.3);
  when the holder aborts, the waiter proceeds against the
  restored head. This is *not* first-writer-wins: the first
  writer does not cause the second to fail; it causes it to
  wait. The only conflict-driven aborts left are deadlock-victim
  aborts and lock-wait timeouts, both specified in `02`.
- **Read-write conflicts do not exist** at the lock layer:
  readers take no locks, so a writer never waits for a reader and
  a reader never waits for a writer. (Physical contention on page
  latches still exists, as in any design; latches are not locks —
  see `02` section 6 for why they stay out of deadlock
  detection.)
- **Upgrades do not arise in the data path**: reads take no
  shared lock, so there is no shared lock to upgrade; a `Put`
  after a `Get` simply takes the exclusive lock. The lock manager
  nevertheless keeps its shared mode and its upgrade rule (the
  manager's contract is general, and `02` specifies the wait-for
  edges upgrades would create), because removing the mode would
  be a gratuitous narrowing of a component other documents
  describe as S/X.
- **Lock/latch order is preserved and simplified.** As today, the
  key lock is acquired before the tree operation starts
  (`jomodb-design/06` section 5). The one awkward case in the old
  design — a scan requesting key locks while holding a leaf's
  read latch — disappears, because scans no longer request locks.
  No thread ever holds a page latch while waiting for a key lock:
  writers wait *before* descending, readers never wait. `02`
  section 6 relies on this.

## 7. Version retention: the contract with vacuum

Vacuum (`05-vacuum-and-fsm.md`) physically removes dead versions.
This document fixes the terms it works with; `05` fixes the
mechanics and the schedule.

- The **vacuum horizon** `H` is the oldest snapshot sequence
  among live transactions — `oldest_active_snapshot()` exposed by
  the transaction manager (with no live transactions, `H` is the
  current commit sequence). `H` only moves forward.
- A non-newest version `V`, superseded by `V'`, is dead when
  `V'`'s creator committed at or below `H` (`05` section 3,
  rule 1): every live snapshot then resolves the key to `V'` or
  newer, never to `V`.
- A tombstone — the newest version of a key, whose deleter
  committed at or below `H` — certifies an absence every live
  snapshot already sees; the whole chain of that key is then
  collectable (`05` rule 2).
- A version whose creator's finished outcome is published
  `aborted` is collectable from that publication (`05` rule 3);
  publication happens only after the abort's undo completes
  (4.3 rule 2). Runtime/recovery undo normally removes the
  version first; vacuum is the backstop.
- Never collectable: the newest version of a key while it is
  live, and any version created by a still-active transaction.

Because retention is bounded below by the oldest live snapshot, a
long-lived read-only transaction pins every version created after
it began. That is the standard MVCC trade and is accepted here;
the server text log's vacuum reporting (`00` section 5) makes a
pinned horizon observable.

## 8. WAL and recovery

- **WAL records.** Version creation, in-place overwrite, and
  deleter marking are ordinary page modifications. They are
  logged by the physiological Update records of `03` section 2.3
  (page ID + before/after byte spans); the creator/deleter fields
  ride inside the spans and need no record fields of their own
  (`03` states this explicitly). Commit, Abort, End, CLR, and FPI
  records are as `03` specifies. Nothing in the WAL mentions
  snapshots or commit sequences: visibility is a runtime
  interpretation of page content plus the status table.
- **Recovery.** ARIES (`04`) restores page contents — versions
  included — and removes losers' versions through undo. When
  recovery finishes, every surviving version was created by a
  committed transaction, so the status table starts empty and the
  unknown-as-committed@0 rule (4.3) makes every surviving live
  version visible and every surviving deleter mark effective,
  for every new snapshot. The commit sequence counter restarts
  at 0; that is consistent because no pre-crash snapshot survives
  to compare against it. Transaction-ID seeding (4.3) ensures
  post-recovery transactions never reuse an ID that a recovered
  cell still names as creator or deleter.
- **Crash-visible states.** A page on disk may hold a version
  whose creator never committed (steal, as today). It is
  unreachable at runtime after recovery (undo removed it) and
  was unreachable before the crash to everyone but its creator
  (creator-active ⇒ invisible, 5.1). MVCC adds no new
  crash-consistency obligation beyond ARIES's own.

## 9. Invariants

1. All versions of a key are consecutive cells in one leaf,
   newest first; a split never divides a chain.
2. Creator is written once, at cell insertion, by the inserting
   transaction, which holds the key's exclusive lock. Deleter is
   written once, by a `Delete`, under the same lock. No other
   writes to either field exist, except vacuum's collection and
   the optional freeze rewrite of 4.3 — both of which only touch
   versions no live snapshot can see.
3. A transaction's versions become visible to others only at its
   publication step, which follows its WAL flush.
4. While a transaction holds a key's exclusive lock, it is the
   only active transaction named as creator or deleter of that
   key's chain head.
5. Readers hold no key locks; writers hold no page latch while
   waiting for a key lock.
6. The newest version of a key is never vacuumed while live; a
   version is vacuumed only under the rules of section 7.

## 10. Summary of external behaviour changes

| Behaviour | Before (SS2PL-NoWait) | After (this design) |
|---|---|---|
| `Get` on a key being written | reader aborts (`TxAborted`) | returns the snapshot value; never blocks |
| Repeated `Get` in one transaction | may see newer commits | always the snapshot value |
| `ScanRange` | sees concurrent inserts (phantoms); locks returned keys | snapshot content of the range; no locks |
| `Put`/`Delete` on a locked key | immediate abort (`TxAborted`) | waits; aborts only as deadlock victim or on lock-wait timeout |
| Write skew between two transactions | prevented (one aborts) | possible (section 2) |
| Error taxonomy | unchanged | unchanged — victim/timeout aborts reuse `Error::TxAborted` |

## 11. Open decisions

- **OD-1 — Value-size guarantee vs in-cell metadata. SUPERSEDED
  2026-12-03 by the owner's size-model correction.** OD-1 asked
  whether the guaranteed value capacity should shrink from 1,978
  to 1,962 bytes so the version metadata could live in the cell;
  the owner first accepted the reduction, then replaced the
  question the same day: keys and values are byte arrays whose
  maxima are configuration (`storage.max_key_bytes` /
  `storage.max_value_bytes` in `00` section 4.4), each defaulting
  to 10 GB, with oversized keys and values held in overflow
  storage (`06-overflow-storage.md`). No fixed guaranteed in-page
  size remains (section 3.3), so there is nothing left to decide
  here. The in-cell version metadata itself (sections 3.1 and
  4.1) is unaffected.
- **OD-2 — Should reads also lock?** Alternative: `Get`/
  `ScanRange` take shared locks held to commit (strict 2PL over
  versions), restoring full serializability and eliminating
  write skew, at the cost of reintroducing reader blocking and
  reader aborts, and of S→X upgrade waits in the data path.
  Rejected here in favour of snapshot reads (section 2), but it
  is the one decision that changes the isolation contract, so it
  is the owner's.
- **OD-3 — Snapshot granularity.** Alternative: statement-level
  snapshots (each operation reads at the then-current commit
  sequence — "read committed"). Closer to the current design's
  observable behaviour (non-repeatable reads return), simpler
  retention (the horizon advances faster). Rejected here:
  transaction-level snapshots are what make `ScanRange`
  repeatable and phantom-free, and cost nothing extra once
  versions exist.
- **OD-4 — Version overflow pages.** If production chains prove
  long, move non-newest versions to overflow pages (section 3.2).
  Deferred; in-page chains are the readable baseline.
- **OD-5 — First-updater-wins instead of blocking overwrite.**
  Alternative write-write rule: a `Put`/`Delete` whose key's
  newest version was committed after the writer's snapshot aborts
  the writer immediately (optimistic flavour). Rejected here:
  the commission's deadlock-detection requirement presupposes
  waiting locks, and blocking preserves the current design's
  "the lock decides" mental model.
