# 07. Transaction Memory Limit and Spill

This document specifies how the library bounds the memory its
transactions hold: a configurable **soft limit** over the sum of
all live transactions' staged writes and working state, and the
**spill file** mechanism that keeps oversized staged payloads on
disk instead of in memory. Sibling documents: `00-overview.md`
(components and the configuration registry), `01-mvcc-2pl.md`
(the transaction and write-set model this document stages for),
`06-overflow-storage.md` (overflow chains — the committed home of
oversized keys and values), `03-wal-checkpoint-meta.md` (the WAL
discipline the commit path streams into).

## 1. Why this exists

Keys and values are byte arrays whose configured maxima default
to 10 GB each (`00` section 4.4). A single `Put` can therefore
hand the library a payload three orders of magnitude larger than
RAM on a small machine, and many concurrent transactions can each
hold staged writes at once. Without a bound, the library's memory
footprint is whatever its callers' transactions happen to stage —
the host process, not the library, pays for it, and the failure
mode is the OS killing the process.

The requirement, in the owner's terms: the memory the library
uses must be limitable; the limit is a soft one; its value is the
sum over all transactions in the library; it is changeable
through the configuration file; and a spill-out mechanism is
expected. This document fixes the mechanism. The limit's default
is **256 MiB** (`memory.transaction_limit_bytes`, section 9).

## 2. What counts toward the limit — and what does not

The limit governs **transaction memory**: bytes the library holds
because live transactions are in flight. It is deliberately not a
cap on the whole library's footprint; shared structures have
their own bounds, named below so the boundary is explicit rather
than implied.

**Charged** (per transaction, summed over all live transactions):

- **Staged write payloads.** For each entry of the transaction's
  staged write set (section 4): the key bytes and, for a `Put`,
  the value bytes, for as long as the library holds them in
  memory. A payload held in the spill file is not charged (that
  is the point of spilling); its small in-memory descriptor is
  charged as bookkeeping.
- **Retained key copies.** The write set's key storage is the one
  retained copy of each written key; the lock list and the
  created-version list (`01` section 4.2) reference that storage
  instead of copying the key again, so a key is charged once
  however many per-transaction structures name it. A retained key
  too large to keep (section 5.2) lives in the spill file and is
  not charged.
- **Per-transaction bookkeeping.** The `TxState` object, its
  containers' elements not already counted above, the snapshot
  and lock bookkeeping: charged as the actual element bytes plus
  a small fixed per-transaction amount. Container capacity
  overallocation is not counted; the accounting is approximate
  by design (section 3.3).
- **Stream state.** An open stream's fixed state
  (`08-streaming-api.md`): a put stream's inline prefix buffer
  (1,024 bytes) and payload assembly buffer (4,032 bytes), a
  read or scan stream's cursor and copied-out representation —
  bounded by construction, independent of the payload's length,
  and charged here, as bookkeeping. The payload bytes
  themselves are not charged; see the not-charged list.
- **Scan state.** While a `ScanRange` call runs: its cursor
  state (the current key copy and position) and the result
  entries accumulated inside the call, each charged at its key
  plus value bytes. The charge is released when the call returns
  and the result vector becomes the host's memory.
- **Transient operation copies.** Bytes the library materialises
  for the duration of one call — the value copy a `Get`
  assembles, the chunk buffer the commit path streams through
  (section 7.3) — are charged for the call's duration by a scoped
  charge (section 3.2). A `Get` of a 10 GB committed value
  necessarily materialises 10 GB in the returned string; that is
  the API's shape, it is charged while the library assembles it,
  and it is the clearest case of the limit being soft
  (section 3.3): the read completes anyway.

**Not charged** (each bounded elsewhere, or not transaction
memory at all):

- **Buffer pool frames and page images in flight.** Bounded by
  `frame_count` × 4 KiB, a separate configuration the host
  already controls. The pool is shared infrastructure, not the
  property of any transaction.
- **Streamed payload bytes.** The bytes a `stream_put` has
  accepted live in overflow chain pages — buffer-pool frames
  while in flight, the DB file once written back — never in
  retained transaction memory, so they are not charged at any
  length (`08-streaming-api.md` section 6.1). A streamed value
  consequently never enters the staged-payload path of
  section 5 and never spills: there is nothing held to spill.
  The bytes a `write` call passes through are a transient
  operation copy, charged scoped for the call's duration as
  above.
- **The WAL.** The log manager's buffer and record assembly are
  fixed-size allocations bounded by the segment and record rules
  of `03`; the WAL's memory does not grow with transaction
  payloads because oversized values are logged per page, never
  as one record (`03`, `06`).
- **Shared component state.** The lock table, the transaction
  status table, the FSM, the meta page, the ATT/DPT during
  recovery: bounded by the shape of the database and the number
  of live transactions' *identities* (IDs, not payloads), not by
  staged bytes.
- **Background tasks.** The scheduler, checkpoint, and vacuum
  hold working memory bounded by their work quanta (`00`
  section 6, `05` section 6); they are not transactions and are
  not charged. Vacuum's horizon pinning is a retention rule
  (`01` section 7), not a memory charge.
- **Recovery at open.** No transactions exist yet; recovery
  streams page-at-a-time (`04`) and is not charged.
- **Host memory.** Bytes behind a `std::string_view` argument
  belong to the host until the library copies them; bytes in a
  returned value belong to the host once returned. The library
  charges only what it holds itself.

## 3. The budget tracker

### 3.1 Shape

A single **memory budget** object, owned by `DbInner`, holds:

- the configured limit (0 = disabled, section 9);
- the current charged total, a `std::uint64_t`;
- one mutex guarding the total.

Every component that stages transaction bytes charges this one
counter, so the total is by construction the sum over all live
transactions the requirement asks for. The tracker and the spill
file live with the concurrency-control components
(`src/tx/memory_budget.hpp`, `src/tx/spill_file.hpp/.cpp`);
`TxState` (in `core/`) holds the per-transaction charge handles
and the lazy spill-file handle.

### 3.2 Charges are RAII, and charging never blocks

A charge is taken through a move-only RAII handle
(`MemoryCharge`): construction adds bytes to the total,
destruction subtracts them. Staged write-set entries own their
charges as members, so clearing the write set at the terminal
transition releases everything the transaction held, on every
path — commit, rollback, forced abort, destructor — with no
per-path release code to forget. Scoped charges (section 2,
transient copies) are the same handle held by a local variable.

Two operations exist:

- `charge(n)` — always succeeds; used for bookkeeping and for
  payloads below the spill granularity (section 5.1), which are
  memory-resident by rule.
- `try_charge(n)` — succeeds only if `total + n <= limit`;
  used for spill candidates, whose caller spills instead when
  it fails.

**Charging never blocks.** There is no condition variable on the
budget and no waiting for another transaction to release memory:
a budget that blocks would make memory a new wait-for resource,
with deadlock shapes the detector of `02` knows nothing about.
Spilling, not waiting, is the pressure valve. The mutex is held
only for the counter update — one acquisition per staged
operation, never across I/O — so contention is negligible next
to the disk I/O every write already does.

### 3.3 What "soft" means, operationally

- The limit is a **steering threshold, not a failure line.** No
  operation returns an error because the total crossed the
  limit, and **no transaction is ever aborted for memory
  alone**. The limit decides *where* staged bytes live (memory
  or the spill file), never *whether* work proceeds.
- **Overshoot is expected and bounded in kind, not in bytes.**
  Charges below the spill granularity always succeed (a
  transaction's bookkeeping is never spilled), charges already
  taken are never revoked, and a `Get`/`ScanRange` assembles
  what the API obliges it to return. A workload of many small
  transactions can therefore hold the total above the limit
  indefinitely; what the limit guarantees is that no *single
  staged payload* above the granularity is memory-resident
  while the budget is exhausted, which is where unbounded
  growth actually comes from.
- The limit is distinct from the size limits
  (`storage.max_key_bytes` / `storage.max_value_bytes`):
  exceeding those is a per-operation error, as `06` specifies.
  It is also distinct from genuine allocation failure
  (`std::bad_alloc` from the OS): that is a catastrophic host
  condition outside this design's promises, not a form of
  budget pressure, and the spill path exists precisely so that
  ordinary large workloads never approach it.

## 4. The staged write set

`01` section 4.2 gives each transaction a created-version list
and removes the old before-images (undo is ARIES's job, driven
by the WAL). This document names the structure those entries
live in: the **staged write set**, one entry per `Put`/`Delete`,
in operation order. An entry holds:

- the key — in the entry's own staged storage (memory), or, for
  a key above the granularity, as a spill reference
  (section 6.3);
- the kind: `Put` or `Delete`;
- for a `Put`, the payload handle: the value bytes in memory,
  or a spill reference;
- whether the entry has been **applied** to the tree yet
  (section 5.3);
- its `MemoryCharge` for whatever it holds in memory.

The created-version list of `01` is the subsequence of `Put`
entries that inserted a version cell; the lock list and any
overlay index (section 7.2) reference entries rather than
copying keys. One staged copy per key is an invariant
(section 10), not an optimisation: with 10 GB keys, a second
copy is a second budget problem.

**Repeated writes to one key.** A key may have several entries
— `Put`, `Put` again, `Delete` — and they are not independent
once deferral (section 5.3) is in play: **once a key has an
unapplied (spill-staged) entry, every later entry for that key
also defers**, even if its own payload would have fit in memory.
All of the key's entries then apply at commit, in operation
order (section 7.3), so the tree never sees the key's writes
out of order. The overlay index (section 7.2) maps the key to
its **latest** entry — reads always resolve to the newest
staged state — with the earlier entries chained behind it in
operation order, where commit-time application and rollback
bookkeeping walk them.

## 5. Staging: memory first, spill on pressure

### 5.1 The granularity

A payload — a `Put`'s value, or a key that must be retained —
of **1 MiB or more** is a *spill candidate*. Below 1 MiB,
payloads are always memory-resident (charged with `charge`).
The granularity is a named constant of the implementation, not
a configuration key: it is a mechanism parameter, and the one
key of section 9 is the operator's knob. (Making it a key is
OD-1.)

### 5.2 The staging decision

Staging happens **before** the key lock is taken: the payload is
the transaction's private data, and no lock is needed to copy or
spill it. This keeps spill I/O out of the lock's hold time on
the `Put` path, and it means a transaction that goes on to wait
for a lock (or to die as a deadlock victim) already has its
staged state in final form; rollback treats both forms alike.

For each `Put`/`Delete`, in order:

1. Validate the key and value sizes against
   `storage.max_key_bytes` / `storage.max_value_bytes` (the
   errors of `06`).
2. Stage the key: below the granularity, copy it into the
   entry's staged storage (`charge`). At or above it, stream it
   to the transaction's spill file (section 6) and keep the
   spill reference.
3. For a `Put`, stage the value: below the granularity,
   memory-stage it (`charge`). At or above it, `try_charge`:
   if the budget admits it, memory-stage it; if not,
   spill-stage it — stream the caller's bytes to the spill file
   in bounded chunks (one fixed chunk buffer, charged as a
   transient scoped charge), so a 10 GB value crosses the
   staging path in at most a chunk of library memory.
4. Take the key's exclusive lock (waiting; `01` section 6,
   `02`), hashing the key from the caller's view or the staged
   copy — the lock manager never needs a second retained copy.
5. Apply, per section 5.3.

A `Delete` stages only its key (steps 1–2, 4) and a tombstone
entry; there is no payload to spill.

### 5.3 Application, and why spilled entries apply at commit

A **memory-staged** entry is applied during the `Put` call,
exactly as `01` sections 5–6 specify: WAL append, then the page
change (insert the version cell; for an oversized value, write
its overflow chain streaming from the staged bytes). Its value
charge is released at the end of the call — the bytes now live
in pages and the WAL, which are not charged (section 2) — while
its key charge is retained with the entry until the transaction
ends.

A **spill-staged** entry is *not* applied during the `Put` call.
Application is deferred to the commit path (section 7.3), which
streams the payload from the spill file into the overflow chain
and the WAL. The write-set entry alone carries the write until
then, and own reads consult it (section 7.2).

Deferral is contagious per key (section 4): once a key has an
unapplied entry, every later entry for that key is also left
unapplied — its payload is staged by the ordinary rules of
section 5.2, in memory or in the spill file, but application
waits — and at commit all of the key's entries apply in
operation order (section 7.3). A key's writes therefore reach
the tree strictly in the order the transaction issued them,
whether or not any of them spilled.

Deferred application is observably equivalent to `01`'s
apply-at-operation-time for exactly the entries it affects,
because of two rules already fixed elsewhere:

- The transaction holds the key's exclusive lock from the first
  write to the terminal transition (strict 2PL, `01`
  section 6). No other transaction can write the key, or observe
  a state in which this write is half-applied, in between.
- Other transactions read by snapshot (`01` section 5): for
  them the key's correct value throughout is the pre-transaction
  committed version, which is what the untouched chain still
  shows. The writer's own reads are served by the overlay
  (section 7.2). A version cell that appears only at commit
  therefore changes nothing anyone can observe — the commit's
  publication step (`01` section 4.3) is the visibility point
  either way.

Deferral is also what makes abort cheap for the largest writes:
an unapplied entry has written no WAL records and no overflow
pages, so rollback has nothing to undo for it (section 7.4) and
no orphaned chain for recovery or vacuum to reclaim.

## 6. The spill file

### 6.1 One file per transaction

Each transaction that spills gets **its own spill file**, created
lazily at its first spill and unlinked at its terminal
transition. The alternative — one spill file per `Db` with
extents allocated to transactions — needs a free-extent
allocator, interleaves every spilling transaction's bytes in one
file, and makes one transaction's rollback a bookkeeping
operation inside a shared structure. The per-transaction file
makes rollback a single `unlink`, needs no allocator, and bounds
the number of spill files by the number of concurrently spilling
transactions. The cost is one extra open file descriptor per
spilling transaction, which is the right trade for readability.

- **Name and place:** `filepath + ".spill." + <txid>`, next to
  the DB file (the configuration and text log already live by
  the same next-to-the-database convention, `00` section 4.2).
  Transaction IDs are never reused across opens (they are seeded
  past the WAL maximum, `01` section 4.3), so a leftover file's
  name can never collide with a transaction of a later open.
- **Access:** positioned I/O (`pread`/`pwrite`) through the same
  POSIX-fd route as the disk manager (decision D2 of
  `jomodb-design/`), wrapped in the RAII file class. The file is
  append-only within the transaction: records are written at the
  tracked end offset and never modified.

### 6.2 No durability, by design

Spill writes are **never fsynced**, and the file carries **no
checksums**. The spill file is volatile staging inside one
open's lifetime: its contents matter only to the transaction
that wrote them, in the process that wrote them. A crash — of
the process or the machine — ends that transaction anyway, and
recovery never reads spill files (section 8). An I/O error on a
spill write or read is an ordinary `Error::Io` surfaced to the
operation that caused it (section 9.2); there is no torn-write
state to detect because there is no reader in any later open.

### 6.3 Record format and spill references

The file opens with a small header: an 8-byte magic
(`JSPILL01`), the owning transaction's ID (8 bytes), and 8
reserved bytes. The header makes the file self-describing for
debugging and lets open-time cleanup (section 8) confirm what it
is deleting.

After the header, a sequence of **spill records**, one per
spilled payload, appended in staging order:

| Size | Field |
|---|---|
| 8 | key length |
| 8 | value length (0 for a `Delete` key record) |
| 1 | kind: `Put` payload, or key-only (`Delete`, or a retained oversized key) |
| varies | key bytes |
| varies | value bytes (absent for key-only records) |

A **spill reference** — what the write-set entry keeps — is the
record's absolute file offset plus its key/value lengths and
kind, duplicated from the record header so a read can `pread`
exactly the payload and sanity-check the header it lands on.
The descriptor is a few dozen bytes: charged as bookkeeping,
never as payload.

## 7. Operation paths

### 7.1 Put and Delete

As section 5.2: validate, stage (memory or spill), lock, apply
if memory-staged. Nothing else about the operations changes
from `01`: the writer's-view table (`01` section 5.3) governs
what application does to the chain head, for applied entries at
`Put` time and for spilled entries at commit time alike.

### 7.2 Own reads resolve staged entries

`Get` and `ScanRange` overlay the transaction's own writes on
its snapshot (`01` section 2). The overlay consults the staged
write set by key:

- an applied entry is already in the chain and is found by the
  normal chain walk (creator = own transaction);
- an unapplied memory-staged entry answers from its staged
  bytes;
- an unapplied spill-staged entry answers by `pread`ing the
  value from the spill file (streamed into the result; charged
  as a transient copy, section 2);
- an unapplied `Delete` entry hides the snapshot version.

To keep the overlay from degenerating into a linear scan of the
write set per key, the staged write set maintains a hash index
from key to entry that references the entries' staged key
storage (never a second copy). Where a key has several entries
(section 4), the index maps the key to its **latest** entry —
the one the bullets above resolve against — and the earlier
entries are chained behind it in operation order, for
commit-time application (section 7.3) and rollback bookkeeping;
reads never walk that chain. A scan checks the index for
staged keys inside its range and merges them with the snapshot
walk in key order, as `01` section 5.2's overlay requires.

### 7.3 Commit streams spilled payloads

`Tx::commit` runs `01` section 4.3's protocol with one phase
inserted before the Commit record is appended:

1. **Apply spilled entries**, in operation order. For each
   unapplied entry: stream its payload from the spill file in
   bounded chunks — read a chunk, feed it to the same
   application path a memory-staged `Put` uses (overflow chain
   pages and their WAL records are produced page by page, per
   `03` and `06`; the payload is never assembled whole in
   memory). Peak extra memory for the phase is one chunk,
   charged as a scoped transient charge. The transaction still
   holds every key lock, so the equivalence argument of
   section 5.3 covers this phase too.
2. Append the Commit record, flush the WAL past it, publish,
   release locks, append the End record — `01` section 4.3,
   unchanged.

If application in phase 1 hits an I/O error, the commit fails
the way a commit-flush failure already does: the error is a
WAL/page I/O failure under the existing rules, including the
sticky-error poison if the WAL is involved (`00` section 6.3).
The spill file is left in place for open-time cleanup
(section 8); the poisoned `Db` must be reopened regardless.

### 7.4 Rollback unlinks

Rollback (`01`/`04`'s abort procedure) walks the staged write
set: applied entries are undone by ARIES undo exactly as `04`
specifies; **unapplied entries need no undo at all** — nothing
was logged or paged for them. The spill file is then unlinked
and the write set cleared, releasing every charge via RAII. A
deadlock victim and a lock-timeout abort take the same path:
having spilled entries changes nothing about abort.

## 8. Crash behaviour and file lifecycle

- **Spill files are never recovery input.** Recovery (`04`)
  reads the meta page and the WAL, nothing else. A transaction
  that spilled was, by definition, uncommitted at the crash
  (spilled payloads are pre-commit staging; committed data
  lives in pages and overflow chains), so its staged bytes are
  unreachable garbage by construction — no recovery rule needs
  to mention them.
- **Open deletes leftovers.** Before recovery runs, `DbInner`'s
  open scans the DB file's directory for `filepath + ".spill.*"`
  and unlinks every match — after checking each candidate's
  header first (section 6.3): the `JSPILL01` magic must match
  and the recorded owner ID must be plausible, because the name
  pattern alone does not prove this library wrote the file. A
  file that fails the check is left alone and its presence is
  noted in the text log (when one is configured). At that moment
  no transaction of this open exists, so every match that passes
  the check is a previous crashed open's leftover. (The scan is
  `std::filesystem` directory iteration — standard library,
  within the D2 boundary's spirit.)
- **Terminal transitions unlink.** Commit (after phase 1 has
  consumed the file) and rollback both unlink the transaction's
  spill file; a transaction that never spilled has no file and
  skips this.
- **Shutdown ordering.** `Db::shutdown()` stops the scheduler
  and then rolls back live transactions before its final
  checkpoint, as the existing shutdown/close protocol already
  does (`00` section 6.4); each such rollback unlinks its spill
  file, so a clean shutdown leaves no spill files behind. A
  spill handle still open after every live transaction has been
  rolled back is a bug, not a state: shutdown logs it at `ERROR`
  in the text log (when configured) and unlinks the file
  defensively rather than failing the shutdown.

## 9. Configuration and failure behaviour

### 9.1 The key

Registered in `00` section 4.4:

- **`memory.transaction_limit_bytes`** — int, default
  **268435456 (256 MiB)**. The soft limit on the sum of all live
  transactions' charged memory (section 2). **`0` disables the
  limit**: nothing spills, and staging behaves as the
  pre-enhancement library did. The default is chosen to be far
  above ordinary working sets (thousands of in-page transactions
  fit under it, so normal workloads never spill) and far below
  the 10 GB single-value maximum, so one huge `Put` reliably
  exercises the spill path instead of the machine's RAM. The
  shipped `jomodb.conf` gains the key at its default, like every
  registry key (`00` section 4.2).

### 9.2 Spill I/O failures do not poison the WAL

A spill write or read that fails with an OS error fails the
operation that caused it with `Error::Io` and aborts the
transaction (the staged state can no longer be trusted to
complete; rollback unlinks the file). It does **not** trigger
the WAL's sticky I/O poison: the WAL itself is intact, and the
poison's meaning — "the log can no longer be trusted" — would
be false. If the underlying cause is a full disk, later WAL
writes fail on their own merits and poison then. This is the
one place spill interacts with the sticky-error rule, and the
distinction is deliberate.

## 10. Invariants

1. The budget total is the sum of live charges; every charge is
   owned by exactly one RAII handle, and clearing a
   transaction's staged write set releases all of its charges.
2. A key is retained in exactly one staged copy per transaction;
   the lock list, created-version list, and overlay index
   reference it.
3. A payload is memory-resident whole or spilled whole, never
   split between the two.
4. Spilled payloads are pre-commit staging only. Nothing
   committed is ever read from a spill file; nothing in a spill
   file is ever recovery input.
5. Charging never blocks, and no transaction is aborted for
   memory alone.
6. An unapplied (spill-staged) entry has written no WAL record
   and no page change; rollback of such an entry is a no-op
   beyond unlinking the spill file.
7. At most one spill file exists per live transaction, and none
   survives a clean shutdown or the open-time cleanup of the
   next open.

## 11. Interpretations and open decisions

**Interpretations made in this document:**

- *The limit covers transaction memory only.* The requirement
  fixes the limit's value as "the sum over all transactions in
  the library", so shared infrastructure (buffer pool, WAL,
  lock table) is excluded and bounded by its own configuration
  (section 2). A whole-process cap would be a different feature.
- *Spilled entries apply at commit, not at `Put`.* This refines
  `01`'s apply-at-operation-time flow for spill-staged entries
  only; section 5.3 argues the observable equivalence under
  strict 2PL and snapshot reads. Memory-staged entries follow
  `01` unchanged.
- *Scan and `Get` results are charged but not spillable.* The
  API returns values whole; the library cannot spill what it
  must hand back in one object. The soft limit absorbs this
  (section 3.3); a streaming read API would be a public-API
  change and is out of this round's scope.

**Open decisions:**

- **OD-1 — Spill granularity as configuration.** *Chosen:* the
  1 MiB granularity is a named implementation constant.
  *Alternative:* a `memory.spill_granularity_bytes` key. One
  knob (the limit) is the operator-facing surface; a second
  knob invites combinations nobody has a workload story for.
- **OD-2 — One spill file per transaction.** *Chosen:* per
  section 6.1. *Alternative:* one per-`Db` spill file with
  allocated extents — fewer files, but an extent allocator and
  shared-file bookkeeping that the per-transaction file simply
  does not need.
- **OD-3 — Retroactive spilling.** *Chosen:* a staging decision
  is made once, when the payload is staged, and never revisited;
  no transaction's staged entries are spilled later under
  pressure from others. *Alternative:* spill a transaction's own
  earlier memory-staged entries when it stages more. There is
  little to retro-spill by construction (applied entries have
  released their value charges; retained oversized keys are
  spill-staged from the start), so the mechanism would guard a
  case the staging rules already prevent.
- **OD-4 — Charging recovery and background tasks.** *Chosen:*
  not charged (section 2). *Alternative:* a second, separate
  budget for non-transaction work. Their working memory is
  already bounded by the frame count and the vacuum/checkpoint
  work quanta; a second budget is bookkeeping without a
  failure it prevents.
