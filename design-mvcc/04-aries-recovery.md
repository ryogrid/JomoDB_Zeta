# 04. ARIES Recovery

This document specifies crash recovery for the enhanced JomoDB: the
ARIES algorithm (Mohan et al.), adapted to this store's B-link tree,
buffer pool, and WAL as redesigned in `03-wal-checkpoint-meta.md`.
It replaces the recovery procedure of `jomodb-design/05-wal-and-recovery.md`
(logical replay with per-key undo) in full.

## 1. What changes, and why

The old recovery was possible only because the log was never
truncated and records were purely logical: analysis scanned from
offset 0, redo replayed committed after-images through the tree,
and undo restored per-key before-images. That design cannot survive
log truncation — once old records are gone, a logical replay has
nothing to replay — and it cannot repair a torn page, because no
record holds a page image.

ARIES removes both limits by making the log **physiological**:
records name a page and a change within that page, redo repeats
history exactly (committed and uncommitted changes alike, in log
order), and undo walks per-transaction LSN chains, writing
compensation log records (CLRs) so that undo itself is redoable and
never has to be undone. Combined with full page images (FPI,
`03-wal-checkpoint-meta.md`) and fuzzy checkpoints that snapshot the
recovery state, restart work is bounded by the log retained since
the last completed checkpoint — which the meta page points to — and
never by the age of the database.

Three conventions change relative to the old design; everything else
in this document follows from them:

- **Page LSN is a record LSN, not an end offset.** A page's
  `pageLSN` header field holds the LSN of the most recent log record
  applied to that page. (The old design stamped the record's *end*
  offset, because its `flush_up_to` was byte-prefix based. ARIES
  redo compares LSNs, so the stamp must be the LSN itself; the WAL
  rule is restated in section 2 in LSN terms.)
- **Undo is chain-walking, not per-key.** The old per-key rule
  existed because runtime-aborted transactions release their locks
  and later transactions may rewrite their keys. ARIES avoids the
  problem differently: undo is *logical at the key level* (section
  6.3) — the compensation for an update locates the key afresh
  instead of assuming it still lives where the original record put
  it — so following `prevLSN` / `undoNextLSN` chains is safe even
  when pages have been reorganised since.
- **Recovery writes log records.** Undo appends CLRs and End
  records. Analysis and redo still write none. Crash-during-recovery
  is handled by the CLR mechanism itself (section 7), not by
  idempotent logical replay.

## 2. Inputs from the WAL and checkpoint design

This document relies on `03-wal-checkpoint-meta.md` for the record
set and file formats. The pieces recovery consumes are:

- **Physiological update records**: LSN, transaction ID, `prevLSN`
  (previous record of the same transaction, 0 = none), target page
  ID, and a redo/undo payload describing one change within that
  page as the byte spans of 03 section 2.3 — a list of (offset,
  before-bytes, after-bytes) ranges. Redo writes the after-bytes;
  undo writes the before-bytes in reverse span order.
- **CLR records**: like update records, plus an `undoNextLSN` field
  naming the next record of the transaction still to be undone
  (0 = none; the chain is exhausted).
- **Transaction records**: Commit, Abort, and End (the record that
  closes a transaction after its commit or undo is fully durable).
- **FPI records**: a full 4 KiB page image, written the first time a
  page is modified after a checkpoint (per 03). An FPI record is a
  redo-only record belonging to the modifying transaction.
- **Checkpoint records**: a BeginCheckpoint record and an
  EndCheckpoint record. The EndCheckpoint record carries (a) the LSN
  of its matching BeginCheckpoint record, (b) a snapshot of the
  active transaction table (ATT), and (c) a snapshot of the dirty
  page table (DPT) — the snapshots taken just after the
  BeginCheckpoint record is appended and flushed (03 section 4.1,
  step 2).
- **Meta page**: double-buffered (two slots, alternating sequence
  numbers, per-slot checksum, per 03). It holds the LSN of the last
  **completed** checkpoint's EndCheckpoint record, the first LSN of
  the retained log (the truncation point), and a **clean-shutdown
  flag** that `Db::shutdown` sets after its final checkpoint and
  clears on the next open.

The **WAL rule**, restated: a dirty page may be written back only
after the WAL has been flushed up to and including the record whose
LSN equals the page's `pageLSN`. Commit still flushes up to and
including the Commit record before reporting success. Buffer
management remains steal / no-force.

**Structural modifications.** Splits (and vacuum's page unlink,
`05-vacuum-and-fsm.md`) are *nested top actions*: their page changes
are logged with redo-only records, the action is closed by a dummy
CLR, and transaction undo never undoes them. A split that a crashing
transaction triggered therefore stays in the tree — as in the old
design — but now by an explicit mechanism rather than by the
absence of SMO records.

## 3. Recovery state: the ATT and the DPT

Recovery rebuilds two tables. Both also exist at runtime — the ATT
is the transaction manager's registry, the DPT is the buffer pool's
dirty-page bookkeeping — but recovery constructs its own copies from
the log and hands them over; nothing in the DB file is trusted to
describe them.

### 3.1 Active transaction table (ATT)

One entry per transaction that was active at the crash and has not
been fully ended. The commission requires ATT recording, so the
entry contents are stated exactly. An ATT entry is:

| Field | Meaning |
|---|---|
| `txId` | the transaction ID |
| `status` | `Running`, `Committing`, or `Aborting` (section 3.2) |
| `lastLSN` | LSN of the transaction's most recent record seen so far |
| `undoNextLSN` | LSN of the next record undo still has to process; meaningful only while undo is pending or in progress. During analysis it equals `lastLSN`; undo advances it (section 6) |
| `firstLSN` | LSN of the transaction's first record. Bookkeeping only: it lets recovery seed `next_tx_id` conservatively and gives diagnostics a transaction's full span. No phase branches on it |

A transaction enters the ATT at its first record (an update, an
FPI-bearing update, or an Abort record for a transaction whose
updates were all in the truncated prefix — see section 4.3). It
leaves the ATT only when its **End record** is seen (analysis) or
written (undo / commit completion). A Commit record alone does not
remove the entry; it changes the status to `Committing`. This is
the detail that makes crash-during-commit safe: a transaction whose
Commit record is durable but whose End record was lost is a winner
whose paperwork is unfinished, not a loser.

### 3.2 Transaction status transitions

```
(first record) ──► Running ──Commit record──► Committing ──End record──► (removed)
                     │
                     └──Abort record──► Aborting ──undo done, End record──► (removed)
```

`Running` at end of analysis = loser. `Aborting` at end of analysis
= loser whose undo was already in progress (at runtime, or in a
previous recovery attempt); undo resumes it. `Committing` = winner;
recovery finishes it by writing its End record (section 6.4).

### 3.3 Dirty page table (DPT)

One entry per page that may hold changes not yet on disk:

| Field | Meaning |
|---|---|
| `pageId` | the page |
| `recLSN` | the oldest LSN whose effect on this page might not be on disk — the LSN of the record that first dirtied the page since it was last written back |

Redo starts at the minimum `recLSN` over the DPT (section 5). A page
enters the DPT the first time a record touches it while it is absent
(with `recLSN` = that record's LSN); later records for the same page
do not change the entry. At runtime the buffer pool maintains the
same table: a frame's transition clean → dirty records the dirtying
record's LSN as `recLSN`, and a write-back removes the entry. The
checkpoint snapshots it (section 2); analysis rebuilds it (section
4).

## 4. Phase 1 — Analysis

Analysis determines: the ATT and DPT as of the crash, the set of
losers, the end of the valid log, and the maximum transaction ID
seen. It reads log records only; it never fetches a data page and
never writes anything.

### 4.1 Where analysis starts

1. Read both meta page slots; take the valid slot with the higher
   sequence number (per 03). If neither slot is valid, follow the
   fallback ladder of 03 section 6.5: reconstruct the restart
   state from the last EndCheckpoint record in the retained log
   (the search starts from the tail segment and walks backwards)
   and rewrite both meta slots from it, then proceed as below.
   Only when no EndCheckpoint is recoverable from the retained
   log does open fail with `Error::Corrupt` — with log truncation
   there is no full log left for a D8(b)-style rebuild (see open
   decision O1).
2. If the meta page's clean-shutdown flag is set, take the fast
   path of section 8 instead.
3. Read the EndCheckpoint record at the meta page's checkpoint LSN.
   Initialise the ATT and DPT from its snapshots — each ATT entry
   with `undoNextLSN` set to its `lastLSN` (section 3.1), since
   undo, if it comes, starts from the transaction's most recent
   record — and note its `beginCheckpointLSN`.
4. Scan forward from `beginCheckpointLSN` to the end of the valid
   log, applying the rules of section 4.2. Starting at the *begin*
   LSN, not the end LSN, is essential: transactions and dirty pages
   recorded in the snapshot are re-examined against every record
   written while the fuzzy checkpoint was being taken and after it,
   so a transaction that committed during the checkpoint, or a page
   written back during it, is classified by its final state, not by
   the snapshot.

The scan is bounded by the retained log: the truncation rule (03)
guarantees the BeginCheckpoint record of the last completed
checkpoint is never truncated away, so step 3's pointer is always
readable.

### 4.2 Per-record rules

The scanner steps record to record by the length field and verifies
each record's CRC, exactly as the old analysis did. The first
incomplete or CRC-failing record is the torn tail: scanning stops,
everything from there on is ignored, and `valid_log_end` is that
record's LSN. Records are then applied to the tables:

| Record | ATT effect | DPT effect |
|---|---|---|
| Update | add entry (`Running`, `lastLSN` = `undoNextLSN` = this LSN, `firstLSN` = this LSN) if absent; else set `lastLSN` = `undoNextLSN` = this LSN | add (`pageId`, `recLSN` = this LSN) if absent |
| FPI | as Update (it belongs to the modifying transaction) | add (`pageId`, `recLSN` = this LSN) if absent |
| CLR | as Update, except `undoNextLSN` = the CLR's `undoNextLSN` field | as Update |
| Commit | set status `Committing`, `lastLSN` = this LSN | — |
| Abort | set status `Aborting`, `lastLSN` = this LSN (add the entry if absent — a transaction whose updates were truncated can still have a live Abort) | — |
| End | remove the entry | — |
| BeginCheckpoint | none (passed over) | — |
| EndCheckpoint (a later one than the meta page's) | restart the scan from this checkpoint (see below) | restart the scan from this checkpoint (see below) |

The last rule covers a checkpoint that completed after the meta
page was last written — possible because the meta page is updated
as the checkpoint's final step (03), so a crash can leave a durable
EndCheckpoint record the meta page does not yet name. Adopting the
newer snapshot is safe for the same reason starting from the older
one would be: analysis continues from that checkpoint's begin LSN
conceptually — in implementation, the scan is already past it, and
the snapshot was taken at its begin, so every record between its
begin and the current scan position has already been applied on top
of the *older* tables. Replacing the tables wholesale at this point
would therefore *rewind* state. The correct implementation, stated
plainly: when the scan reaches an EndCheckpoint record newer than
the one analysis started from, **restart the scan** from that
checkpoint's begin LSN with its snapshots as the initial tables.
Checkpoints are infrequent and the retained log is short, so the
rescan is cheap; correctness by construction beats a merge rule.

### 4.3 Outputs

- `ATT`, with statuses — the loser set is every entry in `Running`
  or `Aborting`.
- `DPT`, with `recLSN` per page.
- `valid_log_end` — new appends resume here; the torn tail is
  overwritten by the next append, as in the old design.
- `max_tx_id` — the next transaction ID is seeded past it (and past
  the meta page's stored counter, as in the old design).

Note what analysis no longer does: it never looks at records older
than the last completed checkpoint's begin. Transactions whose every
record lies in the truncated prefix and that never committed are
invisible — and irrelevant: the checkpoint's guarantee (03) is that
all their page effects were either written back and undone, or the
pages were dirty at checkpoint time and are in the DPT snapshot with
a `recLSN` inside the retained log.

## 5. Phase 2 — Redo (repeat history)

Redo re-establishes the exact page state as of the crash, for
winners and losers alike. Undo then removes the losers' effects
from that faithful base — this ordering is what makes undo's
before-images meaningful.

1. Start at `redo_start = min(recLSN)` over the DPT. If the DPT is
   empty, there is nothing to redo.
2. Scan from `redo_start` to `valid_log_end`. For each record:
   - Skip non-redoable records (Commit, Abort, End, checkpoint
     records).
   - Skip a redoable record (Update, CLR, FPI) whose page is not in
     the DPT, or whose LSN is below that page's `recLSN` — the page
     was written back after this record, so its effect is on disk.
   - Otherwise fetch the page through the buffer pool. If
     `page.pageLSN >= record.LSN`, the change is already in the
     page image; skip the apply (this is the check that makes redo
     idempotent and lets it run over pages the crash left in any
     steal/no-force mix).
   - Else apply: for an Update or CLR, apply its redo payload to
     the page — write the spans' after-bytes at their recorded
     offsets (03 section 2.3). For an FPI, replace the whole page
     image with the record's image. Either way set
     `page.pageLSN = record.LSN` and mark the frame dirty.
3. Redo writes no log records. Pages it dirties are ordinary dirty
   pages; the buffer pool writes them back lazily under the WAL
   rule (their `pageLSN`s are all below `valid_log_end`, which the
   caller flushes before opening for business — in practice the
   recovery-end checkpoint of section 7 settles this).

A torn page — one whose on-disk checksum fails when redo fetches
it — is repaired by this pass whenever an FPI for the page exists
at or after its `recLSN`: the FPI replaces the image wholesale
before any physiological record is applied to it. If the torn page
has no FPI at or after its `recLSN` in the retained log, open
fails with `Error::Corrupt`. That is the expected case for a page
not modified since the last checkpoint and torn by the
checkpoint's own write-back (which the checkpoint protocol's
ordering in 03 is designed to exclude), but it is not the only
one: `03` section 3.2 records two seeding interleavings — a
span-valued recLSN carried in a checkpoint snapshot, and a page
re-modified inside a checkpoint window whose pre-Begin FPI
becomes unreachable — in which a page modified after the last
completed checkpoint also has no usable image. This is a
deliberate narrowing relative to the old D8(b) rebuild; see open
decision O1.

## 6. Phase 3 — Undo

Undo rolls back every loser, following LSN chains and writing CLRs,
until each loser's chain is exhausted and its End record is
appended. Undo runs with logging enabled: CLRs and End records are
ordinary appends at `valid_log_end` and beyond, flushed under the
usual rules.

### 6.1 The loop

Maintain, per loser, `undoNextLSN` (initialised from the ATT).
Repeat until no loser remains:

1. Pick the loser with the **largest** `undoNextLSN` (ties: any).
   Processing chains in globally descending LSN order keeps undo's
   page accesses in roughly reverse-log order and, more importantly,
   guarantees that when two losers touched the same page, the later
   change is undone first.
2. Read the record at `undoNextLSN`:
   - **Update record**: undo it (section 6.2 / 6.3). Append a CLR
     whose payload is the redo of the compensation and whose
     `undoNextLSN` is the undone record's `prevLSN`. Set the loser's
     `undoNextLSN` to the CLR's `undoNextLSN`.
   - **CLR record**: this step was already undone (by runtime
     rollback or a previous recovery). Do not undo it again — adopt
     its `undoNextLSN` and continue. This single rule is what makes
     crash-during-undo safe (section 7).
   - **PageImage (FPI) record**: it carries a page image, not an
     undoable change — redo has already installed it, and there is
     no before-image to restore. Skip it: adopt its `prevLSN` as
     the loser's `undoNextLSN` and continue. (The system records
     of 03 section 2.6 never appear on a transaction's chain at
     all, so undo never meets them here.)
   - **Abort record**: it carries no change; skip to its `prevLSN`.
3. When a loser's `undoNextLSN` becomes 0, its rollback is complete:
   append its End record, flush the WAL up to it, and remove the
   loser from the ATT.

Undo of one loser never waits for another's locks: recovery runs
before the database opens, no other transaction exists, and page
access is by latch only, as in the old recovery.

**FPI during recovery undo.** The FPI trigger of 03 section 3.1
applies to recovery undo exactly as it does to runtime rollback:
the first CLR a loser writes for a page since the last completed
checkpoint is preceded by a PageImage of that page, appended under
the loser's transaction ID and chained into its chain (undo then
steps over it by the PageImage rule above). Suppressing the
trigger during recovery would be unsound, not merely frugal: a
CLR is a new modification of the page, and if the page's on-disk
copy is later found torn, section 5's repair needs an image at or
after the page's recLSN — the records being undone cannot serve as
that image, because applying their spans requires an intact base
page. Honouring the one trigger for every writer keeps the rule
single and the torn-page argument uniform. (This settles the
question 03 section 7 left to this document.)

### 6.2 Physical compensation

For an update whose key still lives on the record's page — the
common case — the compensation is the physiological inverse in
03 section 2.3's terms: apply the record's spans' before-bytes to
the page in reverse span order, then stamp the page with the CLR's
LSN. The CLR carries the span list of that compensation (its own
before/after bytes), so redoing the CLR later reproduces it
byte-for-byte on the same page.

### 6.3 Logical undo and nested top actions

The physical inverse is not always applicable: a split may have
moved the entry to a sibling page, or vacuum may have compacted the
page, since the original record was written. Undo therefore first
checks, under the page's write latch, whether the record's page
still holds the entry at the recorded position with the recorded
after-image. If yes, section 6.2 applies. If no, undo falls back to
**logical undo**: locate the key through the tree (the ordinary
descent of `jomodb-design/03-b-link-tree.md`), identify within the
key's version chain the version whose creator transaction ID is
the loser's own (`01-mvcc-2pl.md` — the compensation acts on
exactly that version, never on a same-key version another
transaction created), and apply the before-image as a key-level
operation on whichever leaf currently holds the key's range —
restore the old value, re-insert the key, or delete it — logging
the compensation as a CLR against the page actually modified.
The chain searched is the **logical chain** of `01` section 3.4:
the in-leaf segment plus the spill batches behind it, in chain
order. A loser's version may sit in a batch — placed there by a
spill the loser itself performed, or by a winner's later spill —
and placement is not content: the version is identified by its
creator ID wherever it sits, and spill is no obstacle to the
identification. A target found in a leaf is compensated
physiologically, as above; a target found in a batch is
compensated by the batch copy of `01` section 3.4 — survivors
copied to a fresh batch with the compensation applied, published
by PageImage records, the inbound link switched by a system
PageRewrite — which is a nested top action in the sense of
section 2 below, closed by a dummy CLR that undo's chain steps
over. Logical undo is safe under chain-walking here
for the reason the old design's per-key rule identified: undo
processes a loser's records in reverse order and, across losers, in
descending LSN order, so when a key is undone, every later change
to that key has already been undone or belongs to a winner whose
redo has been applied — and a winner's write to the same key cannot
exist after a loser's write in a way the chain order would cross,
because the 2PL/MVCC layer (`01-mvcc-2pl.md`) never lets a
transaction overwrite a key whose latest version belongs to an
active transaction. Where that guarantee's edge cases live (aborted
runtime transactions whose keys were rewritten) is exactly where
logical, key-directed compensation matters: it restores the
before-image onto the key's *current* page, and the winner's later
version — held as a separate MVCC version, not as an overwrite of
the loser's — is untouched.

Splits encountered during undo are nested top actions (section 2):
if a logical-undo insert splits a leaf, the split's records are
the system records of 03 section 2.6 (transaction ID 0, closed by
a dummy CLR); undo's chain steps over them via `undoNextLSN` and
never attempts to un-split. Undo never merges pages, mirroring the
tree's no-merge policy.

### 6.4 Finishing winners

Transactions in `Committing` status need no undo. Once undo of the
losers is done, recovery appends an End record for each of them and
flushes. (Their Commit records were already durable — that is what
`Committing` means — so this is bookkeeping, done so the next
analysis starts from an empty ATT.)

## 7. Crash during recovery, and the recovery-end checkpoint

Recovery is restartable at every point, by construction:

- **Crash during analysis**: nothing was written; start over.
- **Crash during redo**: redo wrote no log records and its page
  changes are ordinary dirty pages, some possibly written back.
  The next attempt re-runs analysis (the ATT/DPT it rebuilds are
  the same — the log did not change) and re-runs redo; the
  `pageLSN >= LSN` check skips whatever the previous attempt
  already applied and had written back.
- **Crash during undo**: the CLRs and End records written so far
  are in the log. The next analysis sees them: transactions whose
  End record landed are gone from the ATT; the rest have
  `undoNextLSN` initialised from their latest record — which is a
  CLR pointing past the already-undone prefix (section 6.1, rule
  2). Undo resumes exactly where it stopped. No step is ever undone
  twice, and no CLR is ever undone (a CLR's own compensation is
  final; if a CLR is encountered as a loser's *latest* record
  during a later undo pass, rule 2 skips it).
- **Idempotence invariant**: for any prefix of recovery's own
  writes, re-running recovery converges to the same final state —
  the committed transactions' effects, and nothing else.

After undo completes, recovery takes a **checkpoint** (the ordinary
fuzzy checkpoint of 03, run once synchronously): all pages dirtied
by redo/undo are written back, the EndCheckpoint record snapshots an
empty ATT and an empty DPT, and the meta page is updated to name
it. The next restart therefore starts from a clean, short tail
(section 8's conditions are *not* thereby met — the shutdown flag
stays clear — but analysis has almost nothing to scan and redo
almost nothing to apply). If this checkpoint fails, open fails with
that error; the log still describes a fully recoverable database,
so a retry is safe.

## 8. The clean-shutdown fast path

`Db::shutdown` (unchanged public contract) aborts every active
transaction, writes back all dirty pages, syncs the DB file, takes
a final checkpoint, and — as its last durable act — sets the meta
page's clean-shutdown flag and records the log end. The next open
checks, in order:

1. Meta page valid, clean-shutdown flag set.
2. The WAL's size equals the log end recorded at shutdown (no
   appends since; a torn or extended tail means the shutdown did
   not complete cleanly, whatever the flag says).
3. The EndCheckpoint record at the meta page's checkpoint LSN
   verifies (CRC) and its snapshots are an empty ATT and an empty
   DPT.

If all three hold, recovery is skipped entirely: the ATT and DPT
start empty, `next_tx_id` comes from the meta page, the buffer pool
starts empty, and the database opens. No log record is read beyond
the one checkpoint record, and no data page is read at all. If any
check fails, the flag is ignored and the full path of sections
4–7 runs — the flag is an optimisation hint, never evidence. The
flag is cleared (in the meta page's next write, and in memory
immediately) as soon as the database opens for writes, so a later
crash cannot inherit it.

## 9. Worked example

A small trace. LSNs are byte offsets, as always. Before the trace,
the last completed checkpoint is C0: BeginCheckpoint at 1000,
EndCheckpoint at 1400, whose snapshots say ATT = {T1: Running,
lastLSN 900}, DPT = {P7: recLSN 880}. The meta page names 1400.

| LSN | Record | Notes |
|---|---|---|
| 1450 | Update T2, P5, insert k1 | T2 begins |
| 1520 | Update T1, P7, update k2 | |
| 1590 | FPI T2, P9 | T2 first touches P9 after C0 |
| 1660 | Update T2, P9, insert k3 | |
| 1730 | Commit T2 | |
| 1780 | Update T3, P5, delete k4 | T3 begins |
| 1850 | Update T1, P5, insert k5 | |
| 1920 | Abort T3 | runtime abort begins |
| 1970 | CLR T3 (undoes 1780, undoNext 0) | runtime undo of T3 |
| 2040 | End T3 | |
| — | **crash** | P5 on disk has pageLSN 1450 (T2's insert reached disk; 1780/1850 did not). P7 on disk has pageLSN 800. P9 never reached disk (pageLSN 0 / stale) |

**Analysis** (start: ATT/DPT from C0's snapshot, scan from 1000 —
the records between 1000 and 1400 confirm the snapshot and change
nothing; shown from 1450):

| After LSN | ATT | DPT |
|---|---|---|
| (snapshot) | T1: Running, last 900, undoNext 900 | P7: 880 |
| 1450 | + T2: Running, last 1450 | + P5: 1450 |
| 1520 | T1: last 1520, undoNext 1520 | P7: 880 (unchanged) |
| 1590 | T2: last 1590 | + P9: 1590 |
| 1660 | T2: last 1660, undoNext 1660 | P9: 1590 |
| 1730 | T2: **Committing** | |
| 1780 | + T3: Running, last 1780 | P5: 1450 |
| 1850 | T1: last 1850, undoNext 1850 | P5: 1450 |
| 1920 | T3: **Aborting**, last 1920 | |
| 1970 | T3: last 1970, undoNext **0** | P5: 1450 |
| 2040 | T3 removed (End) | |

Losers: **T1** (Running, undoNext 1850). T2 is Committing — a
winner. T3 is already fully undone and ended; recovery ignores it.
`valid_log_end` = 2090 (end of the End record).

**Redo** from min recLSN = 880. Records for P7 from 880: 1520 —
fetch P7, pageLSN 800 < 1520, apply, pageLSN := 1520. P5 from 1450:
1450 — pageLSN already 1450, skip apply. 1780 (T3's delete) —
pageLSN 1450 < 1780, **apply** (repeat history: even a loser's, even
an already-undone one's, change is redone; its CLR comes later in
the log). 1850 — apply. 1970 (CLR) — apply its compensation
(re-insert k4), pageLSN := 1970. P9 from 1590: FPI — replace image,
pageLSN := 1590; 1660 — apply. Redo ends; the pages now reflect the
crash moment exactly, including T1's uncommitted insert of k5 and
T3's redone-then-compensated delete.

**Undo**: only T1, undoNext 1850. Record 1850 (insert k5 into P5):
k5 is still on P5 — physical compensation: erase it; append CLR at
2090 with undoNext = 1850's prevLSN = 1520. Record 1520 (update k2
on P7): restore the before-image; append CLR at 2160, undoNext =
1520's prevLSN = 900. Record 900 (update k7 on P7): restore its
before-image; append CLR at 2230 with undoNext = 0. Chain
exhausted: append End T1 at 2300, flush. Then End T2 (the
Committing winner) at 2350. Recovery-end checkpoint follows
(section 7).

One step of that trace deserves emphasis: record 900 lies *before*
the checkpoint's begin LSN (1000), yet undo had to read it, because
T1 was already active at C0 and its chain reaches back past the
checkpoint. This is why the truncation rule (03) has the clause it
does: **the log is never truncated below any LSN reachable by
following `prevLSN` chains from the checkpoint snapshot's ATT
entries** — truncation stops at the oldest record a snapshot
transaction may still need for undo, not merely at the checkpoint
begin. This document depends on that clause (assumption A5).

## 10. Interpretations and open decisions

Interpretations made in this document (not stated verbatim in the
commission):

- **I1.** Page LSN becomes the applied record's LSN, replacing the
  old end-offset stamp. ARIES redo comparisons require it; the WAL
  rule is restated accordingly (section 2).
- **I2.** The EndCheckpoint record carries its BeginCheckpoint LSN
  (needed for analysis to start at the begin, section 4.1) in
  addition to the ATT/DPT snapshots the commission names.
- **I3.** Runtime rollback also writes CLRs (not just recovery
  undo), so a runtime abort's undo is redoable and resumable by the
  same machinery. The old design wrote no undo records at runtime;
  this is a deliberate change, required for section 7's crash
  cases to close.
- **I4.** Splits and vacuum unlinks are nested top actions closed
  by dummy CLRs, rather than unlogged (old design) — with
  physiological logging, an unlogged page change would be
  unrecoverable once the log is truncated.

Open decisions for the owner:

- **O1.** Torn page with no FPI in the retained log: fail the open
  with `Error::Corrupt` (this document's choice), or retain a
  rebuild fallback? A rebuild is no longer generally possible —
  truncation discarded the early log — so the fallback could only
  cover tears in pages the retained log fully describes. Options:
  (a) fail, relying on FPI + checkpoint write ordering; (b) attempt
  FPI-only repair and fail only if that fails (equivalent to (a) in
  outcome, more code); (c) keep a periodic full-image snapshot
  outside the WAL (a second file — changes the two-file rule).
  Recommendation: (a).
- **O2.** Recovery-end checkpoint (section 7): mandatory before
  open returns (this document's choice; costs one checkpoint per
  crash-open, makes every subsequent restart short), or lazy —
  leave it to the background scheduler, accepting that a second
  crash soon after redoes the same tail. Recommendation: mandatory;
  it is also what makes the fast path's conditions cheap to reach
  after a graceful shutdown.
- **O3.** Whether analysis's rescan on meeting a newer EndCheckpoint
  (section 4.2) is acceptable, versus the meta page being updated
  *before* the EndCheckpoint record is considered durable (which
  would invert 03's ordering and needs 03's agreement). This
  document assumes 03's ordering (record first, meta second) and
  pays a rescan.
- **O4.** Undo's cross-loser order (globally descending undoNextLSN,
  section 6.1) versus per-loser chains run to completion one
  transaction at a time. Descending order is textbook ARIES and
  bounds same-page interference; per-loser is simpler to explain
  and test. Either is correct; pick one before implementation so
  the tests pin it.

## 11. Assumptions about sibling documents

Relied on from `03-wal-checkpoint-meta.md` (written in parallel;
flagged here so the design review can check them):

- A1. The record set includes FPI, CLR (with `undoNextLSN`), End,
  BeginCheckpoint, and EndCheckpoint records, physiological in
  form, with per-record CRC and length framing as in the old
  format.
- A2. Checkpoints are fuzzy; the EndCheckpoint record carries ATT
  and DPT snapshots taken at its BeginCheckpoint, and the begin
  LSN (I2 above).
- A3. FPI is written on the first modification of a page after a
  checkpoint, before (at a lower LSN than) the modifying record.
- A4. The meta page is double-buffered and holds: the last
  completed checkpoint's EndCheckpoint LSN, the retained log's
  first LSN, and a clean-shutdown flag set by `Db::shutdown` and
  cleared on open.
- A5. The truncation rule never removes: the last completed
  checkpoint's BeginCheckpoint record, any record at or after the
  DPT snapshot's minimum recLSN, or any record reachable by
  following `prevLSN` chains from the ATT snapshot's entries
  (section 9's trace depends on the last clause).
- A6. `Db::shutdown`'s final checkpoint leaves an empty ATT and an
  empty DPT (it aborts all transactions and writes back all dirty
  pages first, per the unchanged public contract).

Relied on from `01-mvcc-2pl.md`: A7. A transaction never overwrites
a key whose latest version belongs to another active transaction
(write/write conflicts are resolved by lock wait or abort, not by
in-place overwrite), which is the premise of section 6.3's logical
undo.
