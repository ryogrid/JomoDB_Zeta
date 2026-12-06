# 03. WAL Record Set, Checkpoint, Log Truncation, and the Meta Page

This document specifies four connected pieces of the enhanced design:

- the WAL record set (section 2), including full-page-image (FPI)
  records (section 3);
- the checkpoint protocol (section 4);
- the log truncation rule (section 5);
- the meta page: its format, its update points, and the fast-restart
  path it enables (section 6).

Recovery itself — analysis, redo, and undo over these records — is
specified in `04-aries-recovery.md`; this document defines the records
and the durable state recovery consumes. The free space map whose
snapshot LSN the meta page stores is specified in
`05-vacuum-and-fsm.md`. Oversized keys and values are stored as
chains of dedicated overflow pages referenced from leaf cells
(`06-overflow-storage.md`); to the WAL, those are ordinary pages,
and this document specifies how their changes are logged.

## 1. The change from the current design, and why

The current design (`jomodb-design/05-wal-and-recovery.md`) uses a
**logical-only** WAL: an Update record names a key and carries the
key's before- and after-values, and recovery replays key operations
through the tree. Three properties of that design are given up by the
commission for this round, and each one forces the move to
ARIES-style **physiological** logging:

1. **The log is truncated.** A logical record can be replayed onto
   any tree shape, which is what let the old design replay from
   offset 0 forever. Once old log is deleted, recovery must be able
   to redo from a mid-log start point onto the pages actually on
   disk. That requires records that say *which page* changed and
   *what bytes* changed — physiological records — plus a dirty page
   table (DPT) that records, per page, the oldest record whose
   effect might not be on disk (its recLSN).
2. **Restart must not rescan the whole log.** Analysis in the old
   design walks every record from offset 0 to rebuild the committed /
   loser sets. ARIES replaces that with a checkpoint that persists a
   snapshot of the active transaction table (ATT) and the DPT, stored
   in the log and pointed to from the meta page (section 6). Restart
   loads the snapshot and scans only the log tail after it.
3. **Torn pages must be repairable without the whole log.** The old
   design's answer to a torn DB page was the D8(b) rebuild: replay
   the entire (never truncated) log onto a fresh file. With
   truncation that fallback mostly disappears. Its replacement is
   the FPI record (section 3): the first modification of a page
   after a checkpoint first writes a complete image of the page into
   the log, so any page modified since the last checkpoint can be
   reconstructed from the retained log alone, torn disk copy or not.

What does **not** change:

- Steal / no-force buffer management, and the WAL rule: a dirty page
  may be written back only after the WAL is durable through the
  record that last modified it. With the page-LSN convention below
  that is `flush_up_to(page_lsn)`: flush up to and including the
  whole record whose LSN is the page's page LSN. The log manager's
  watermarks are unchanged; what the argument denotes is the end of
  that record, not the byte at `page_lsn` itself.
- The commit durability point: `Tx::commit` appends its Commit
  record and flushes the WAL up to and including it before reporting
  success. Group commit remains incidental, exactly as today.
  Commit is also the only visibility point for a large write: the
  overflow pages a transaction fills beforehand are physical
  preparation, and no reader or recovery path may treat an overflow
  chain as reachable until a committed leaf version references it.
- The sticky I/O error policy: a failed WAL write or sync poisons the
  log manager, and from then on appends and flushes fail fast.
- LSNs are byte offsets and are never stored inside the record they
  identify (section 2.1) — only the addressing scheme widens, from
  "offset in the one WAL file" to "offset in the logical log stream"
  (section 5.2).
- The page LSN stamp convention changes: a page is stamped with the
  **LSN of the last record applied to it** (the convention of
  `04-aries-recovery.md`), not with that record's end offset as in
  the current design. ARIES redo compares page LSNs against record
  LSNs, so the stamp must be the LSN itself; the WAL rule above is
  stated so that `flush_up_to(page_lsn)` still covers the whole
  stamping record.

## 2. The WAL record set

### 2.1 Common framing

The envelope of the current design is kept unchanged: all integers
little-endian, and each record is

| Offset | Size | Field | Notes |
|---|---|---|---|
| 0 | 4 | total length | the whole record, including this field and the CRC; lets a scanner step record to record |
| 4 | 1 | record type | section 2.2 |
| 5 | 8 | transaction ID | 0 for records that belong to no transaction (PageImage is never one of those — see section 3; checkpoint records and the system records of section 2.6 carry 0) |
| 13 | 8 | prev LSN | LSN of this transaction's previous record; 0 = the transaction's first record |
| 21 | … | type-specific body | below |
| len−4 | 4 | CRC-32C | over all preceding bytes of the record |

A record's LSN is its byte offset in the logical log stream
(section 5.2); it is not a field of the record. As today, the scanner
stops at the first record that is incomplete or whose CRC fails —
the torn tail — and everything from there on is ignored.

### 2.2 Record types

| Code | Type | Written by | Body |
|---|---|---|---|
| 1 | Update | a transaction modifying a page | section 2.3 |
| 2 | Commit | `Tx::commit` | empty |
| 3 | Abort | rollback (runtime or recovery) | empty |
| 4 | End | after commit / abort processing completes | empty |
| 5 | CLR | undo, per undone Update | section 2.4 |
| 6 | PageImage | first modification of a page after a checkpoint, and first publication of a newly allocated page | section 3 |
| 7 | BeginCheckpoint | the checkpoint protocol | empty |
| 8 | EndCheckpoint | the checkpoint protocol | section 4.2 |
| 9 | FsmSnapshot | the checkpoint protocol | section 2.6 |
| 10 | PageRewrite | vacuum (system operation) | section 2.6 |

The old type 4 (the shutdown-only Checkpoint record carrying a
recovery-point LSN) is retired; the fuzzy checkpoint pair
(BeginCheckpoint / EndCheckpoint) replaces it, and the shutdown path
now runs the ordinary checkpoint protocol (section 4.3).

There is still no Begin record: a transaction's first record creates
its ATT entry, and a transaction that writes nothing leaves no trace
in the log. Read-only transactions remain invisible to recovery,
which is correct because they change nothing. (MVCC snapshot
assignment is a runtime concern of `01-mvcc-2pl.md`, not of the log.)

### 2.3 Update records — physiological

One Update record describes the changes one operation made to **one
page**. An operation that touches several pages (a split touches the
split page, the new sibling, and the parent) writes one Update record
per page, chained by prev LSN under the same transaction ID, in the
order the pages were modified.

Oversized keys and values do not change this rule for the pages
Updates do name. Overflow pages are write-once
(`06-overflow-storage.md` sections 2.2 and 5.1): an overflow page's
only WAL record is its first-publication PageImage (section 3.1,
trigger 2), and **no Update record ever names an overflow page** —
there is no second write to describe. A `Put` that materialises an
oversized payload therefore writes one PageImage per overflow page
plus the ordinary Update records for the leaf change (and any split
pages), whose spans carry the chain head PageIDs as ordinary cell
bytes. Spans are never aggregated across two pages, and no WAL record
ever carries a whole key or value body. A logical `Put` maps to a
number of records proportional to the number of pages it touches —
a multi-gigabyte payload means millions of small records — while its
Commit record remains a single small record.

Body:

| Size | Field | Notes |
|---|---|---|
| 8 | page ID | the page modified |
| 2 | span count N | 1..N contiguous byte ranges within the page |
| … | spans | N times: |

Each span:

| Size | Field | Notes |
|---|---|---|
| 2 | offset | byte offset within the 4 KiB page |
| 2 | before length B | |
| 2 | after length A | B and A may differ (an insert grows a range, a delete shrinks it) |
| B | before bytes | the range's content before the change |
| A | after bytes | the range's content after the change |

A slotted-page insert typically needs two spans (the slot array and
the cell content area); a compaction or a split rewrite may use more,
or one span covering most of the page. Spans within a record are in
ascending offset order and do not overlap. Redo applies the
after-images of the spans in order; undo applies the before-images in
reverse order. Both are byte-range writes at fixed offsets, so redo
and undo of an Update record require nothing of the page except that
it is the page named — no key search, no tree descent. This is the
property truncation depends on: an Update record is replayable onto
the on-disk page regardless of the tree's current shape.

The MVCC version metadata a write installs (creator / deleter
transaction IDs in the cell, per `01-mvcc-2pl.md`) is ordinary page
content as far as the WAL is concerned: it is inside the spans'
before/after bytes and needs no record fields of its own.

Size bound: the bound is per **record**, not per API operation. A
record holds at most a page's worth of after-images plus the same
of before-images — a full-page span pair is 2 × 4096 bytes plus
framing. The encoder must keep every Update (and CLR, section 2.4)
under 9 KiB: it coalesces nearby spans where that is cheaper, and
falls back to a single whole-page span rather than emitting span
descriptors that would breach the bound. Overflow pages never
carry Update records at all (they are write-once, above), so no
span bound is needed for them. No additional record-size cap
tied to the key/value size limits is needed: the configured maximum
(10 GB per key and per value by default) changes how many records
an operation writes, never how large one record can be. Data
records therefore always fit the log buffer's spill discipline,
as today.

### 2.4 CLR records

A compensation log record is written by undo (at runtime during
rollback, and during recovery) for each Update it compensates. Its
body is an Update body (same page / span layout, carrying the
after-image that undo installed) plus one field at the front:

| Size | Field | Notes |
|---|---|---|
| 8 | undo-next LSN | the LSN of the next record of this transaction that undo must process — the undone record's prev LSN. 0 = nothing left to undo |

Redo treats a CLR exactly like an Update. Undo follows undo-next
instead of prev LSN, so already-compensated records are never undone
twice; this is what makes crash-during-undo safe (`04-aries-recovery.md`).

### 2.5 Commit, Abort, End

- **Commit**: empty body. Appended by `Tx::commit`, then the WAL is
  flushed up to and including the record's end — the durability
  point, unchanged from the current design.
- **Abort**: empty body. Appended when rollback begins (runtime) or
  when recovery starts undoing a loser. From this record on, the
  transaction only writes CLRs.
- **End**: empty body. Appended when the transaction's commit or
  abort processing has fully completed (locks released, undo
  finished). It is *not* on the commit critical path: it is appended
  after the Commit flush, without a flush of its own. If a crash
  loses an End record, analysis sees a transaction that committed
  (or aborted) but did not end, and finishes it then — harmless,
  because everything End certifies is already durable. End exists so
  that checkpoint ATT snapshots and analysis can drop finished
  transactions instead of carrying them forever.

### 2.6 System records (transaction ID 0)

Some records belong to no user transaction. They carry transaction
ID 0 and prev LSN 0, are written by the storage layer itself, and
are **redo-only**: analysis creates no ATT entry for transaction 0,
and undo never follows a chain into them — no user transaction's
prev-LSN chain passes through a system record. (A structural change
triggered by a user transaction's forward operation is not a system
record at all — see the first bullet.) Three kinds exist:

- **Structural (SMO) records.** A split — and vacuum's page unlink
  (`05-vacuum-and-fsm.md`) — changes pages beyond the data change
  of any one logical operation, and how it is logged depends on
  whether a transaction context exists:
  - *A split triggered by a user transaction's forward operation*
    is logged as ordinary Update records (section 2.3) **under the
    triggering transaction**, in its prev-LSN chain: the split's
    page changes are part of that operation's physiological
    record. Redo applies them in log order like any other Update;
    undo compensates only the operation's data change and leaves
    the structure standing — a completed split is never logically
    undone, and the tree treats the extra sibling or level as
    ordinary structure, exactly as it tolerates a split in flight
    at runtime. If the transaction later aborts, its abort
    procedure appends a dummy CLR (below) marking the split's
    nested top action closed; the marker belongs to no chain and
    undoes nothing.
  - *A split with no transaction context* — one triggered by
    runtime rollback or by recovery undo, where the compensating
    transaction must not gain chain members beyond its CLRs — is
    logged as ordinary Update records (section 2.3) under
    **transaction ID 0**. Those records form a *nested top action*
    (`04-aries-recovery.md` section 2): the action is closed by a
    **dummy CLR** — a CLR record under transaction ID 0 with no
    spans and undo-next LSN 0 — certifying that it completed. If a
    crash interrupts the action before its dummy CLR, redo has
    applied a prefix of it; the tree's B-link invariants tolerate a
    half-completed split or unlink exactly as they tolerate one in
    flight at runtime, and no undo is ever attempted for it.

  Vacuum's page unlink has no transaction context by nature and
  always takes the transaction-0 form.
- **PageRewrite records** (type 10). A full-page *post-image*
  written by vacuum when it rewrites a page in place (compaction
  and version collection, `05-vacuum-and-fsm.md` section 4.2).
  The same record form also carries the one rewrite an overflow
  page can receive: the severing or relinking rewrite of a
  version batch's first page, whose post-image differs from the
  page only in its previous-batch field — written by vacuum
  when it collects older batches, or by an undo batch copy
  (`01-mvcc-2pl.md` section 3.4, `06-overflow-storage.md`
  section 2.2). In that use the page is a batch's first page,
  not a tree page; the record form, the transaction ID, and the
  redo rule are unchanged.
  Transaction ID 0; the body is PageImage's body (page ID + the
  complete 4 KiB image); redo installs the image verbatim if the
  page's page LSN is older than the record. PageImage (type 6,
  section 3) is the *pre-image* mechanism — written before a page's
  first modification after a checkpoint, under the modifying
  transaction — while PageRewrite is a *post-image* written by a
  system operation that has no undo. The two are never
  interchangeable: a PageImage establishes the base that the
  following records for the page apply onto; a PageRewrite
  replaces the page outright, and later records for the page apply
  after it in log order as usual.
- **FsmSnapshot records** (type 9). The free space map's snapshot
  — the full entry array of `05-vacuum-and-fsm.md` section 7 —
  appended by the checkpoint protocol as part of its step 4
  (section 4.1), before the EndCheckpoint record. The snapshot is
  **chunked by PageID range**: a snapshot of millions of pages
  (a single 10 GiB value is ~2.66 million chain pages, ~16 MiB of
  entries) does not fit one record or one WAL segment, so the
  checkpoint writes a sequence of FsmSnapshot chunk records, each
  carrying a contiguous PageID range of entries, its chunk index,
  and the total chunk count; the last chunk carries a final-chunk
  marker. The chunks of one snapshot are consecutive in the log,
  and the meta page records the LSN of the **first** chunk
  (section 6.2) as the snapshot's name. Completeness rule: restart
  accepts the snapshot if the set is internally complete —
  starting at that LSN, the chunks run consecutively with indices
  0…count−1, the final chunk carries the marker, and their PageID
  ranges are contiguous from the first tree page (page 2). The
  set's coverage is NOT required to reach the meta page's page
  count: under a fuzzy checkpoint the entry array is read at step
  4 while the EndCheckpoint carries step 2's page count, and
  allocation races both, so a set can legitimately cover fewer
  pages than the meta page names (a set covering MORE than the
  page count is rejected — no race explains that). Any internal
  shortfall — a missing or reordered chunk, a gap in the ranges,
  a missing final marker — makes the snapshot unusable and
  restart falls back to the FSM rebuild (`05` section 7). An
  accepted set is installed as the map's starting state and the
  open-time reachability rebuild then corrects it as always:
  entries for pages beyond the covered range, and any entry the
  intervening allocations made stale, are re-derived from the
  reachable pages. A torn or truncated snapshot is therefore a
  performance event, never a correctness one — the FSM is derived
  state.

### 2.7 Incomplete overflow chains

A transaction fills a new overflow chain page by page before it
commits, so a crash — or a runtime abort — can leave a complete or
partial chain that no committed leaf version references. Redo of a
chain is its PageImage records only (section 3.1): install-verbatim
recreates the pages, and that does not make the chain visible
(section 1) — visibility lives in the referencing leaf version,
which undo removes or never publishes.

Reclamation is the story of `06-overflow-storage.md` section 5.3,
stated here in WAL terms:

- **Abort cleanup frees the transaction's own chains directly.**
  At runtime, when a transaction's abort processing completes, it
  frees every chain it created; in recovery, the same happens for
  a loser when its undo completes (undo's PageImage skip rule
  collects the loser's overflow pages as it walks, `06` section
  5.3). No verification step and no epoch quarantine stand in the
  way: the chains were referenced only by the aborting
  transaction's own uncommitted versions — invisible to everyone
  else — and for chains freed by vacuum the snapshot pin is the
  argument (`06` section 5.3). **Version batches are not "the
  transaction's own chains" for this rule**: a batch created by
  a spill (`01` section 3.4) may hold committed versions, the
  spill persists across the abort, and the skip rule collects
  only value and key chain pages; a batch that undo empties is
  unlinked and freed through the epoch quarantine instead
  (`06` section 5.3).
- **Vacuum frees collected versions' chains** in the same round
  that collects the versions (`05-vacuum-and-fsm.md` section 5.3).
- **Freeing is unlogged.** The FSM is derived state (section 2.6's
  snapshot is a checkpoint optimisation, not an authority), so a
  chain free writes no WAL record. The failure mode of a crash
  mid-free is therefore a **leak, never corruption**: pages left
  marked in-use but referenced by nothing, recovered by the FSM
  rebuild's reachability pass (`05` section 7, `06` section 5.4)
  — the catch-all, not a per-chain audit on the recovery path.

Recovery itself performs no reachability scan: the frees it does
are the losers' own chains, enumerated from the losers' own
records during undo.

## 3. Full page images (FPI)

### 3.1 When a PageImage record is written

A PageImage record carries one complete 4 KiB page image. It is
written in exactly two situations, both expressing the same rule —
*a page's first logged state change since a known-good point is
preceded by a complete image of the page*:

1. **First modification after a checkpoint.** Before a transaction's
   first Update (or CLR) record for page P is appended, if P has not
   been modified by any record at or after the last **completed**
   checkpoint's EndCheckpoint LSN, a PageImage record for P is
   appended first, under the modifying transaction's ID and chained
   into its prev-LSN chain. The image is P's content **before** the
   pending modification is applied.
2. **First publication of a newly allocated page.** When a split (or
   initial creation) formats a new page and publishes it by linking
   it from an existing page, a PageImage record carrying the new
   page's content **as published** is appended as part of the same
   transaction, before any Update record may target the page. A new
   page has no meaningful before-image; the published content is the
   image.

Overflow pages meet only trigger 2. They are write-once
(`06-overflow-storage.md` section 2.2): each newly allocated chain
page is published with its as-published PageImage, and it is never
modified afterwards, so trigger 1 never fires for one — a chain
page's first-publication PageImage is its entire WAL footprint
(`06` section 5.1). A chain of N pages therefore has exactly N
PageImage records, one per page; there is no chain-level image
record, and no image record is ever larger than one page.

The runtime test for trigger 1 needs no per-page flag day: the buffer
pool frame for P remembers the page's page LSN, and the database
remembers `last_ckpt_end_lsn`, the EndCheckpoint LSN of the last
completed checkpoint. If `page_lsn(P) < last_ckpt_end_lsn`, no record
has modified P since that checkpoint completed (any modification
would have stamped P with that record's LSN, which is greater than
`last_ckpt_end_lsn` because the record was appended after the
EndCheckpoint), so the next modification writes an FPI first. A page read
fresh from disk gets its page LSN from its header, so the test works
identically for pages not currently resident. After the FPI is
appended, P's stamp advances past `last_ckpt_end_lsn` and no second
FPI is written for P until the next checkpoint completes.

### 3.2 Format and redo semantics

Body:

| Size | Field | Notes |
|---|---|---|
| 8 | page ID | |
| 4096 | page image | the complete page, exactly as it would be written to the DB file, including its header and checksum |

Redo semantics are *install verbatim*: if the page's on-disk page
LSN is older than the record (or the page cannot be read at all —
see below), the image replaces the page content and the page's stamp
becomes this record's LSN. Subsequent Update/CLR records for
the page then apply on top. For trigger 2 the install *is* the
page's creation during redo; for trigger 1 it re-establishes a
known-good base for the records that follow.

**Torn pages.** This is the mechanism that replaces the D8(b)
full-log rebuild. Suppose a page's write-back is torn (detected by
the page checksum when redo fetches it). Redo repairs it only from
a PageImage record at or after the page's recLSN in the DPT
(`04-aries-recovery.md` section 5): the image replaces the torn
bytes wholesale, without ever trusting them, and the Update/CLR
records after it apply on top. Such an image exists for every
modified page the DPT names. Trigger 1 precedes the first
modification after the last completed checkpoint, and that
modification is what put the page in the DPT; and the one gap
the trigger alone would leave — a page written back and then
re-dirtied by a span record within the same epoch, whose frame
recLSN names the span rather than the epoch's PageImage — is
closed by the snapshot's seed rule (section 4.1, step 2): the
snapshot seeds such a page at its epoch PageImage's position,
and the truncation bound follows the seeded redo point, so the
image is retained as well as reachable. The guarantee has one
remaining hole, and it is in how the DPT is seeded rather than
in the trigger itself. A page that is clean when a checkpoint
begins (and so absent from its snapshot) but is re-modified
inside the checkpoint's window has its DPT entry rebuilt from
that in-window record once the checkpoint's EndCheckpoint is
adopted; its pre-Begin FPI is then unreachable by the same gate,
and the completion-time truncation (section 5.1) may unlink it
as well. A torn page caught by that interleaving has **no**
PageImage at or after its recLSN even though it was modified
after the last completed checkpoint, and its tear need not have
come from the checkpoint's own write-back; the retained log
holds no image to repair it from, and open fails with
`Error::Corrupt`. (That interleaving was confirmed against this
design and the implementation by the formal proof effort; the
residual exposure is workload- and storage-dependent and is
quantified in the proof tree's probability model,
`lean/overview/torn-page-probability-model.md`.) The remaining
case — a page not modified since the last completed checkpoint,
torn by the checkpoint's own write-back — is the one the
checkpoint protocol's ordering (section 4.1) is designed to make
unreachable in practice. The design states the failure rather
than papering over it: recovery never proceeds on a page it
could not reconstruct.

## 4. The checkpoint protocol

Checkpoints are fuzzy in the ARIES sense: normal operation continues
while one runs, and the checkpoint does not define a single instant
at which the database was durable. It certifies a *redo point*: a
position in the log from which redo, given the DB file, reconstructs
the current state.

### 4.1 Steps

A checkpoint runs as follows. (Scheduling — how often, and by whom —
is `00-overview.md` / `05-vacuum-and-fsm.md` territory; this section
is the protocol each run executes.)

1. **Begin.** Append a BeginCheckpoint record (transaction ID 0) and
   flush the WAL up to and including it. Call its LSN `B`.
2. **Snapshot.** Taken just after the BeginCheckpoint record of
   step 1 is appended and flushed. Under the transaction /
   buffer-pool bookkeeping mutex, copy the ATT and the DPT:
   - ATT entry: transaction ID, status (running / committing /
     aborting), **first LSN** (the LSN of the transaction's first
     record), **last LSN** (its most recent record). First LSN is an
     addition to textbook ARIES, which keeps only last LSN; it is
     kept because the truncation bound (section 5.1) needs the
     oldest record undo may still walk to, and deriving it at
     recovery time would require the very log prefix truncation
     deletes.
   - DPT entry: page ID, recLSN (the LSN of the oldest record whose
     effect on this page might not be on disk — the page's stamp
     before its first modification since it was last known clean).
     One derivation applies to the copied value: the runtime also
     remembers, per page, the position of the PageImage most
     recently appended for it in the current checkpoint epoch
     (either trigger of section 3.1). The memory is keyed by page,
     so it survives the page's write-backs and frame evictions; a
     newer PageImage replaces an entry, and an entry is dropped at
     a checkpoint completion if its page is clean at that moment
     (a later first modification then fires trigger 1 against the
     new reference point and records a fresh entry, while a page
     still dirty keeps its entry). A page with such an entry is
     seeded at the entry's position instead of its frame recLSN —
     the seed rule of section 3.2. The redo point of section 4.2
     and the truncation bound of section 5.1 are computed from the
     seeded values, so the PageImage a seed names is both the
     first record redo reaches for its page and inside the
     retained log.
   The snapshot describes the state at `B`; transactions and dirty
   pages that arrive later are not in it and do not need to be.
3. **Flush the snapshot's dirty pages.** Write back every page in
   the DPT snapshot (through the buffer pool, honouring the WAL rule
   per page), then `::fsync` the DB file. On completion, every
   record with LSN < `B` has its effect durable in the DB file:
   pages dirtied before `B` are exactly the DPT snapshot's pages,
   and pages dirtied after `B` do not affect the claim.
4. **End.** Append the FsmSnapshot chunk records (section 2.6)
   carrying the free space map's entry array, then an EndCheckpoint
   record carrying the snapshot and
   the redo point (section 4.2),
   and flush the WAL up to and including them. Call the
   EndCheckpoint's LSN `E`. The checkpoint is now *completed*:
   `E` is a durable certificate that redo may start at the redo
   point given the current DB file.
5. **Publish to the meta page.** Write the meta page update of
   section 6.3 (last completed checkpoint = `E`, redo start, log
   start candidate, next-tx-id seed, root, page count, FSM snapshot
   LSN) to the
   alternate meta page and `::fsync` the DB file.
6. **Truncate.** Delete the log prefix below the bound of
   section 5.1, computed from this checkpoint's snapshot. Then sync
   the containing directory so the deletions themselves are durable
   (section 5.3).

If any step fails with an I/O error, the checkpoint aborts at that
step: the sticky-error policy applies to WAL failures as today, a
DB-file failure leaves the previous meta page and the untruncated
log in place, and no step's partial work endangers recovery — at
worst the next checkpoint retries from step 1. A checkpoint that
fails at step 5 or 6 has still completed for recovery purposes
(the EndCheckpoint record in the WAL is sufficient; the meta page
is an accelerator, section 6.4), it merely does not advance
truncation this round.

### 4.2 The EndCheckpoint record

Body:

| Size | Field | Notes |
|---|---|---|
| 8 | beginCheckpointLSN | the LSN `B` of the BeginCheckpoint record this checkpoint began with (section 4.1, step 1); analysis initialises from this snapshot and scans forward from `B` (`04-aries-recovery.md` section 4.1) |
| 8 | redo start LSN | the minimum recLSN over the DPT snapshot; if the DPT is empty, `E` itself (nothing before the EndCheckpoint needs redoing) |
| 8 | root page ID | the tree root at snapshot time |
| 8 | page count | the page-ID high-water mark at snapshot time |
| 4 | ATT entry count | |
| … | ATT entries | per entry: 8 tx ID, 1 status, 8 first LSN, 8 last LSN |
| 4 | DPT entry count | |
| … | DPT entries | per entry: 8 page ID, 8 recLSN |

The beginCheckpointLSN, redo start, and ATT/DPT snapshot are what
recovery loads (`04-aries-recovery.md`). Root page ID and page count duplicate the
meta page's fields inside the WAL on purpose: they are what makes
the both-meta-copies-corrupt fallback of section 6.5 possible.

### 4.3 Shutdown

`Db::shutdown` keeps its current external contract (abort all active
transactions, verify none remains, close the files) but its final
step is now an ordinary run of the section 4.1 protocol instead of
the old single Checkpoint record, followed by one extra meta write
setting the clean-shutdown flag (section 6.2). The checkpoint's ATT
snapshot at shutdown is empty by construction (all transactions were
aborted first), so the next open starts redo at the redo point with
an empty ATT — the fast path of section 6.4 in its purest form.

## 5. Log truncation

### 5.1 The bound

After a checkpoint completes (section 4.1, step 6), the log prefix
below

```
T = min( redo start LSN of the checkpoint,
         min first LSN over the checkpoint's ATT snapshot,
         the checkpoint's begin LSN B )
```

may be deleted. (With an empty ATT, `T` is the minimum of the redo
start LSN and `B`.) No record at LSN ≥ `T` may be deleted. The
three terms are the three ways recovery still reaches backwards:

- **Redo** starts at the redo start LSN — the oldest recLSN in the
  DPT snapshot — because a page dirty since before the checkpoint
  may need records from its recLSN forward. (FPI records do not
  lower this term: a page first modified after the checkpoint has
  its FPI after `E`, but a page dirty *across* the checkpoint is
  redone from its recLSN, which may precede `B`.)
- **Undo** of a transaction in the ATT snapshot walks its prev-LSN
  chain (and CLR undo-next links) back to its first record. The
  oldest such first record is the second term. Transactions that
  began after the snapshot are unaffected: all their records are
  after `B` > `T` by construction.
- **Analysis** restarts its scan at the BeginCheckpoint record
  itself (section 6.4; `04-aries-recovery.md` section 4.1), so `B`
  must survive as well.

Nothing else reads old log: analysis starts from the checkpoint's
BeginCheckpoint (section 6.4), never from the log's beginning. `T`
is therefore the exact bound — deleting anything at or above it
can lose a record redo, undo, or analysis needs; deleting below it
cannot.

### 5.2 Mechanism: segment files

The WAL becomes a sequence of **segment files** of a fixed size
(default 16 MiB; the configuration key is owned by
`00-overview.md`). For database path `/data/mydb`:

- segments are named `/data/mydb.wal.0000000001`,
  `/data/mydb.wal.0000000002`, … with the segment number in decimal,
  zero-padded to 10 digits, starting at 1;
- segment *n* holds the log-stream bytes
  [`(n−1) × segment_size`, `n × segment_size`);
- a record's **LSN is its offset in this logical stream** —
  `LSN / segment_size` identifies the segment, `LSN % segment_size`
  the offset within it. A record never straddles a segment boundary:
  if it does not fit in the current segment's remaining space, the
  segment is padded with zero bytes to its full size (a zero length
  field is not a valid record, so the scanner treats the padding as
  the end of that segment's content and moves on) and the record
  starts the next segment.

The segment size is a file-management granularity, not a limit on
record or object size. Every data record is page-bounded (under
9 KiB for Update/CLR, one page plus framing for PageImage), so a
fresh segment can always accept the next record, and the segment
size never needs to scale with the configured key/value maxima.
A multi-gigabyte write is a stream of such records spread across
as many segments as its page count requires; what grows is the
retained WAL volume until the next checkpoint's truncation catches
up (roughly one page image per newly published overflow page —
overflow pages are write-once and never modified later, so they
contribute no further records), not any single record or segment.

Truncation is then whole-file deletion: every segment whose entire
range lies below `T` — segment *n* with `n × segment_size ≤ T` — is
unlinked. The segment containing `T` is kept whole, so the retained
log may exceed the strict bound by up to one segment. The oldest
retained LSN (the first byte of the oldest surviving segment) is the
database's **log start LSN**; it is ≤ `T` and is what the meta page
records (section 6.2).

The alternative — one file, truncated in place — was rejected.
POSIX offers no truncate-from-the-front; the only in-place option is
hole punching (`fallocate(FALLOC_FL_PUNCH_HOLE)`), which is
Linux-specific, filesystem-dependent in its granularity, and leaves
a sparse file whose size no longer means anything, while buying
nothing over unlinking a segment. Segment files keep every
operation the log manager already performs (positioned reads and
writes, fsync of the current segment) and make truncation a single
atomic-per-file operation.

Consequences, stated once:

- The "exactly two files" property of the current design is given
  up: a database is now a small file family (DB file + one or more
  WAL segments). Deleting a database means deleting all of them;
  `Db::open` treats a gap in the segment sequence (a missing segment
  below the highest present) as `Error::Corrupt`.
- The log manager's position state generalises, it does not change
  shape: `buffer_base_lsn`, `next_lsn`, `written_lsn`, `flushed_lsn`
  are stream offsets, and the claim / flush discipline of the
  current design operates on the current segment, rolling to a
  freshly created next segment when one fills. Creating the next
  segment is followed by a directory sync, so a crash cannot leave
  a durable record in a segment whose existence is not durable.
- Only the current (tail) segment is ever written. Sealed segments
  are immutable, which is what makes unlinking them safe.

### 5.3 Crash cases around truncation

The ordering of section 4.1 is chosen so that every crash point is
safe:

- **Crash before step 5's meta fsync completes.** The durable meta
  page still names the previous checkpoint and the previous log
  start. No segment has been unlinked yet (unlinking is step 6), so
  the log the old meta points into is intact. Recovery proceeds
  from the older checkpoint: slower, identical result.
- **Crash during step 6 (some segments unlinked, some not).** The
  durable meta page already records the new log start LSN. Segments
  below it that still exist are simply never read — restart seeks
  to the log start, it does not enumerate from the lowest present
  segment — and a later checkpoint's step 6 retries their unlink.
  Segments at or above the log start are untouched by construction
  (only ranges entirely below `T` ≤ log start's segment end are
  unlinked — in fact only segments entirely below `T`, and the log
  start is the first byte of the first segment not entirely below
  `T`).
- **Crash after step 6 but before the directory sync.** Deleted
  segments may reappear in the directory after reboot on some
  filesystems. By the previous case this is harmless: they are
  below the log start and ignored, and the next truncation pass
  removes them again.
- **A segment at or above the log start is missing at open.** This
  cannot result from truncation; it means external deletion or
  filesystem damage. `Db::open` returns `Error::Corrupt` (and the
  fallback of section 6.5 does not apply — it repairs meta loss,
  not log loss).

## 6. The meta page

### 6.1 Location: two alternating copies

The current design's single meta page (page 0) has a torn-write
hole: a crash during its rewrite can leave neither the old nor the
new content readable, and several of its fields (root page ID, page
count) exist nowhere else. The enhanced design therefore keeps
**two meta pages: page 0 (copy A) and page 1 (copy B)**. Tree pages
start at page 2. Every meta update is written to the copy that does
*not* hold the current newest valid content, with a generation
counter one higher (section 6.2), followed by an fsync of the DB
file. At open, the valid copy with the higher generation wins; a
copy whose checksum, magic, or version fails is ignored. A torn
meta write therefore costs at most the update itself, never the
previous state — this is a double-write of exactly one page, paid
only at meta update points, not the double-write buffer the old
design declined for all pages.

Format version is bumped from 1 to 2. A version-1 database file is
not opened by the enhanced build (its meta page fails the version
check with both copies absent, which is `Error::Corrupt`); no
migration is provided, as the internal redesign is explicitly free
to change formats.

### 6.2 Format

Each meta page is one 4 KiB page:

| Offset | Size | Field | Notes |
|---|---|---|---|
| 0 | 8 | magic | ASCII `JomoDB02` |
| 8 | 4 | format version | 2 |
| 12 | 4 | page size | 4096; must match the compiled-in constant |
| 16 | 8 | generation | increases by 1 on every meta write; the higher valid generation is current |
| 24 | 8 | root page ID | current B-link tree root |
| 32 | 8 | page count | pages in the DB file = the page-ID high-water mark; the next PageID to allocate |
| 40 | 8 | next transaction ID | seed for the transaction ID counter at open |
| 48 | 8 | last completed checkpoint LSN | the EndCheckpoint LSN `E` of section 4.1; 0 = no checkpoint has completed |
| 56 | 8 | redo start LSN | the redo point stored by that EndCheckpoint |
| 64 | 8 | log start LSN | the oldest retained log byte (section 5.2); analysis never reads below it |
| 72 | 8 | log segment size | segment size the WAL was written with; a mismatch at open is `Error::Corrupt` (changing it would renumber every LSN) |
| 80 | 8 | FSM snapshot LSN | LSN of the first chunk of the most recent FsmSnapshot chunk set (section 2.6); 0 = no snapshot yet. The snapshot body and its maintenance: `05-vacuum-and-fsm.md` |
| 88 | 8 | created-with version | library version that created the file |
| 96 | 1 | flags | bit 0: clean shutdown — set by `Db::shutdown`'s final meta write, cleared by the first meta write of the next open |
| 97 | 7 | reserved | zero |
| 104 | 8 | log end at shutdown | the log end (`valid_log_end`) recorded by `Db::shutdown`'s final meta write; meaningful only when the clean-shutdown flag is set. Checked by the fast path of `04-aries-recovery.md` section 8 |
| 112 | 3972 | reserved | zero |
| 4084 | 4 | checksum | CRC-32C of bytes [0, 4084) |
| 4088 | 8 | reserved | zero |

As today, individual fields are conservative after a crash: the
effective page count at open is `max(meta.page_count, file size /
4096)`, and a stale root page ID still leads to the current root
through B-link sibling links. The checkpoint-derived fields
(48–72) are *not* conservative in that forgiving sense — they are
exact claims, and they are only written after the facts they state
are durable (section 6.3). The clean-shutdown flag is advisory
only: recovery's correctness never depends on it (an open that
finds it set still runs the fast-restart path of section 6.4,
which degenerates to "load the snapshot, scan an empty tail").

### 6.3 Update points and ordering

The meta page is rewritten, always to the alternate copy with
generation + 1 and always followed by an fsync of the DB file, at
exactly these points:

1. **Page allocation** (page count changes) and **root change** —
   the two points the current design already rewrites its meta
   page. The new fields are carried over unchanged from the
   in-memory copy of the current meta state.
2. **Checkpoint step 5** (section 4.1): after the EndCheckpoint
   record is durable in the WAL and the DB file has been fsynced
   with the snapshot's dirty pages. This write publishes
   `last completed checkpoint LSN`, `redo start LSN`, the new
   `log start LSN` candidate, and the current `next transaction
   ID`, root, and page count in one generation. The fsync that
   follows this write is what licenses step 6's unlinks: no segment
   is ever deleted on the strength of a meta state that is not
   itself durable.
3. **Shutdown**: after the final checkpoint's step 5, one further
   write sets the clean-shutdown flag and records the current log
   end in the log-end-at-shutdown field (section 6.2). (If this
   write fails,
   shutdown reports the failure like any other shutdown step, per
   its existing contract; the database is still fully recoverable,
   merely not marked clean.)
4. **Open, after recovery completes**: the first meta write of a
   session clears the clean-shutdown flag and refreshes
   `next transaction ID` past every ID recovery saw. This write may
   be folded into the first allocation / root-change write of the
   session if one happens first — the flag is advisory (section
   6.2), so deferring its clearing is safe.

A meta write that fails (I/O error on the write or the fsync)
returns `Error::Io` to the operation that triggered it, under the
same rules the current design applies to its meta writes; at
checkpoint step 5 it aborts the checkpoint before any truncation,
as section 4.1 states.

### 6.4 The fast-restart path

With a valid meta page, `Db::open` never reads log bytes below the
log start LSN and never scans records it does not need:

1. Read both meta pages; select the valid copy with the higher
   generation (section 6.5 if neither is valid).
2. Open the WAL segment sequence from the segment containing the
   log start LSN; a missing segment at or above it is
   `Error::Corrupt` (section 5.3).
3. Read the EndCheckpoint record at the meta page's
   `last completed checkpoint LSN` and load its ATT and DPT
   snapshots, its redo start LSN, and its beginCheckpointLSN `B`.
   (If no checkpoint has ever completed, the snapshot is empty and
   the scan of step 4 starts at the log start — which, since
   nothing was ever truncated, is 0: a first-restart full scan of
   a young database, exactly as today.)
4. Analysis (in the ARIES sense, `04-aries-recovery.md`)
   initialises the ATT and DPT from the snapshot and scans forward
   **from `B`, the checkpoint's begin LSN** — not from the log
   start. Starting at the begin, not the EndCheckpoint, is
   essential: the snapshot describes the state at `B`, and the
   records written while the fuzzy checkpoint was in flight (and
   after it) must be re-examined against it, so a transaction that
   committed during the checkpoint, or a page written back during
   it, is classified by its final state. The scan continues past
   the EndCheckpoint to the torn tail, fixing `valid_log_end`.
   The truncation bound (section 5.1) guarantees `B` is retained;
   the scan's cost is proportional to the log written since the
   checkpoint began, which the checkpoint schedule bounds.
5. Redo from the redo start LSN, then undo of the ATT's losers,
   per `04-aries-recovery.md`. New appends begin at
   `valid_log_end` in the tail segment, overwriting the torn tail
   as today.

No step reads the whole log, and no step reads any data page except
through the buffer pool during redo/undo. Restart cost is bounded
by checkpoint frequency, not by database lifetime — the property
the old design explicitly gave up and this round restores.

### 6.5 When the meta page is unreadable

Fallback ladder at open, in order:

1. **One copy valid** → use it. This is the expected torn-meta
   case and costs nothing.
2. **Both copies invalid** (checksum, magic, or version) **but the
   WAL segments are intact** → reconstruct the restart state from
   the log: scan the *retained* segments from the log's first
   present segment for the last EndCheckpoint record, and take
   from it the redo start LSN and the ATT/DPT snapshots, plus the
   root page ID and page count it carries (section 4.2 — the
   reason those fields are duplicated there). The next transaction
   ID seed is one past the maximum transaction ID seen in the
   scanned tail. Fresh meta pages (generation 1, both copies) are
   written from the reconstructed state before the open proceeds.
   This scan is over the retained log only — bounded by the same
   checkpoint interval as section 6.4 step 4, plus the search for
   the EndCheckpoint, which starts from the tail segment and walks
   backwards segment by segment, so in practice it reads at most a
   segment or two past the checkpoint. (Worst case — no
   EndCheckpoint in the retained log at all — the scan reaches the
   log start with an empty snapshot; that is the no-checkpoint case
   of section 6.4 step 3 and is still correct.)
3. **Both copies invalid and no EndCheckpoint is recoverable, or
   segments are missing** → the restart pointers are gone and, the
   log having been truncated, the D8(b) trick of replaying from
   offset 0 is no longer available in general: the records that
   built the current pages may have been deleted. The open returns
   `Error::Corrupt`. This is the accepted price of truncation, and
   it is why the meta page is double-buffered and why the
   EndCheckpoint duplicates the critical fields: reaching this rung
   requires losing both meta copies *and* the checkpoint record,
   three independently written and fsynced locations.

One case stays fully rebuildable, for completeness: if the
retained log still starts at LSN 0 (no truncation has ever
deleted a segment — true of any database whose checkpoints have
not yet advanced the bound past segment 1), rung 2's scan *is* a
full scan, and a D8(b)-style rebuild onto a fresh DB file remains
possible as a last resort for torn *data* pages that have no FPI
— a combination the FPI mechanism of section 3 is designed to
make unreachable. The rebuild procedure itself, where it still
applies, is unchanged from `jomodb-design/05-wal-and-recovery.md`
section 7.

## 7. Interpretations and open decisions

Interpretations made in this document, stated for review:

- **Physiological granularity is the page, with byte-range spans.**
  An Update record names one page and a list of (offset,
  before-bytes, after-bytes) spans, rather than whole-page
  before/after images (too large for every record) or key-level
  images (the old logical design, which truncation rules out).
- **FPI is one record type (PageImage) with two triggers** —
  first-modification-after-checkpoint (pre-modification image) and
  first publication of a new page (as-published image) — under one
  install-verbatim redo semantics, instead of two mechanisms.
- **Overflow payloads are logged page by page.** Oversized keys
  and values change the number of records an operation writes,
  never a record's shape or maximum size, and commit remains the
  only visibility point. A chain left behind by an aborted or
  crashed transaction is deferred garbage for vacuum (section
  2.7), never state recovery may reuse on sight.
- **The checkpoint flushes its DPT snapshot's pages.** Textbook
  fuzzy checkpointing does not flush data pages at all; flushing
  the snapshot's pages is what lets a *completed* checkpoint move
  the truncation bound in the same run, and at this design's scale
  the extra write-back is simple and bounded. Redo correctness
  does not depend on the flush (the DPT snapshot alone would
  suffice); truncation advancement does.
- **ATT snapshots carry first LSN as well as last LSN**, a small
  deviation from textbook ARIES, because the truncation bound
  needs the oldest record undo can reach without scanning the
  prefix being deleted.
- **EndCheckpoint duplicates root page ID and page count** so the
  WAL alone can reconstruct restart state if both meta copies are
  lost (section 6.5, rung 2).
- **Truncation deletes whole segments only**; the segment
  containing the bound is retained whole, so the retained log can
  exceed the strict bound by up to one segment (16 MiB by
  default).
- **The clean-shutdown flag is advisory.** It is recorded because
  it is nearly free and useful in tests and logs, but no recovery
  decision depends on it.

Open decisions:

- **Segment size (16 MiB default).** This document records the
  size in the meta page and treats a mismatch as corruption.
  `00-overview.md` settles the configuration question: the
  `wal.segment_size_bytes` key sets the size at creation time
  only; an existing database keeps the size in its meta page.
- **FPI for pages modified by recovery itself.** During redo, a
  page's first modification is a replay, not a new change, and
  writes no records; during recovery *undo*, CLRs are new records.
  `04-aries-recovery.md` section 6.1 settles the question: the
  trigger is honoured during recovery undo (a CLR is a new
  modification, and the torn-page repair argument needs the image
  exactly there).
- **Meta write frequency under allocation bursts.** Allocation and
  root change rewrite the meta page with an fsync each, as today;
  a split-heavy workload therefore fsyncs the DB file often. The
  current design accepts this; if it becomes a concern, batching
  meta updates (page count is conservative, section 6.2) is
  possible without format changes, but is not specified here.
- **Whether `Db::open` should attempt rung 2 automatically or
  only on an explicit repair path.** This document specifies it
  as automatic (mirroring D8(b)'s automatic rebuild), but it
  rewrites both meta pages, and an argument exists for making any
  open-time write opt-in. Owner's call.
