# 05. Free Space Map and Vacuum

This document specifies two cooperating pieces of the enhanced
JomoDB: the **free space map (FSM)**, which tracks how much usable
space every tree page has and accounts for every overflow page,
and **vacuum**, the background process
that reclaims the garbage MVCC leaves behind. Both are new; the old
design had neither (deletes left holes that only a later insert into
the same page compacted away, and pages were never reused).
Oversized keys and values live in overflow chains of dedicated
pages referenced from leaf cells (`06-overflow-storage.md`); the
FSM tracks those pages individually, while vacuum always collects
them a whole chain at a time (sections 2 and 4).

## 1. What the FSM is for — and what it is not for

In a B-link tree an insert must go to the one leaf whose key range
contains the key. Free space elsewhere is irrelevant to it, so —
unlike a heap store — the FSM **never redirects an insert** to a
different page. Its consumers are exactly three:

1. **Vacuum targeting** (section 4): finding the pages where
   reclaimable garbage is concentrated — and, for overflow chains,
   the chains whose total garbage is worth collecting.
2. **Page reuse** (section 5): knowing which pages have been
   unlinked, or detached from an overflow chain, and may be handed
   out again by the allocator.
3. **The fragmentation trigger** (section 6): deciding, from totals,
   when a vacuum round is worth running.

Stating this up front matters for the safety design: because no
correctness-critical path *follows* the FSM to find data, the FSM is
a **hint structure**. A stale entry can cause a missed vacuum
opportunity or a suboptimal split; it can never cause a wrong
lookup. The one exception is the free-page list (consumer 2), where
a wrong entry could hand out a live page. Section 5 therefore
builds the free list from logged unlink operations only, never from
FSM space figures.

## 2. FSM contents and granularity

For every page from PageID 2 up (pages 0 and 1 are the meta page
copies of `03-wal-checkpoint-meta.md`) — tree leaf, tree internal,
or overflow — the FSM stores:

| Field | Type | Meaning |
|---|---|---|
| `freeBytes` | `uint16_t` | for a tree page: bytes an insert could use after compaction: the free gap **plus** hole bytes (`free_space() + (content region size − live_content_bytes())` in the page layer's terms). For an overflow page: always 0 — a chain's unused tail bytes are private to that chain, are never offered to another allocation, and are not FSM-managed |
| `garbageBytes` | `uint16_t` | for a tree page: estimated reclaimable bytes *within* the used region: dead versions, collectable tombstones, and holes — the part of `freeBytes` that is not already a clean gap, plus dead bytes still counted as live content. For an overflow page: 0 while its chain is retained, and the full page size (4096) once the whole chain is collectable — collection releases the page itself, so the page is the unit of account. A version batch (`01-mvcc-2pl.md` section 3.4) follows the same rule with the batch as the chain: 4096 per page once **every** record in the batch is collectable, 0 while any record survives — batches are collected whole (section 4, class 5), so a partially collectable batch's garbage is deliberately not figured. A leaf entry never counts overflow payload bytes; a version's in-leaf bytes and its chains' pages are accounted exactly once, in their own entries |
| `kind` | enum | `TreeLeaf`, `TreeInternal`, `Overflow` — read from the page header whenever the entry is recomputed |
| `state` | enum | `InTree` (tree page, linked), `Empty` (tree page, in tree, zero live entries), `InUse` (overflow page, member of a retained chain), `Free` (unlinked/detached, reusable), `Quarantined` (unlinked/detached, not yet reusable — section 5.3) |

Granularity for tree pages is the **exact byte count**, not buckets
or fractions.
A page is 4 KiB, so a `uint16_t` holds any figure exactly; exact
counts keep the code and the tests simple (a page's FSM entry can be
asserted equal to a recomputation from its image). Overflow pages
deliberately use page granularity instead: nothing inside a
retained chain page is reclaimable, and nothing outside the chain
may use its free tail, so finer figures would buy nothing. The
memory cost — 6 bytes per page, ~6 MB per million pages before
alignment — is irrelevant at this store's scale. Bucketed schemes
exist to save memory in much larger systems; readability wins here.

**In-memory structure.** One `std::vector<FsmEntry>` indexed by
PageID (slots 0 and 1 unused — the meta pages), plus a
`std::unordered_set<PageId>` for the
`Free`/`Quarantined` lists' membership queries (the vector's `state`
field is authoritative; the sets are accelerators rebuilt from it).
A single `std::mutex` guards the FSM. Every access is a short
in-memory update or lookup; no FSM lock is ever held across page
I/O or while holding a page latch (updates are published *after*
the page operation completes and its latch is released — section
3). The FSM lives in `DbInner` next to the buffer pool.

Internal pages are tracked identically. Their `garbageBytes` is
normally 0 (separators are not versioned), but splits and separator
postings change their `freeBytes`, and an internal page can become
`Empty`-adjacent in one specific sense: it can end up routing to a
single child after unlinks (section 5.4).

## 3. Update points

An FSM entry is **recomputed from the page image**, never
incrementally adjusted: after any operation that dirties a page, the
code that holds the page fetches its post-operation figures from the
`TreePage` accessors and publishes them. Recompute-don't-delta is
slightly more work per operation and eliminates an entire class of
drift bugs; it also gives the design its self-healing property —
any page touched for any reason gets a correct entry.

| Event | FSM action |
|---|---|
| Insert / update / delete in a leaf (incl. MVCC version creation, per `01-mvcc-2pl.md`) | recompute the leaf's entry after the operation |
| Leaf or internal split | recompute both pages; create the new page's entry |
| Separator posting (insert into internal page) | recompute the internal page |
| Page freshly allocated and formatted | create entry (`freeBytes` = empty-page capacity, state `InTree`) |
| Overflow page freshly allocated and formatted | create entry (`kind` = `Overflow`, state `InUse`, both figures 0) |
| Overflow page written after creation | **does not occur**, with one exception — an overflow page is written exactly once, at creation (the row above); it is never filled further, extended, or modified afterwards (`06-overflow-storage.md` section 2.2). The exception is the previous-batch field of a version batch's first page, rewritten by vacuum's severing or an undo batch copy (`06` section 2.2): the rewrite changes no figure (reachability and collectability are untouched by it), so it needs no FSM action. Reachability and garbage status are not image-derived in any case — see below |
| Vacuum evaluates a version whose payload is overflowed | refresh the whole chain's `garbageBytes` from the version's collectability (section 4): 0 while retained, 4096 per page once collectable |
| Vacuum evaluates a group with spill batches | refresh each batch page's `garbageBytes` from the batch's whole-batch collectability (section 4, class 5): 4096 per page once every record in the batch is collectable, else 0 |
| Vacuum rewrites a page (section 4) | recompute; possibly transition state |
| Vacuum unlinks a tree page (section 5) | state → `Quarantined`, `freeBytes`/`garbageBytes` = 0 |
| Vacuum frees an overflow chain (section 5.3) | every page of a value or key chain → `Free` directly; every page of a version batch → `Quarantined` (version batches are the one quarantined overflow family — section 5.3) |
| Buffer pool eviction / write-back | **none** — eviction does not change content |
| Redo applies a record to a page during recovery | recompute at the end of recovery for every page redo touched (section 7) |

The tree layer reports the figures through the same call that marks
the page dirty (the stamp path in `Tree::put`/`erase`), so no
operation site can forget: dirtying a page and updating its FSM
entry are one combined step from the caller's point of view.

One deliberate exception to recompute-from-image: an overflow
page's `garbageBytes` depends on the *referencing version's*
collectability (the horizon, the successor's commit sequence, the
creator's published outcome), which the page image does not know.
It is refreshed when vacuum evaluates the version — vacuum is the
only consumer of the figure, and it evaluates a leaf's versions
before acting on them, so a stale 0 can delay a chain's collection
to the round that examines its leaf, but can never collect a chain
early.

## 4. Vacuum: what it collects

Vacuum reclaims five kinds of garbage. The first three live in
leaf pages; the fourth is the overflow chains those leaves
reference; the fifth is the spill batches of `01` section 3.4,
which hold versions that no longer sit in any leaf. Where a
version's key or value is oversized, its bytes sit in an overflow
chain (`06-overflow-storage.md`) and only a small reference cell
sits in the leaf. Chain ownership follows `06` section 2.3, and
the collection units follow it: a version's **value chain belongs
to that version**, so the collection unit for a version is the
reference cell in the leaf plus every page of its value chain.
The **key chain belongs to the key** — it is shared by all of the
key's version cells in the leaf — so it is part of no single
version's collection unit and is freed only when the key's last
version cell is collected. A **version batch belongs to the
key's version group**, so its collection unit is the whole batch:
classes 1–3 below decide *which versions* are collectable,
wherever they sit, and class 5 turns that into the whole batches
that can actually be released. No rule below ever collects part
of a chain or part of a batch: a chain is retained in full while
its owner is retained, and released in full once the owner is
collectable.

1. **Dead MVCC versions.** Under `01-mvcc-2pl.md`, a key's versions
   form a chain, newest first. A non-newest version V, superseded by
   version V′, is dead when V′'s commit sequence is **at or below
   the vacuum horizon** (section 4.1): every active snapshot is then
   guaranteed to see V′ or something newer, so no reader can still
   need V.
2. **Tombstones.** A tombstone is the newest version of a deleted
   key. It is collectable when its delete commit sequence is at or
   below the horizon: every active snapshot already sees the key as
   deleted, so the marker itself can go and the key becomes simply
   absent. A tombstone that is *not* the newest version is just a
   dead version under rule 1.
3. **Aborted versions.** A version whose creator transaction aborted
   (at runtime or in recovery) was never visible to anyone. It is
   collectable as soon as the creator's finished outcome is
   published as `aborted` in the status table of
   `01-mvcc-2pl.md` section 4.3 — which happens only after the
   abort's undo has completed, so nothing the abort still has to
   compensate can be collected from under it. No horizon
   comparison is needed, because no snapshot could ever have seen
   the version.
4. **Unreferenced overflow chains.** A chain whose transaction
   aborted or crashed before its leaf version was published — or
   whose version undo removed — is referenced by nothing at all.
   These are freed **directly by abort cleanup**, not by vacuum
   and not after any verification: when a transaction's abort
   processing completes — at runtime, or in recovery when the
   loser's undo completes — it frees every chain it created and
   every chain on its detached-chain list (`06-overflow-storage.md`
   section 5.3, cases 1 and 3). No horizon comparison and no
   reachability check is needed: the chains were referenced only
   by the aborting transaction's own uncommitted versions, so no
   reader can exist. A crash between the reference's destruction
   and the free leaks the pages; the FSM rebuild's reachability
   pass (section 7) is the catch-all that recovers them.
   **Version batches are never freed under this class**: a batch
   a transaction created by spilling may hold committed versions
   — the spill persists across the abort (`01` section 3.4) — so
   abort cleanup does not treat a batch as a created chain; the
   aborting transaction's own records inside a batch are removed
   by undo itself, and a batch emptied that way is unlinked and
   released through the quarantine (`06` section 5.3).
5. **Spilled versions.** A version that has spilled sits in a
   batch, not in a leaf, so classes 1–3 cannot release its space
   directly — a batch's pages are released only whole. Vacuum
   evaluates a group over its **logical chain** (the in-leaf
   segment, then the batches newest to oldest, exactly the walk
   of `01` section 5.1): the collectable versions always form a
   suffix of that chain, because collectability is monotone in
   age under section 4.1's rules. The batch collection then
   rounds the suffix **down to whole batches**: the release
   set is the maximal run of wholly-collectable batches from
   the **old** end of the chain, stopping at the first batch
   that contains any surviving record. That boundary batch is
   retained entire, its collectable records included, and —
   the whole-batch rule of section 2 — its partial garbage is
   not figured in the FSM. Wholly-collectable batches newer
   than the boundary are retained this round as well: their
   garbage is deferred, not lost, and joins the release set
   in a later round once the boundary batch's surviving
   records have themselves become collectable and the run
   from the old end reaches them. Each released
   batch's own value chains are freed with their records in the
   same round, as under class 1's collection unit. Severing is
   ordered reference-removal-first, as everywhere in this
   document: the leaf rewrite of section 4.2 (if the round also
   collected in-leaf versions of the group, or the group's tail
   link itself changes), then the severing PageRewrite of the
   oldest retained batch's first page setting its previous-batch
   field to 0 (if that batch is not the one the leaf names),
   and only then are the released batches' pages marked — a
   batch's previous-batch field is rewritten only by a severing
   that cuts immediately below it (or by a relinking around a
   copied batch, `01` section 3.4), and a batch named directly
   by the leaf needs no severing rewrite at all when it is the
   oldest retained batch. Released batch
   pages go through the **quarantine** of section 5.3, unlike
   value and key chains: a reader streams batches speculatively,
   so the snapshot pin does not cover them (`06` section 5.3).

Vacuum also compacts each page it rewrites (holes disappear — the
page layer already rewrites contents contiguously on compaction),
and it is the only process that transitions a page to `Empty` and
beyond (section 5).

Vacuum does **not**: move live entries between pages (no merge, no
redistribution — the tree's standing policy), touch internal pages'
separators (a separator naming a collected key remains as a routing
fence, exactly as after an ordinary delete), or collect anything in
internal pages.

### 4.1 The horizon — the safety rule everything hangs on

The **vacuum horizon** H is the oldest snapshot sequence number
among currently active transactions, or the current commit sequence
if none is active. The transaction manager maintains the active
snapshot set (it must, for visibility), and exposes
`oldest_active_snapshot()`. Vacuum reads H **once, at the start of
a round**, and uses that value for the whole round. This is safe
because snapshot sequences only move forward: a transaction that
begins after the read has a snapshot ≥ H, so collecting everything
invisible at H cannot affect it either.

The rules of section 4 are then the whole safety argument:

- Never collect the newest version of a key (it is what current
  readers see; if it is a tombstone, rule 2 applies instead).
- Never collect a version whose successor committed after H.
- Never collect any version created by a transaction that is still
  active, committed-or-not: its fate and its successors are not
  final.
- Never collect a subset of an overflow chain, and never collect
  a chain that any retained version still references — including
  a non-newest version that is not yet collectable and a
  not-yet-collectable tombstone. Value and key chain pages need
  **no epoch quarantine** (contrast the unlinked tree pages of
  section 5.3): a reader streams such a chain under the
  protection of its own snapshot — it reached the chain through
  a version its snapshot sees, so the horizon rules above
  already guarantee that the version, and with it the chain,
  survives while that reader is active. The reader's snapshot
  is the pin (`06-overflow-storage.md` section 5.3). **Version
  batch pages are the exception and do take the quarantine**
  (section 5.3): a reader enters the batches speculatively,
  walking batches whose records may all prove invisible to it,
  so the snapshot pin — which covers only the chain of a
  version the reader actually sees — does not extend to them;
  the operation epoch covers them instead.
- Never collect a proper part of a version batch: the
  collectable suffix of a group's logical chain is rounded down
  to whole batches (class 5), and a batch containing any
  surviving record is retained entire.
- A page is rewritten only while holding its **exclusive latch**,
  and the rewrite is WAL-logged before the page is dirtied (section
  4.2), so a crash mid-vacuum leaves either the old page (vacuum's
  records not durable — page write-back was ordered after them by
  the WAL rule) or the new one, never a mix.

### 4.2 How a vacuum rewrite is logged

Vacuum is a system operation, not a user transaction. Its page
rewrites are logged as **nested top actions** (the mechanism of
`04-aries-recovery.md` section 2): the first modification of a page
after a checkpoint carries an FPI, and a vacuum round that rewrites
a page writes a single **PageRewrite** record — the post-image
system record of `03-wal-checkpoint-meta.md` section 2.6,
transaction ID 0 — rather than one record per collected version.
One record per page per round keeps the log small and the redo
trivial — redo installs the image if the page's `pageLSN` is
older, exactly as for a PageImage during normal redo. There is nothing to
undo: collecting garbage that satisfied section 4.1 is never
reversed, so no undo payload exists. If the crash interrupts a
round, the next round simply re-derives its candidates from the
FSM; partially vacuumed state is a valid state.

Freeing an overflow chain writes no record per chain page. The
only logged act is the leaf rewrite that removes the referencing
version (a PageRewrite, as above) — **reference removal comes
first**, while the chain is still intact; the chain pages are
then marked `Free` directly in the FSM (section 5.3). Releasing
spilled batches (class 5) adds exactly one more logged act, in
the same order: after the round's leaf rewrite — which covers
any in-leaf collection in the group and, when every batch is
released, the tail link's return to 0 — the **severing
PageRewrite** of the oldest retained batch's first page, a
system PageRewrite under transaction ID 0 whose post-image
differs from the page only in its previous-batch field
(`06-overflow-storage.md` section 2.2); only then are the
released batches' pages marked, and they are marked
`Quarantined`, not `Free` (section 5.3). Freeing is
unlogged because the FSM is derived state that recovery rebuilds
(section 7). If a crash intervenes after the leaf rewrite but
before the free completes, the recovered database simply holds
leaked pages — still marked `InUse`, referenced by nothing —
which the rebuild's reachability pass recovers (section 7). A
chain page that is later reused is formatted and published
through the ordinary allocation path, whose only log record is
its first-publication PageImage (`03-wal-checkpoint-meta.md`
section 3.1, trigger 2; `06-overflow-storage.md` section 5.1).

## 5. Page reclamation and PageID reuse

### 5.1 The policy change, stated plainly

The old design never reused PageIDs: the file grew by one page per
split, forever. **Vacuum changes that.** A page that has become
empty *and* has been unlinked from the tree may be handed out again
by the allocator — as a split sibling or a new root — instead of
extending the file. Everything else about allocation is unchanged:
the allocator still extends the file (via the meta page's
`pageCount`) when no reusable page is available.

Overflow pages join the same PageID pool. A freed overflow page
may be handed out again for any purpose — tree page or overflow
page; formatting overwrites its header and kind. A value or key
chain page skips all three stages below: it was never linked into
the tree (nothing to unlink, no `Empty` state), and it needs no
quarantine either — reference removal is its point of no return,
and its pages become `Free` directly under the snapshot-pin
argument (sections 4.1 and 5.3). A **version batch page** skips
the first two stages but takes the third: it passes through
`Quarantined` under the operation-epoch rule before it can be
handed out, because readers stream batches speculatively and
the snapshot pin does not cover them (section 4.1).

Reuse is deliberately conservative, in three stages — a page must
pass all three before its ID is recycled:

### 5.2 Stage 1 — becoming empty

A leaf whose last live entry is collected (by vacuum) or deleted
(by a transaction) becomes `Empty` in the FSM. An empty leaf is a
legal tree member (invariant I6 of the tree design) and can stay
linked indefinitely; nothing is forced. Only vacuum proceeds
further, and only for leaves — see 5.4 for internal pages.

### 5.3 Stage 2 — unlink, and stage 3 — quarantine

**Unlink.** For an `Empty` non-root leaf L, vacuum removes it from
the tree as one nested top action:

1. Re-descend to L's parent P (ordinary descent; write-latch P),
   then write-latch L's left sibling S (or note L is P's leftmost
   child), then write-latch L — latch order: top-down, then
   left-to-right, as everywhere in the tree.
2. Re-verify under the latches: L is still empty, S's right link
   still names L, P's separator for L is unchanged. Any mismatch:
   release and skip L this round (a concurrent split or insert
   invalidated the plan; the FSM will offer L again later).
3. Splice out: S.rightLink := L.rightLink; remove L's separator
   from P (if L was the leftmost child, P's leftmost child becomes
   L's right sibling and the separator that bounded that sibling is
   removed instead — the standard leftmost-child adjustment). L's
   own bytes are left untouched.
4. Log the changes to S and P as Update records under transaction
   ID 0 (the structural system records of
   `03-wal-checkpoint-meta.md` section 2.6), closed by a dummy
   CLR; stamp both pages, mark dirty, update the FSM:
   L → `Quarantined`.

A reader mid-descent is safe throughout: until step 3 it can still
reach L normally; after step 3 it reaches L only if it latched L
(or read S's old right link) before the splice — and L is still a
valid, formatted, *empty* page whose right link leads onward, so
the reader moves right and finds its key range, exactly as B-link
move-right handles a split. This is the same argument that makes
half-finished splits safe, run in reverse.

**Quarantine.** The hazard is *reuse while a straggler still holds
L's PageID* — a descent that read the old parent separator before
the unlink and arrives at L after L has been reformatted as a
sibling somewhere else in the tree. Its high-key check would move
it right from a page whose range no longer relates to its search,
which can misroute it. So a quarantined page is **not** handed out
until every tree operation that began before the unlink has
completed, tracked by an **operation-epoch counter** in `DbInner`:

- Every tree operation (a search, insert, delete, or scan step)
  takes a ticket on entry — `ticket = op_tickets_issued.fetch_add(1)`
  — and deregisters on exit. Under a small mutex, `DbInner`
  maintains the set of in-flight tickets and from it
  `oldest_active_ticket`: the smallest ticket still in flight, or
  the current `op_tickets_issued` when none is.
- The unlink records `release_after = op_tickets_issued` at the
  moment of the splice — the count of tickets issued so far.
- The page becomes `Free` when
  `oldest_active_ticket > release_after`: every operation that
  could have read the old separator has deregistered, and any
  operation that began after the splice descends the current tree,
  which no longer names L in its old position.

The release check runs wherever FSM transitions are already
re-evaluated (vacuum rounds, allocator calls), so it needs no new
thread or timer. The rule is strictly safe — it does not depend on
descents being short or on how long a checkpoint takes — at the
price of a counter update on operation entry and exit, on paths
that already take latches. (Release at the completion of the next
checkpoint was considered and rejected: its argument is
operational — "a descent cannot span a checkpoint" — not a proof.
See open decision O1.)

**Overflow chain release.** Value and key chain pages are **not**
quarantined and take no epoch condition — the operation-epoch
machinery above protects unlinked *tree* pages, whose PageIDs
in-flight descents can still hold; no descent ever holds an
overflow PageID, and a value or key chain reader is pinned by its
own snapshot (section 4.1; `06-overflow-storage.md` section 5.3).
A chain is released in two steps, in this order:

1. **Reference removal first.** Vacuum removes the referencing
   version from its leaf (the logged leaf rewrite of section
   4.2) — or, for abort cleanup (section 4, class 4), undo has
   already removed it. From this moment no new operation can
   discover the chain, and the chain itself is still intact.
2. **Direct freeing.** Vacuum enumerates the chain's PageIDs by
   walking its next links — sound because no page is freed until
   the enumeration is complete — and then marks every page `Free`
   in the FSM. Marking counts toward the round's work quantum
   (section 6) and may stop between pages; pages not yet marked
   stay `InUse` but unreferenced — leaks, not hazards — and are
   recovered by the rebuild's reachability pass (section 7). A
   partially freed chain is **never re-walked**: a freed page may
   already have been reused and reformatted, so resumption after
   an interrupted free derives from the referencing cell's
   absence plus FSM state, never from the chain's own links.

Abort cleanup follows the same procedure minus step 1: undo has
already removed the referencing cells, so the transaction (or
recovery, for a loser) enumerates and frees its chains directly
as its abort processing completes.

**Version batch release.** A version batch follows the same two
steps with the quarantine substituted for the direct free, and
one addition — severing:

1. **Sever and remove references first.** The batch's pages are
   enumerated by walking the batch's own next links while it is
   still linked (sound because no page is released until the
   enumeration is complete). Then the references go, in the
   order of section 4.2: the round's leaf rewrite (when the
   group's tail link changes — in particular when every batch
   is released and it returns to 0), and the severing
   PageRewrite of the next retained batch's first page, if any.
   From this moment no new operation can discover the batch, and
   the batch itself is still intact.
2. **Quarantine, then free.** Each enumerated page is marked
   `Quarantined` with `release_after = op_tickets_issued` at
   the moment of the severing, and becomes `Free` under the
   same epoch condition as an unlinked tree page — every tree
   operation that began before the severing (a chain walk holds
   its ticket from the descent until its streaming ends) has
   completed. Marking counts toward the round's work quantum
   (section 6) and may stop between pages; pages not yet marked
   stay `InUse` but unreferenced — leaks, recovered by the
   rebuild's reachability pass (section 7) — and a partially
   marked batch is never re-walked, for the same reason as a
   partially freed chain above. An undo batch copy that unlinks
   an emptied batch (`01` section 3.4) releases it by this same
   procedure, minus the leaf rewrite when the copy's relinking
   already removed the reference.

### 5.4 Internal pages and the root

Vacuum unlinks **leaves only**. An internal page whose subtree has
shrunk to one child is left in place (the tree is one level taller
than strictly necessary on that path — harmless, and the next root
split or a future internal unlink policy can address it). The root
is never unlinked or reused while it is the root; if the root leaf
becomes empty, the database is simply empty. Root *collapse* (an
internal root with one child being replaced by that child) is not
performed — stated here so the omission is a decision, not an
oversight (open decision O3).

### 5.5 Allocator interaction

```
allocate_page():
    if FSM has a Free page:  take the lowest such PageID, state → InTree or InUse
                             according to the page it is formatted as
    else:                    take meta.pageCount, increment it (meta rewrite as today)
```

The FSM free list is the allocator's only new input. Allocation
still happens only where it happens today: split siblings and new
roots, never on a search path — so the FSM mutex joins the existing
allocator mutex on a cold path, and the two are always taken in the
order allocator → FSM (the one place both are held) to keep the
lock order total.

## 6. Scheduling

Vacuum and checkpoints are both run by the background scheduler of
`00-overview.md`. The scheduler serialises maintenance tasks: at
most one of {checkpoint, vacuum round} runs at a time, and a due
checkpoint pre-empts a *pending* (not running) vacuum round.
Quarantine release (section 5.3) does not depend on this
serialisation — the operation-epoch counter governs it — but
serialisation keeps the two tasks' page choices from overlapping.

A vacuum round is **due** when any of these holds:

1. **Interval**: `vacuum.interval_seconds` (config, default 600)
   has elapsed since the last round finished.
2. **Garbage ratio**: the FSM's totals say garbage has reached
   `vacuum.dead_percent_threshold` percent (config, default 20)
   of the file's bytes:
   `total garbageBytes × 100 / total file bytes ≥ threshold`.
   Garbage accumulates exactly where overwrites and deletes
   concentrate, so this trigger fires when there is something
   worth collecting, even between intervals. Collectable overflow
   chains count at their full file footprint (4096 per page, per
   section 2), so one dead multi-gigabyte version can — correctly
   — trip this trigger on its own.
3. **Delete pressure**: the count of committed deletes since the
   last round exceeds `vacuum.delete_threshold` (config, default
   10 000) — a cheap counter the transaction layer increments,
   catching tombstone pile-up in workloads whose byte ratio stays
   low because values are small.

A round's **work quantum** bounds its cost so vacuum never stalls
foreground work for long: at most `vacuum.max_pages` pages
(config, default 64) rewritten, or `vacuum.max_ms` milliseconds
(config, default 25) elapsed, whichever comes first. Candidates are chosen by
`garbageBytes` descending — most garbage first — from the FSM, with
one exception: `Empty` pages are always processed first (unlinking
them shrinks the tree and feeds the free list). Overflow pages are
never candidates individually: a chain is a candidate through its
referencing leaf version, ranked by its aggregate garbage (chain
length × 4096), and marking its pages `Free` counts toward
the same quantum — a round may stop mid-chain; pages already
marked are `Free`, and the rest stay `InUse` but unreferenced
until the rebuild's reachability pass, per section 5.3. A version
batch is a candidate the same way, through its referencing leaf
group, ranked by batch length × 4096 once the batch is fully
collectable (section 2); marking its pages counts toward the
quantum identically, except the pages land in `Quarantined`. A round that hits
its quantum stops cleanly between pages; the next round re-derives
candidates from the FSM, so no cursor state needs to survive — the
FSM *is* the progress record. A round that finds nothing to do
still counts as a round for the interval timer.

One implementation reading of the threshold above is worth
pinning down: `vacuum.dead_percent_threshold` does double duty.
As defined in this section it is the round *trigger* — the
database-wide garbage share that makes a round due. The
implementation also applies the same percent per page, as the
*candidacy gate* that ranks a leaf into the round's rewrite
list (its aggregate garbage against its own used bytes). The
gate sets priority only, never coverage: a round's discovery
sweep examines every remaining in-tree leaf regardless of the
gate, so a leaf under the per-page percent is still collected
in the round that reaches it — the gate decides what is
rewritten first, not what is collectable.

**Ordering with checkpoints.** When both are due, the scheduler
runs vacuum *first*, then the checkpoint (the same rule is stated
in `00-overview.md` section 6.1): the checkpoint then persists
vacuum's compacted pages, and its DPT snapshot reflects the
post-vacuum state. The reverse order would write garbage to disk
and then immediately rewrite the same pages clean.

## 7. Persistence and restart

The FSM is derived state: every figure in it can be recomputed from
the page it describes. Persistence is therefore an optimisation,
with a rebuild as the always-correct fallback — the same stance the
old design took toward the meta page's fields.

- **Checkpoint persistence.** Each checkpoint writes an **FSM
  snapshot**: the full `FsmEntry` array, as a set of chunked
  FsmSnapshot records (the dedicated record type of
  `03-wal-checkpoint-meta.md` section 2.6), appended as part of
  the checkpoint, and the meta page records the LSN of the set's
  first chunk. Two `uint16_t` figures plus the kind and
  state bytes keep the snapshot at ~6 bytes/page. The size is
  linear in page count, and overflow chains make page counts
  large in a new way: the rate is ~1.5 MiB of snapshot per GiB of
  database file, so a single 10 GiB payload — some 2.6 million
  chain pages — carries ~16 MiB of FSM entries, and a 1 TiB file
  would carry ~1.6 GiB. Past roughly 2.8 million pages the
  snapshot no longer fits one 16 MiB WAL segment; that bound is
  exactly why the snapshot is chunked by PageID range with a
  completeness rule (`03` section 2.6). The per-checkpoint cost
  of writing it remains — see open decision O5.
- **Restart.** Open loads the snapshot named by the meta page,
  then — after ARIES recovery (`04-aries-recovery.md`) — recomputes
  the entry of every page redo touched and every page vacuum or the
  allocator touched after the snapshot, from the recovered page
  images. Overflow entries need one more step: a chain's garbage
  status follows its referencing leaf, so recovery also
  re-evaluates every chain whose referencing leaf page redo
  touched. Losers' chains are freed during recovery itself, as
  each loser's undo completes (`06-overflow-storage.md` section
  5.3); an overflow page that survives recovery still marked
  `InUse` but referenced by no retained version is a leak, left
  for the rebuild's reachability pass below. Pages untouched since the snapshot keep their snapshot
  entries, which are exact: nothing changed them. `Free` pages from
  the snapshot are trusted only if recovery did not touch them and
  the snapshot's checkpoint is the one recovery started from — the
  unlink that freed them is durable (it was logged and the
  checkpoint completed after it), so this is a check, not a hope.
- **Rebuild fallback.** If the snapshot is missing, fails its CRC,
  or names a page count different from the meta page's, the FSM is
  rebuilt by scanning every page's header and slot array (headers
  alone do not suffice: `garbageBytes` needs cell-level version
  information) and computing each entry. Overflow pages add a
  reachability pass: the rebuild first classifies every page by
  kind, then scans leaf cells for the chain heads of all retained
  versions — value and key heads from the cells, and version
  batch heads from each group's oldest cell, following each
  batch's previous-batch links to the oldest batch — and marks
  every page of those chains `InUse`; an
  overflow page no retained version reaches is marked `Free`
  directly — the rebuild's reachability computation is exact (it
  starts from every retained cell), so no verification step or
  quarantine follows it. This pass is also the catch-all that
  recovers the leaks of section 5.3. This is O(file size) and
  is the *only* full scan left in the open path; it runs only when
  the snapshot is unusable, and the text log records that it
  happened (when one is configured). A torn page during the rebuild scan fails the open with
  `Error::Corrupt`, consistently with recovery's stance.

## 8. Interpretations and open decisions

Interpretations made in this document:

- **I1.** The FSM's role is hints + vacuum targeting + the free
  list; it never redirects inserts (section 1). This follows from
  B-tree key routing, but it is worth stating because "free space
  map" in heap stores usually *does* choose insert targets.
- **I2.** Vacuum's page rewrites are logged as whole-page
  PageRewrite records (one per page per round), not per-version
  records. This treats vacuum as a nested top action, consistent
  with `04-aries-recovery.md`'s split handling.
- **I3.** Vacuum changes the never-reuse rule for PageIDs (section
  5.1). The commission asks for an FSM and page reclamation is its
  natural completion; the old rule is explicitly superseded, not
  silently dropped.
- **I4.** Overflow collection is chain-granular end to end. The
  FSM tracks overflow pages individually (accounting, snapshot,
  state), but vacuum collects and frees them only as whole
  chains — value and key chains directly, with no quarantine;
  version batches as whole batches, through the quarantine
  (section 5.3) — and the
  FSM never offers a chain's internal free space to anyone else.

Open decisions for the owner:

- **O1.** Quarantine release condition. Section 5.3 specifies the
  operation-epoch counter: a quarantined page is released only
  when every tree operation that began before its unlink has
  completed. Strictly safe, at the price of ticket bookkeeping on
  operation entry/exit. The simpler alternative — release at the
  completion of the next checkpoint — was rejected because its
  safety argument is operational, not a proof. Never reusing
  PageIDs at all remains the fallback if the bookkeeping proves
  intrusive; the design isolates the choice behind the
  `Quarantined → Free` transition, which is the only place it
  matters.
- **O2.** FSM snapshot placement: a WAL record written by the
  checkpoint (this document's choice) versus a reserved region of
  the DB file. The WAL record keeps the two-file, log-is-authority
  structure and inherits the checkpoint's durability ordering; the
  DB-file region avoids log space proportional to page count.
  Needs agreement with `03-wal-checkpoint-meta.md`'s record set.
- **O3.** Root collapse and internal-page unlink: out of scope here
  (section 5.4). If file shrinkage after mass deletes matters, a
  later round can add internal unlink using the same
  unlink/quarantine machinery. Recommendation: defer.
- **O4.** The trigger thresholds and quantum defaults of section 6
  are config keys, registered in `00-overview.md` section 4.4
  under the names section 6 uses (`vacuum.interval_seconds`,
  `vacuum.dead_percent_threshold`, `vacuum.delete_threshold`,
  `vacuum.max_pages`, `vacuum.max_ms`).
- **O5.** FSM snapshot scaling — **settled in part.** The
  segment bound is settled: the snapshot is chunked by PageID
  range, with the completeness rule specified in
  `03-wal-checkpoint-meta.md` section 2.6, keeping the WAL
  placement of O2. What remains open is only the cost question:
  the snapshot is one entry per page with no compression, so
  overflow-heavy files eventually reach sizes where writing it
  per checkpoint is itself a cost driver. Candidates if that day
  comes: run-length encode homogeneous chain ranges, or move the
  snapshot to a DB-file region (O2's alternative). The per-page
  format in section 2 is unaffected by either.

## 9. Assumptions about sibling documents

- B1 (from `01-mvcc-2pl.md`). Versions of a key are stored as a
  chain associated with the key's leaf entry, each version carrying
  its creator transaction and commit sequence; the transaction
  manager can report the oldest active snapshot sequence. A
  version's key/value bytes may sit in the leaf or in overflow
  chains (B5); section 4's rules are stated for both. If 01
  instead stores versions elsewhere (e.g. an undo area outside the
  pages), section 4's *rules* stand but `garbageBytes` accounting
  and the rewrite mechanics move to that store.
- B2 (from `00-overview.md`). A background scheduler exists that
  runs periodic and triggered tasks, serialises maintenance work,
  and is stopped before `Db::shutdown`'s final checkpoint.
- B3 (from `03-wal-checkpoint-meta.md`). The record set includes
  an FSM snapshot record and the system records of section 2.6
  there (structural Update records under transaction ID 0, dummy
  CLRs, PageRewrite) written outside a user transaction —
  vacuum's rewrites and unlinks, sections 4.2 / 5.3.
- B4 (from `04-aries-recovery.md`). Recovery exposes the set of
  pages redo touched, so section 7's post-recovery FSM recompute
  knows its work list.
- B5 (from `06-overflow-storage.md`). An oversized key or value is
  a chain of dedicated overflow pages referenced from a leaf cell;
  each overflow page's header identifies its kind and its next
  page, so a chain can be enumerated from its head. Ownership
  follows `06` section 2.3: a **value chain** is referenced by
  exactly one version and is collected with it; a **key chain**
  is owned by the key — shared by all of the key's version cells
  in its leaf — and is freed only when the key's last version
  cell is collected; separator and high-key chains belong to the
  internal cell or page header that stores the string; a
  **version chain** (one batch) is owned by the key's version
  group — referenced by the group's oldest in-leaf cell and by
  the next newer batch's previous-batch field — and is collected
  whole under section 4's class 5. Section
  4's collection units and section 5.3's release rely on exactly
  these properties; the chain's internal layout is 06's business.
