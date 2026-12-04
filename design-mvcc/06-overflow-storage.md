# 06. Overflow Storage for Large Keys and Values

This document specifies how the enhanced JomoDB stores keys and
values that do not fit in a 4 KiB tree page. It exists because of
the owner's correction of 2026-12-03: **keys and values are both
byte arrays, and the maximum size of each is 10 GB by default,
changeable through the configuration file.** The old size model —
keys at most 1,024 bytes, a value always fully inside one leaf
page (`jomodb-design/02-files-and-pages.md` section 5, rule R13
"a value is never split across pages") — is gone, and with it
every limit that was derived from page fit.

What this document supersedes, explicitly:

- `jomodb-design/02` section 5 (the size-limit derivation) and
  the cell formats of its sections 3.2 / 3.3 (replaced by
  section 2 below);
- `01-mvcc-2pl.md` section 3.1's leaf cell table and section 3.3
  (the 1,962 / 4,009 limits). Open decision OD-1 there is moot:
  there is no longer a page-fit guarantee to defend, because any
  size up to the configured maximum is accepted regardless of how
  the bytes are distributed between pages;
- one clause of `01` section 5.3 (in-place overwrite), refined in
  section 3.4 below.

What does not change: the tree's shape and invariants
(`jomodb-design/03-b-link-tree.md`, restated for denoted strings
in section 4.4), the MVCC visibility rules (`01` sections 4–5),
the physiological WAL and FPI mechanism (`03`), ARIES recovery
(`04`), and vacuum's collection rules (`05`) — overflow is built
out of those pieces, not beside them. Transaction-memory
accounting for large operations (the soft limit and spill of
staged transaction data) is `07-memory-limit-and-spill.md`; this
document covers the storage side only and mentions pre-commit
staging once, in section 6.3.

## 1. The size model

### 1.1 Configured maxima

Two configuration keys, registered in `00-overview.md`
section 4.4 (the names follow that registry's dotted-namespace
style; see the assumptions in section 9):

| Key | Type | Default | Consumed by | Meaning |
|---|---|---|---|---|
| `storage.max_key_bytes` | int | `10737418240` (10 GiB) | transaction layer | Maximum key size accepted by `Tx::put` / `delete_`. |
| `storage.max_value_bytes` | int | `10737418240` (10 GiB) | transaction layer | Maximum value size accepted by `Tx::put`. |

(The registry's other byte-valued defaults are binary —
64 MiB is written `67108864` — so "10 GB" is read as 10 GiB,
10 × 2³⁰ bytes. Section 9 records this interpretation.)

The maxima are **write-time gates only**:

- A `Put` whose key exceeds `storage.max_key_bytes` fails with
  `Error::KeyTooLarge`; a value exceeding
  `storage.max_value_bytes` fails with `Error::ValueTooLarge`.
  These are the existing enumerators of the public taxonomy,
  with their thresholds widened from the old constants to the
  configured values. The empty key remains
  `Error::InvalidArgument`, as today.
- Reads, recovery, and vacuum never enforce the maxima. If the
  configuration is lowered between opens, data already stored
  above the new maximum stays fully readable and deletable; only
  new writes are gated. The maxima are therefore **not** recorded
  in the meta page (contrast `03` section 6.2's segment size,
  which is recorded because it renumbers LSNs; a size maximum
  renumbers nothing — every stored length is self-describing).
- The public header's `kMaxKeySize` / `kMaxValueSize` constants
  stay in the header as the compiled-in **defaults** of these
  limits — both become 10 GiB (10,737,418,240 bytes), replacing
  1,024 and 1,978 — and the `storage.*` keys override them at
  open time (the owner's decision of 2026-12-03; `00` section 1).
  The operative limit at any moment is the configured value; the
  constants state only the default. See OD-A in section 9.

### 1.2 Three internal thresholds

Whether a byte string is stored inside a tree page or in an
overflow chain (section 2) is decided by three compile-time
constants — deliberately **not** configuration keys, because
they are part of the on-disk format: a database written with one
set of thresholds must be read with the same set, and nothing is
gained by making a format property look like a tuning knob.

| Constant | Value | Meaning |
|---|---|---|
| `KEY_INLINE_MAX` | 1,024 bytes | A key of at most this size is stored whole in its leaf cell (the old `MAX_KEY_SIZE`, kept as an inline threshold rather than a limit). |
| `KEY_PREFIX_BYTES` | 64 bytes | Bytes of a key (or separator, section 4) stored in a cell when the full string is not stored there: internal cells, high keys, and leaf cells of longer keys. |
| `VALUE_INLINE_MAX` | 1,024 bytes | A value of at most this size is stored in its leaf cell — but only in the newest version of its key (section 3.4). |

Representation is a **pure function of the string's length and
these constants** — there are no flag bits to disagree with the
lengths:

- key in a leaf cell: stored bytes = the whole key if
  `K ≤ KEY_INLINE_MAX`, else the first `KEY_PREFIX_BYTES` bytes,
  with the remainder in a key overflow chain;
- key in an internal cell (a separator) or a page's high key:
  stored bytes = the first `min(S, KEY_PREFIX_BYTES)` bytes of
  the separator string `S`, with the remainder, if any, in a key
  overflow chain;
- value: stored bytes = the whole value if
  `V ≤ VALUE_INLINE_MAX` **and** the version is the newest of its
  key, else nothing, with the whole value in a value overflow
  chain.

Section 3.4 explains the "newest version" clause; it exists so
that retained old versions have small, uniform cells.

### 1.3 Lengths are 64-bit

The old cell formats carried key/value lengths in 2 bytes. The
default maximum alone (10 GiB) exceeds 2³², so **every total
length field in the formats below is an unsigned 64-bit
integer**. Stored (in-page) lengths never exceed 1,024 and would
fit in 2 bytes, but they are not stored at all: the stored length
is derived from the total length by the rules of section 1.2.
Page IDs were already 64-bit and are unchanged.

## 2. Overflow chains

### 2.1 The overflow page

A new page type, **3 = overflow**, joins leaf (1) and internal
(2). An overflow page holds one contiguous run of one byte
string's bytes. Its header mirrors the tree page header's
positions where the fields coincide, so the page layer's
checksum and page-LSN handling stay uniform:

| Offset | Size | Field | Notes |
|---|---|---|---|
| 0 | 1 | page type | 3 = overflow |
| 1 | 1 | flags | bit 0: page is initialized (always 1 in a written page); bit 1: streamed chain (section 2.2) — set only on a value chain written incrementally by a `stream_put` (`08-streaming-api.md` section 3.2) |
| 2 | 2 | chain kind | 1 = value chain, 2 = key chain, 3 = version chain (`01-mvcc-2pl.md` section 3.4) |
| 4 | 2 | payload length | bytes of payload in this page, 0..4032 |
| 6 | 2 | reserved | zero |
| 8 | 8 | page LSN | as in tree pages: LSN of the record that wrote this page (section 5.1) |
| 16 | 8 | next page | PageID of the next overflow page of this chain; 0 = last page |
| 24 | 8 | total length | length of the whole byte string; identical in every page of the chain. For a version chain: the batch's total record-stream bytes. For a streamed chain (flags bit 1): on page *i* the field holds instead the cumulative length `min(total, (i+1) × 4032)` — the bytes stored up to and including this page — so the last page's field is the total itself (`08-streaming-api.md` section 3.2) |
| 32 | 8 | previous batch head | version chains only, and only on a batch's first page: PageID of the next older batch's head; 0 = no older batch. Zero for every other chain kind and on non-first pages |
| 40 | 20 | reserved | zero |
| 60 | 4 | checksum | CRC-32C of the whole page with this field zeroed |
| 64 | 4032 | payload | the string's bytes for this page's run |

Payload capacity is **4,032 bytes per page**. A chain for `n`
bytes has `ceil(n / 4032)` pages; a maximum-size 10 GiB value is
about 2.66 million pages. Chains are singly linked in byte
order; there are no back pointers and no per-chain header page —
the first page is the head, and a chain is named by its head
PageID everywhere a reference exists.

### 2.2 Write-once

An overflow page is **written exactly once**, when its chain is
created, with its final content — payload, next pointer, total
length — already complete (the creator allocates the chain's
pages first, then fills them in order, so each page's next
pointer is known when the page is written). No operation ever
modifies an overflow page afterwards: values are immutable per
version (`01`), a key's bytes never change, and separator
strings are never edited in place (section 4.3). A chain is
therefore created whole, referenced, read, and eventually freed
whole (section 5.3); it is never updated, split, or compacted.
The streamed chain (section 2.1, flags bit 1) varies only the
timing of the writes, not their once-ness: its pages are still
each written exactly once with final content, but at their
individual publications, spread over the creating stream's
life — the refinement at the end of this section states the
rule in its general form (**no published overflow page is ever
modified**), of which the whole-chain case above is the
instance where publication is simultaneous.

One field is excepted, for version chains only: the
**previous-batch head of a batch's first page** (section 2.1)
may be rewritten after publication — by vacuum when it severs
the link to batches it has collected, and by an undo batch copy
when it relinks around a copied or emptied batch
(`01-mvcc-2pl.md` section 3.4, `05-vacuum-and-fsm.md`
section 4). The rewrite is always a logged system PageRewrite
of the whole first page (`03-wal-checkpoint-meta.md`
section 2.6), never an Update record, so the logging rule of
section 5.1 — an overflow page's footprint is its publication
PageImage, plus at most these PageRewrites of one field — stays
closed. The field carries no payload bytes: the records a
batch holds are as immutable as any other chain's content.

Write-once is what keeps the WAL story of section 5 small, and
it is the reason chains need no latch discipline of their own:
readers stream pages that cannot change under them, and the
only synchronisation question — *may this chain still be
read?* — is answered by MVCC visibility, not by latches
(section 5.3).

One refinement, for streamed chains only (flags bit 1,
section 2.1): a value chain written by a `stream_put`
(`08-streaming-api.md`) is assembled incrementally, so its
pages are **published one at a time** — each when its
successor is allocated, the last at the stream's
`finish()` — and a page's content is final at its
publication, not at its allocation. Before publication a
page is private to the creating transaction: it is
formatted and filled in its buffer-pool frame, and no
cell and no published page names it except its
predecessor's next pointer, which is set only as part of
publishing the predecessor. The write-once rule above
therefore reads, for every chain: **no published overflow
page is ever modified** (the batch previous-batch field
excepted). No reader can reach an unpublished page, so
the refinement is invisible outside the creating
transaction; chains written whole are published complete,
exactly as above, and never carry bit 1.

### 2.3 Who owns a chain

Every chain has exactly one owning reference, and its lifetime
is that reference's lifetime:

| Chain kind | Owner | Created | Freed |
|---|---|---|---|
| value chain | one version cell of one key | by the `Put` that creates the version | with the version: vacuum collection, or abort cleanup if the creator aborts (section 5.3) |
| key chain (leaf) | the key itself — shared by all version cells of that key in its leaf (section 4.1) | by the first `Put` of the key | when the key's last version cell is collected |
| key chain (separator / high key) | the internal cell or page header that stores the string | at the split that creates the string | never while the owner exists; owners are only rewritten by splits, which transfer or replace them under section 4.3's rules |
| version chain (one batch) | the key's version group — referenced by the group's oldest in-leaf cell, and by the next newer batch's previous-batch field | by the `Put` whose spill creates the batch (`01` section 3.4) | by vacuum, whole-batch, when every record in it is collectable (`05` section 4, class 5); or unlinked by an undo batch copy that empties it (`01` section 3.4). Always through the epoch quarantine (section 5.3) |

No chain is ever shared between two owners, and there are no
reference counts. The separator case is the one that could have
tempted sharing — a separator *names* a key that also lives in a
leaf — and section 4.3 explains why separators get their own
(shortened) strings instead.

## 3. Values

### 3.1 The leaf cell, revised

The leaf cell of `01` section 3.1 becomes:

| Size | Field | Notes |
|---|---|---|
| 8 | key total length `K` | 1..`storage.max_key_bytes` |
| 8 | key chain head | PageID of the key chain; 0 iff the whole key is stored in this cell |
| 8 | value total length `V` | 0..`storage.max_value_bytes` |
| 8 | value chain head | PageID of the value chain; 0 iff the whole value is stored in this cell |
| 8 | creator transaction ID | as `01` section 3.1 |
| 8 | deleter transaction ID | as `01` section 3.1 |
| 8 | version chain head | as `01` section 3.1 (the spill-batch link; meaningful only on a group's oldest in-leaf cell) |
| `KS` | stored key bytes | `KS = K` if `K ≤ KEY_INLINE_MAX`, else `KEY_PREFIX_BYTES` |
| `VS` | stored value bytes | `VS = V` if the value is stored here (section 1.2), else 0 |

Cell content size = `56 + KS + VS`. PageID 0 is the meta page
and never a chain head, so 0 is an unambiguous "no chain"
sentinel for both head fields. Internal cells and the page
header's high key are revised in section 4.2.

Two fit properties replace the old section 5 derivation of
`jomodb-design/02`:

- A single cell always fits in an otherwise empty leaf: the
  worst case is `56 + 1024 + 1024 = 2,104` bytes, well under the
  ~3,900 bytes an empty leaf offers after its header and a
  maximum-size stored high key. Two-way splits therefore always
  succeed for leaf cells; the old three-way partition fallback
  of `jomodb-design/03` section 5 is not needed on the data
  path. (The segment-indivisibility constraint of `01`
  section 3.1 still applies — a split point falls between keys,
  never inside one key's in-leaf segment — and `01` section 3.4's
  spill budget bounds what that segment costs, so a partition
  into pages always exists.)
- There is no per-operation limit check beyond section 1.1's
  configured maxima. The old behaviour — a value legal in one
  leaf and `ValueTooLarge` in another, depending on the leaf's
  high key — is gone: page fit is an internal matter now, which
  is the point of overflow.

### 3.2 Each version has its own value chain

Stated plainly, because everything else follows from it: **when
a version's value overflows, that version has its own overflow
chain, written by the `Put` that created the version, referenced
only by that version's cell.** Two versions of a key never share
a value chain, even if their bytes happen to be identical —
deduplication would couple the versions' lifetimes, and the
whole design keeps lifetimes per-version so that vacuum's rules
in `01` section 7 / `05` section 4 apply to chains unchanged: a
dead version's chain is exactly as collectable as the version.

The honest cost: a workload that repeatedly overwrites one huge
value retains one full chain per version until vacuum collects
the dead ones, exactly as it retains one full inline copy per
version today. Overflow does not create this amplification; it
makes it visible in page counts. The vacuum horizon (`05`
section 4.1) bounds it by the oldest live snapshot, as before.

### 3.3 Read and write paths

**Write (`Tx::put`).** The transaction layer has taken the key's
exclusive lock (per `01`). Then, in order:

1. If the new value overflows, write its chain first: allocate
   the chain's pages from the allocator (FSM free list or file
   extension, `05` section 5.5), fill and log each page
   (section 5.1), through the buffer pool one frame at a time.
   The chain is complete before anything references it.
2. Descend to the leaf and install the version cell per `01`
   section 5.3, with the cell's value head naming the chain (or
   the value bytes inline). The leaf change is logged by the
   ordinary physiological Update records of `03` section 2.3;
   the head PageID rides inside the cell bytes, in the spans,
   like the creator/deleter fields.

If the key itself overflows and this is the key's first version,
its key chain is written the same way, before the cell
(section 4.1).

One exception, owned by `07-memory-limit-and-spill.md`: an entry
staged in a transaction's spill file is not applied during the
`Put` call at all, so its chain is created at commit time, when
the entry is applied in operation order (`07` sections 5.3 and
7.3). The chain-creation steps above are unchanged; only their
moment moves.

**Read (`Tx::get`).** Descend and walk the version chain per
`01` section 5.1 — the in-leaf segment under the leaf's read
latch, then the version batches of `01` section 3.4 if the walk
is still undecided (the walk is over the logical chain; where a
version sits does not change the tests applied to it). For the
visible version: if the value is inline, copy it out under the
latch, as today. If it is chained, copy the **head PageID and total
length** out under the latch, release the latch, and then stream
the chain through the buffer pool — fetch a page, copy its
payload into the result, unpin — one frame at a time, in chain
order. Section 5.3 proves the chain cannot be freed while this
transaction is active, so streaming after unlatching is safe.
The result is the full value, assembled in memory (section 6.2).

### 3.4 The newest-version clause, and overwrite

`01` section 3.1's chain layout has one physical constraint:
a key's in-leaf segment is consecutive cells in one leaf, and a
split never divides it — so the segment must fit in one leaf
page, and inline values would make the segment's version count
tiny (two maximum inline cells are 4,208 bytes > one page).
The representation rule of section 1.2 therefore stores
a value inline **only in the newest version of its key**:

- When a `Put` inserts a new head version and the previous head
  holds its value inline, the `Put` first **converts** the
  previous head: its value bytes (at most `VALUE_INLINE_MAX`, so
  exactly one overflow page) are written as a fresh value chain
  owned by that previous version, and its cell is rewritten to
  the chained representation. Conversion is an ordinary page
  change plus one chain creation, performed by the writer while
  it holds the key lock and the leaf's write latch, logged like
  everything else; if the writer later aborts, physiological
  undo restores the previous head's cell, and the conversion
  chain is released by abort cleanup under the deferred rule
  of section 5.3: while the writer was active the chain backed
  a committed version's representation, so its pages become
  reusable only once every transaction that was active at the
  abort has ended.
- Every non-newest version cell is then at most
  `56 + 1024 = 1,080` bytes (120 bytes when the key is also
  chained), so a leaf holds the newest version plus at least
  one maximum-size predecessor, and proportionally more at
  smaller sizes. A chain of versions that outgrows the in-leaf
  segment is not bounded at all: the segment is only the newest
  part of the chain, and `01` section 3.4's spill moves the
  tail into overflow batches as it grows, so a key may retain
  any number of versions — pinned by a long-lived snapshot or
  not — without any operation failing. The clause above keeps
  doing its original work inside that mechanism: because a
  non-newest version's value is always chained (or empty), the
  record a version contributes to a spill batch is its 32-byte
  fixed part (`01` section 3.4), and batches stay dense.

`01` section 5.3's writer's-view table is refined in one row:
"head creator = `T`, deleter = 0 → overwrite in place" applies
**only when both the old and the new value are inline**. If
either side is chained, the writer instead writes the new value
(as a new chain, if chained), rewrites its own version's cell
to name the new representation, and puts the old chain — if any
— on the transaction's **detached-chain list**: chains that were
referenced only by this transaction's own never-visible version
and are freed when the transaction reaches its terminal
transition (after publication at commit; after undo at abort).
Freeing them earlier would be wrong: until the terminal
transition, abort undo can still restore a cell that names the
old chain. Freeing them at the transition is safe because the
version was never visible to any other transaction (its creator
was active throughout, `01` section 5.1), so no reader can hold
the chain's address. `Delete` never converts or detaches
anything: it marks the head's deleter field, as `01` specifies,
and the head's chain — inline or not — is freed when vacuum
collects the tombstone.

## 4. Keys

Keys are the hard half of this design, because a B-tree must
*compare* keys it cannot necessarily hold: during descent,
during the leaf's binary search, and against scan bounds. This
section's representation keeps every comparison **exact** —
section 4.4's primitive compares the real byte strings, with
the stored prefix serving only as a fast path — while keeping
the common case (keys that fit inline, prefixes that differ
early) exactly as fast as today's.

### 4.1 Keys in leaves

A leaf cell stores its key per section 3.1: whole if
`K ≤ KEY_INLINE_MAX`, else the first `KEY_PREFIX_BYTES` bytes
plus a key chain holding bytes `[KEY_PREFIX_BYTES, K)`.

All version cells of one key store the same prefix bytes and
name **the same key chain**: a key's bytes are identical in
every version, so the chain is written once, by the `Put` that
creates the key's first version, and shared by the key's cells
for as long as any of them exists. This sharing is safe —
unlike the separator case of section 4.3 — because all the
sharers are consecutive cells in one leaf, created and
collected as a group: vacuum frees the key chain exactly when
it removes the key's last remaining cell (the whole-chain
collection of `05` section 4, rule 2, and the last step of
collecting any version set that empties the key). A key that is
deleted and later re-inserted gets a fresh chain; nothing tries
to resurrect the old one.

Within a leaf, binary search compares the target against stored
keys with the primitive of section 4.4. Distinct keys in one
leaf can share a 64-byte prefix (only possible for chained
keys); the search then narrows to the run of prefix-equal
cells, and each candidate in the run is resolved by an exact
full comparison, which streams the candidate's key chain.
A leaf holds at most a few dozen cells, so the run is short;
section 8 states the worst case honestly.

### 4.2 Separators and high keys: stored form

An internal cell becomes:

| Size | Field | Notes |
|---|---|---|
| 8 | separator total length `S` | length of the separator string this cell denotes (section 4.3) |
| 8 | separator chain head | PageID of the key chain holding the separator's bytes past the stored prefix; 0 iff fully stored |
| 8 | child PageID | as today |
| `SS` | stored separator bytes | `SS = min(S, KEY_PREFIX_BYTES)` |

The leftmost-child pseudo-cell keeps its convention: `S = 0`,
head 0, no stored bytes — now unambiguous, because real keys
and separators are never empty (section 4.3's separators have
length ≥ 1, and empty keys are rejected at the API).

The page header's high key gets the same treatment. The fields
at offsets 24 (high key length) and 32..63 (reserved) become:

| Offset | Size | Field | Notes |
|---|---|---|---|
| 24 | 2 | high key stored length | bytes stored at offset 64: `min(S, KEY_PREFIX_BYTES)`; 0 with total length 0 = no high key (rightmost node), as today |
| 26 | 2 | reserved | zero |
| 32 | 8 | high key total length `S` | 0 = no high key |
| 40 | 8 | high key chain head | 0 iff the high key is fully stored |

The high key's stored bytes remain at offset 64, before the slot
array, exactly as today. The worst-case internal cell is
`24 + 64 = 88` bytes plus a 2-byte slot, so an internal page
holds **at least 44 children** even when every separator needs
a full stored prefix and a chain — fanout stays healthy at any
key size, which is what keeps tree height (and therefore the
number of comparisons per operation) independent of the
configured maxima.

### 4.3 Separators are shortened prefixes

A separator in the old design is a copy of the first key of the
child it bounds. Copying a 10 GB key into every ancestor — and
into high keys — would multiply storage and make splits copy
gigabytes. This design instead stores, as the separator for a
child `C` created by a split, the **shortest prefix of `C`'s
first key that is strictly greater than every key in the left
sibling** — concretely, if `A` is the left half's last key and
`B` is the right half's first key, and `i` is the first byte
position at which `A` and `B` differ (with "`A` ends" counting
as a difference at position `|A|`), the separator is
`B[0..i]`, the first `i + 1` bytes of `B`. It satisfies
`A < separator ≤ B` by construction, which is all routing ever
needed: `jomodb-design/03` section 7 already notes that a
separator is a fence, not an existence claim, and a fence
shorter than the key it was cut from is still a fence. (A
separator therefore need not be a key that exists, or ever
existed — it joins the existing case of separators naming
deleted keys.)

Consequences, each deliberate:

- **Separator chains are short.** The separator string's length
  is `i + 1` — one more than the common-prefix length of two
  *neighbouring* keys. Neighbouring keys that differ within 64
  bytes (the overwhelming norm) produce separators stored
  entirely inline, even when the keys themselves are gigabytes
  long. A separator needs a chain only when two adjacent keys
  share a prefix of 64 bytes or more, and the chain then holds
  `i + 1 − 64` bytes — proportional to the shared prefix, not
  to the key. The information-theoretic floor is honest: two
  keys that agree on their first `n` bytes admit no separator
  shorter than `n + 1` bytes, so the worst case (keys differing
  only in their last byte) still stores an almost-full-length
  separator. No representation can do better; this one does no
  worse.
- **Splits never copy a key chain.** Creating a separator reads
  at most the two boundary keys' common prefix plus one byte:
  if the stored prefixes already differ, that is decided from
  the cells in hand; if not, the two keys' chains are streamed
  in lockstep until they differ. Either way the work is
  proportional to the shared prefix, not to the key length, and
  the leaf cells being split keep their own key chains
  untouched — only the small cells move.
- **High keys transfer, never copy.** When a node splits, the
  right sibling inherits the node's old high key *descriptor*
  (stored bytes, total length, chain head) as part of the
  split's page rewrites; the split node's new high key is the
  new separator. A chain thus has exactly one owning header or
  cell at all times (section 2.3), and the transfer is ordinary
  page content for the WAL. The same holds when an internal
  split promotes a separator upward: the promoted cell's
  descriptor moves to the parent verbatim.
- **Separators are created exactly once**, at the split that
  creates the boundary, from the two keys that boundary
  separates. Separator posting by re-descent
  (`jomodb-design/03` section 5, step 4) carries the descriptor
  computed at the split; internal splits promote existing
  separators and never compute new strings, because their
  boundaries are existing separators. Root installation uses
  the split's separator as-is.

One lifetime note: a separator's chain is freed only if its
owning cell or header ceases to exist. Internal pages are never
unlinked in this design (`05` section 5.4) and separators are
never removed from them (no merge), so in practice separator
and high-key chains live as long as their page. The rule is
stated for completeness, not because the event occurs.

### 4.4 The exact comparison primitive

All key comparisons in the tree — descent routing, move-right
checks against high keys, leaf binary search, scan bound tests
— go through one primitive. Given a **stored descriptor**
(stored bytes, total length, chain head) denoting a byte string
`σ`, and a target byte string `t` (in memory: an API argument,
a scan bound, or another key being inserted), `compare(σ, t)`
returns the sign of `σ − t` in lexicographic byte order:

1. Compare the stored bytes against the first `stored length`
   bytes of `t`. If a differing position exists among them, it
   decides the result.
2. If the stored bytes are exhausted with no difference:
   - if the descriptor is complete (total length = stored
     length), `σ` is a prefix of `t`: the result is decided by
     length — equal lengths mean equal strings, otherwise the
     shorter string is smaller;
   - otherwise, stream the descriptor's chain from the head,
     continuing the byte-by-byte comparison against `t` from
     where the stored bytes ended, until a position differs
     (decides), the chain ends (`σ` exhausted: length decides,
     as above), or `t` ends first (`t` is a proper prefix of
     `σ`, so `σ > t`).

Comparing two stored descriptors (needed when a split computes
a separator, and when vacuum or the tree checker validates
order) is the same procedure with both sides streaming.

**Exactness argument.** Lexicographic order is decided by the
first differing byte position, or by length if there is none.
The primitive examines positions in increasing order and
decides only at a differing position or when one string is
exhausted — it never decides from a prefix that still agrees.
The stored prefix is therefore a cache of the string's first
bytes, not an approximation of the string: every decision the
tree makes with descriptors is the decision it would make with
the full strings in memory. Formally, define `σ(descriptor)` =
stored bytes ++ chain bytes; sections 4.1–4.3 maintain the
invariant that `σ` is the string the descriptor claims to
denote (the key, the separator, the fence). The tree invariants
I1–I7 of `jomodb-design/03` section 2 are statements about
these denoted strings — with I1's "separator keys may duplicate
a leaf key" relaxed to "a separator is a string `S` with
`max(left subtree) < S ≤ min(right subtree)`", which section
4.3's construction guarantees — and every routing, search, and
scan decision is a comparison of denoted strings through the
primitive. The enhanced tree therefore routes exactly as the
old full-string tree did; overflow changes where bytes live,
never what they mean.

### 4.5 Scans with large keys and bounds

`ScanRange(start, end)` keeps its semantics (`01` section 5.2:
the snapshot content of `[start, end)`, ascending, phantom-free)
with descriptor mechanics:

- Descent to `start`'s leaf and the leaf-to-leaf walk are as
  today, with every bound test (`key ≥ start`, `key < end`,
  the move-right high-key checks) done by the primitive. A bound
  is an in-memory string, however long; comparing it against a
  chained stored key streams the stored chain, never the bound.
- For each emitted entry, the key must be materialized (the API
  returns owned key copies): a chained key is assembled by
  streaming its chain once. The value is materialized as in
  section 3.3. A scan over large entries therefore does work
  proportional to the bytes it returns — unavoidable, since it
  returns them — and holds no extra chains pinned between
  leaves: the scan's inter-leaf state remains the last returned
  key's identity, now carried as a reference to the entry
  already assembled in the result (plus its descriptor), not a
  fresh copy.
- A scan whose range covers many large values materializes all
  of them into the result vector. That is the existing API
  shape (section 6.2), stated here because overflow makes the
  sizes real: the storage layer streams; the API materializes.

## 5. WAL, recovery, and chain lifetimes

### 5.1 Logging chains: one PageImage per page, nothing else

Overflow pages are write-once (section 2.2), and that collapses
their logging to a single rule:

**An overflow page's WAL footprint is one `PageImage`
record** (type 6 of `03` section 2.2), appended by the creating
transaction, chained into its prev-LSN chain, carrying the
page's complete as-written image. This is `03` section 3.1's
trigger 2 — first publication of a newly allocated page —
generalised in one step: the "publication" of a chain page is
its becoming reachable, the head page from the version cell
that will name it, each later page from its predecessor's next
pointer, both of which are part of the as-published images
themselves. No Update record ever names an overflow page (there
is no second write to describe), and the FPI trigger 1 of `03`
section 3.1 never fires for one (it is never modified after a
checkpoint either — it is never modified at all). Exactly one
further record form can name an overflow page: a system
**PageRewrite** (type 10) of a version batch's first page,
carrying the same image with the previous-batch field changed
— the severing and relinking rewrites of section 2.2, written
by vacuum or by an undo batch copy under transaction ID 0
(`03` section 2.6). A PageRewrite is a post-image, so it needs
no FPI before it, and it is the only post-publication write
any overflow page ever receives.

A streamed value chain (`08-streaming-api.md` section 3)
is published under the same rule, spread over the
stream's life: each page's first-publication `PageImage`
is appended under the streaming transaction, in fill
order, as the page becomes final (section 2.2's
refinement). The footprint of a streamed chain is
therefore identical in kind to a whole-written one's —
one `PageImage` per page, nothing else — and `03` section
2.7's account of incomplete chains covers a stream's
partial chain without new words: it is a chain no
committed version references, reclaimed by abort cleanup
and the FSM rebuild.

Three consequences worth stating:

- **No multi-GB record exists.** The largest record in the log
  remains a page image (~4 KiB plus framing): `03` section 2.3's
  size bound is untouched, and a 10 GB `Put` is ~2.66 million
  small records, not one large one. The log buffer's spill
  discipline and the segment machinery of `03` section 5 see
  nothing new.
- **WAL volume for a large write is ≈ 1× the data**, not 2×:
  there are no before-images, because there is no before state
  worth naming — the page did not exist, and undo never needs
  the chain's bytes (section 5.2). A naive span logging of chain
  pages would have doubled this.
- **Redo is install-verbatim**, as for every PageImage: if the
  page's on-disk page LSN is older than the record, the image
  replaces the page. A torn overflow page is repaired by the
  same mechanism as a torn tree page (`03` section 3.2) — in
  fact more simply, because the page's only record is its
  image, so a chain page is reconstructible whenever its
  creating transaction's records are retained, which the
  truncation bound of `03` section 5.1 already guarantees for
  any page a live cell can name.

The tree-page changes a large operation makes — the leaf cell
install, a conversion (section 3.4), splits and separator
postings — are logged by the ordinary Update records of `03`,
indistinguishable from a small operation's. Chain head PageIDs
are bytes inside cells, hence inside spans; the WAL never
learns what a chain is.

### 5.2 Atomicity: visibility does all the work

A large `Put` becomes visible exactly the way a small one
does: at its transaction's publication (`01` section 4.3), when
the Commit record is durable and the outcome is published. The
ordering inside the transaction — chains written before the
cell that names them (section 3.3) — plus the WAL rule gives
the crash story:

- **Crash before commit.** The transaction is a loser. Recovery
  undo walks its records (`04` section 6): Update records are
  compensated physiologically (the leaf cell disappears, a
  conversion is un-converted), and PageImage records are
  *skipped* by undo's existing rule — `04` section 6.1 steps
  over a PageImage via its prev LSN, because a pre-image has
  nothing to undo. For an overflow page that skip is the whole
  story on the page itself: the chain's bytes stay in the file,
  unreferenced, until abort cleanup frees the pages (section
  5.3). No partial value is ever visible: the only path to a
  chain is through a version cell, and the cell is either
  undone or was never installed.
- **Crash after the Commit record is durable.** The transaction
  is a winner; all its records — chain images included —
  precede the Commit record in the log and were flushed with
  it, so redo installs the complete chain and the cell that
  names it. There is no state in which a committed cell names
  a partially written chain: the chain was complete in the log
  before the cell's Update record was appended, let alone
  before the Commit flush.
- **Runtime abort** is the same story without the crash:
  rollback's undo removes the cells, abort cleanup frees the
  chains.

### 5.3 Freeing chains, and why it is safe

Chains are freed in exactly three situations, all of which are
"the owning reference is being destroyed by the component that
owns the lifetime rules":

1. **Abort cleanup.** When a transaction's abort processing
   completes — at runtime, or in recovery for a loser — every
   chain the transaction created is released, and the chains
   on its detached-chain list (section 3.4) with it: at abort
   those are a subset of the created chains, because undo
   first restores the representation that names a detached
   chain and the undo of the creating insert then removes the
   version that held it. At runtime the release is
   **deferred** under the deferred-free rule below; in
   recovery it is immediate, because recovery runs before any
   reader exists. In recovery,
   undo's PageImage skip rule gains one clause: a skipped
   PageImage whose page is a value or key chain page adds that
   page to the loser's free list, applied when the loser's undo
   completes (before its End record). **Version batch pages are
   excluded from that clause**: a batch the loser created may
   hold committed versions (the spill of `01` section 3.4
   persists across the abort), so its pages are group property,
   not the loser's; the loser's own records inside a batch are
   removed by the key-level undo itself (`01` section 3.4's
   batch copy), and a batch that removal empties is unlinked
   and freed through the quarantine by the same process. The
   rule is idempotent — freeing a page the FSM already marks
   `Free` is a no-op — so a crash during cleanup is harmless:
   the next recovery re-walks the same chain of records and
   re-frees the same pages. (Cleanup is part of abort
   processing, so it precedes the publication of the finished
   `aborted` outcome, `01` section 4.3 rule 2.)
2. **Vacuum collection.** When vacuum collects a version
   (`05` section 4), it frees the version's value chain in the
   same round; when it removes a key's last cell, it frees the
   key chain. When it collects spilled versions, it frees their
   batches whole (`05` section 4, class 5). Freeing is per page:
   each chain page's FSM state becomes `Free` (section 5.4) —
   or passes through `Quarantined` first, for version batches —
   and the allocator may hand the page out again.
3. **Detached chains at the terminal transition** (section
   3.4): freed by the transaction itself as it completes its
   commit or abort, after the point where undo could still
   restore a reference to them.

Safety rests on one argument, applied three times: **a chain
page can be freed only when no transaction can still read it.**
For (2), the reader of a version's value chain is a transaction
whose snapshot sees that version; `05` section 4.1's horizon
argument shows a collectable version is visible to no live
snapshot, and a transaction that resolved the version before
collection still holds a snapshot that sees it — which is
precisely the case the horizon rules out. A reader therefore
never streams a value or key chain vacuum is freeing, and
notably does not need to hold the leaf latch while streaming
(section 3.3): its own liveness as an active transaction is the
pin. For (3), and for the chains of (1) that a transaction's
own versions referenced, the same invisibility holds: the
versions were their creator's throughout — invisible to
everyone else by `01` section 5.1 — so no reader can exist at
all, and the free at the terminal transition is immediate.

**The conversion chain is the one case the snapshot pin does
not cover, and it is why (1) defers.** A conversion chain
(section 3.4) is created by the converting transaction but is
referenced, from the conversion until the abort's undo
restores the inline representation, by a **committed**
version's cell — a version other transactions' snapshots do
see. A reader resolves that version under the leaf latch,
copies the chain's head PageID out of the cell, and streams
the chain after the latch is released (section 3.3); nothing
in the horizon rules speaks for it, because the version is
not being collected — its representation changed under it.
Freeing the chain at abort cleanup would hand its pages to
the allocator while such a reader may still hold the address.
Runtime abort cleanup therefore frees nothing on the spot:

**The deferred-free rule.** Every chain runtime abort cleanup
releases is recorded, with the transaction-ID bound of the
moment (every transaction then in existence has a smaller
ID), on an in-memory deferred list. A deferred chain is freed
only once the status table holds no active transaction below
its bound — that is, once every transaction that was active
at the abort has ended. A reader that copied the chain's
address did so while registered active, before the deferral
was recorded (the undo had already restored the inline
representation by then, so no later reader can resolve the
chain form at all), so the drain condition is exactly "no
such reader remains". The list is pumped at the points that
already release the tree-page quarantine — the page
allocator, before it consults the free set, and the start of
a vacuum round — and additionally at the end of every abort
and commit, and once at shutdown after the abort pass has
brought the active count to zero, where every entry drains.
The deferral is in-memory only, like the quarantine's release
points: a crash forgets it, the chains stay marked in use,
and the open-time FSM rebuild (section 5.4) reclaims them by
reachability — a leak, never a corruption, the same failure
mode this section already accepts for chain freeing in
general. Value and key chain pages consequently need **no
quarantine epoch** of the kind `05` section 5.3 builds for
unlinked tree pages: that machinery protects against stale
*PageIDs held by in-flight descents*, and no descent ever
holds an overflow PageID across operations — descents hold
tree PageIDs; chain addresses are copied out of a cell and
used under the protection of the copier's liveness, which is
what the deferred-free rule waits on.

**Version batches are the exception, and do take the
quarantine.** A reader of a version chain streams
*speculatively*: it enters the batches not knowing which one
holds its visible version, traversing batches whose records may
all prove invisible to it — including batches vacuum is
collecting whole, whose records are invisible to every live
snapshot but whose pages the reader is physically walking to
discover that. The snapshot pin therefore does not cover batch
pages, and the operation epoch does instead: every freeing of
a version batch's pages — vacuum's collection, an undo batch
copy's unlink — marks them `Quarantined`, released to `Free`
only when every tree operation that began before the free has
completed (`05` section 5.3), and a chain walk holds its
operation ticket from the descent until its streaming ends.
Within that protection the severing rewrite of section 2.2 is
also safe in both interleavings: a reader following a
previous-batch pointer either reaches the not-yet-reused batch
(whose records are all invisible to it — the correct walk
continues) or observes the severed 0 and stops (the correct
answer, since everything beyond the severing point was
collectable, hence invisible to every live snapshot).

**Enumerating a chain from its head.** Every freeing above —
and vacuum's enumeration, which is the same walk split from
its marking (section 5.4) — walks the chain from its head
PageID alone, so the walk's page bound must come from the
head page. For a chain written whole that is
`ceil(total length / 4032)`, from the head's total-length
field, exactly as section 7 states. For a **streamed chain**
(flags bit 1, section 2.1) the head's field holds only the
cumulative length of its own page, so that derivation would
bound the walk at one page and leak the rest of the chain;
the bound is instead the **file's page count** — an absolute
ceiling no chain in the file can exceed, so a cyclic walk
still terminates — and the walk ends on the first of a next
pointer of 0, a page that is not an overflow image, or the
bound. Those terminations are also what let the walk absorb
a partial streamed chain: its unpublished tail is reached
through its predecessor's published next pointer and ends
the walk (its own next pointer is 0, or it was never written
back and is not an overflow image at all), and the tail page
itself, if the walk does not reach it, is the FSM rebuild's
to reclaim (section 5.4). Walks that take the total from a
referencing cell or descriptor — the strict reader of
section 2.1 and every read path — are unaffected: their
bound stays `ceil(total / 4032)`.

Freeing itself is not WAL-logged, consistently with the FSM
being derived state (`05` section 7): the durable facts (the
cell is gone; the version is collected) are logged, and chain
reachability is recomputed from cells, never trusted from a
log of frees. The failure mode of a crash between a collection
and the next FSM snapshot is therefore a **leak, never
corruption**: some freed pages are not yet known free and are
recovered by the rebuild of section 5.4.

### 5.4 The FSM and vacuum, extended

`05` section 2's FSM covers tree pages. It is extended, with
its invariants intact, to overflow pages:

- Every overflow page has an FSM entry, in `05` section 2's
  vocabulary: `kind` = `Overflow`, `state` = `InUse` while its
  chain is retained and `Free` once freed; `freeBytes` /
  `garbageBytes` are 0 while retained and meaningless for it —
  the FSM's interest in an overflow page is membership
  accounting (which pages exist, which are `Free`), not space
  figures. The recompute-from-image rule of `05` section 3
  applies trivially: an overflow page's entry is set at creation
  and at freeing, and there is no third event in its life.
- Vacuum's per-round work is unchanged in shape: it visits
  leaves by `garbageBytes` as today, and chain freeing rides
  along with the version collection it already performs
  (section 5.3, case 2), in the order of `05` sections 4.2 and
  5.3: **reference removal first** — the logged leaf rewrite
  removes the owning cell while the chain is still intact — and
  **direct freeing second**: vacuum enumerates the chain's
  PageIDs by walking its next links (sound, because no page is
  freed until the enumeration is complete) and then marks each
  page `Free`. Marking chain pages counts toward the round's
  work quantum (`05` sections 5.3 and 6), and the round's time
  bound (`vacuum.max_ms`) is checked during long chain frees as
  well. If a round stops mid-chain, the unmarked pages are
  leaks — `InUse`, referenced by nothing — recovered by the
  rebuild catch-all below; a half-freed chain is **never
  re-walked**, because a freed page may already have been reused
  and reformatted. Resumption derives from the cell's absence
  plus FSM state, never from the chain's own links.
- The rebuild fallback of `05` section 7 becomes exact for
  overflow pages: the rebuild already scans every leaf cell
  (for `garbageBytes`); it now also collects every live chain
  head — value heads from version cells, key heads from leaf
  cells, separator and high-key heads from internal pages and
  headers, and version batch heads from each leaf group's
  oldest cell, following each batch's previous-batch links to
  the end of its chain — and marks every overflow page not
  reachable from a collected head as `Free`. This is the
  catch-all that recovers the leaks of section 5.3, and it is
  the only place reachability is computed globally.

## 6. Buffer pool behaviour and the API

### 6.1 Streaming through the pool

Neither reads nor writes of large values pin more than a
constant number of frames:

- **Writing a chain** holds one frame at a time: fetch (or
  allocate-and-fetch) the next chain page, fill it, stamp it
  with its PageImage record's LSN, mark it dirty, unpin, move
  on. The pages are written back by the pool's ordinary steal
  policy under the WAL rule; a chain larger than the whole pool
  streams through it without distress, which matters because
  the default pool is 1,024 frames ≈ 4 MiB against a 10 GiB
  maximum value.
- **Reading a chain** (section 3.3) likewise holds one frame at
  a time and unpins as it goes. No chain page is latched —
  overflow pages have no latch protocol; the frame's ordinary
  pin is the whole story, and write-once (section 2.2) is what
  makes latch-free reading sound.
- **Comparisons** that stream a key chain (section 4.4) hold
  one frame at a time and typically stop at the first differing
  byte, so their pool footprint is one frame and their I/O is
  proportional to the shared prefix, not the key.
- `Error::BufferFull` remains possible where it exists today —
  at the leaf install, if every frame is pinned by other work —
  and keeps its existing meaning (the transaction is rolled
  back; abort cleanup frees the just-written chain). It is now
  the error's only source in the design: the version-chain
  bound it also used to name is gone (`01` section 3.4), and a
  spill writes its batch pages one frame at a time exactly like
  any other chain creation. Chain streaming itself needs only
  one freeable frame at a time, so it is not a new source of
  pool exhaustion.

### 6.2 What the API returns, stated plainly

The public API materializes. `Tx::get` returns
`std::vector<std::byte>` — **a `Get` of a 10 GB value returns a
10 GB vector, and the caller must have the memory for it**; the
storage layer streams (section 6.1), but the API's shape
copies the full value into the caller's hands, and no storage
design can change that. `Tx::scan_range` returns a vector of
entries with owned keys and values, so a scan over large
entries materializes the whole result the same way.
`Tx::put` takes the value as a span — the caller has already
materialized it before the call. These are properties of the
frozen public header, recorded here so the costs in section 8
are read with them in mind; whether a future API should offer
streaming reads is open decision OD-E.

### 6.3 Pre-commit staging

On the storage side there is almost nothing to stage: `Put`
receives the caller's bytes and streams them directly into the
chain under the transaction (section 3.3), relying on
publication — not on staging — for atomicity (section 5.2).
How the transaction layer accounts for the memory of in-flight
operations against a soft limit, and what spills where when
that limit is exceeded, is specified in
`07-memory-limit-and-spill.md` and deliberately not duplicated
here.

## 7. Failure and error cases

| Case | Result |
|---|---|
| Key longer than `storage.max_key_bytes` | `Error::KeyTooLarge`; nothing written |
| Value longer than `storage.max_value_bytes` | `Error::ValueTooLarge`; nothing written |
| Empty key | `Error::InvalidArgument` (unchanged) |
| Buffer pool cannot free a frame during a large `Put` | `Error::BufferFull`; the transaction is rolled back (existing contract) and abort cleanup frees the partial chain |
| I/O error while writing a chain (including disk full, as an OS error) | `Error::Io`; the sticky-error policy of `03` section 1 poisons the Db, as for any WAL/page write failure |
| Allocation reaches the end of the addressable file mid-chain | Treated as an I/O-class failure of the allocation (`Error::Io`); the partial chain is freed by the ensuing rollback |
| Checksum failure reading an overflow page at runtime | `Error::Corrupt` — the page is not trusted, and (unlike recovery, section 5.1) the runtime has no mandate to repair pages in place |
| Chain structure inconsistent (payload lengths do not sum to the total length; next pointer names a non-overflow page; walk exceeds the page count implied by the total length) | `Error::Corrupt`. The walk is bounded by `ceil(total length / 4032)` pages when the total comes from the referencing descriptor; a walk that starts from a chain head alone uses the head's declared total — or, for a streamed chain (flags bit 1), whose head declares only its cumulative length, the file's page count (section 5.3) — so a cyclic chain is detected by the bound, never looped on forever |
| `Get` of a value larger than available memory | The storage layer streams correctly; assembling the API result can fail in the allocator (`std::bad_alloc`). This is a property of the API shape (section 6.2), not a storage error, and no enumerator is invented for it |
| Crash at any point of a large write | Section 5.2: loser cleanup or winner completeness; no partial value is ever visible |

## 8. Cost summary

Stated plainly, per operation, with `V` = value size,
`K` = key size, `P` = shared-prefix length with a neighbouring
key, `H` = tree height:

| Operation | Cost |
|---|---|
| Small key, small value (both inline) | As today, plus a larger cell (56-byte overhead vs 20) |
| `Put` of a large value | `ceil(V / 4032)` overflow pages written, the same count of PageImage records (≈ 1× V of WAL), O(1) frames; plus the leaf work of a small `Put` |
| `Get` of a large value | `ceil(V / 4032)` page fetches, one frame at a time; O(V) memory for the API result |
| Lookup / descent with a large key | `O(H · log fanout)` descriptor comparisons, each O(1) unless stored prefixes tie; a tie streams chains to the first differing byte — O(P) page touches, not O(K), unless the keys agree almost everywhere |
| Leaf binary search, adversarial prefixes | Distinct keys in one leaf sharing a >64-byte prefix force exact comparisons against the prefix-equal run; worst case ≈ (cells per leaf) chain streams, each bounded by the first-difference position. This is linear in the bytes that must be examined to distinguish the keys at all — any exact comparison has the same floor — and vanishes when prefixes differ within 64 bytes, which natural keys do |
| Split involving large keys | Cells moved: O(page). Separator creation: O(P) bytes examined, a separator chain of `max(0, P + 1 − 64)` bytes. **No key or value chain is ever copied by a split** |
| Repeated overwrite of a large value | One full chain per retained version (section 3.2), reclaimed by vacuum under the horizon |
| Restart | Unchanged from `03`/`04`: chains are pages; redo installs their images like any page's |

Nothing in the design is quadratic: every cost above is linear
in the bytes the operation itself reads or writes, times a
factor bounded by tree height or by the cells in one leaf.

## 9. Interpretations and open decisions

Interpretations made in this document, stated for review:

- **Config key names.** The commission's correction did not
  name the keys; `storage.max_key_bytes` /
  `storage.max_value_bytes` are assumed, following the
  `00-overview.md` section 4.4 registry's dotted-namespace
  style (`checkpoint.*`, `wal.*`, `vacuum.*`, `tx.*`, `log.*`).
  If the registry work in `00` prefers another namespace, only
  section 1.1 changes.
- **"10 GB" is 10 GiB** (10,737,418,240 bytes), matching the
  registry's binary byte defaults.
- **Keys are arbitrary byte strings.** The correction says keys
  are byte arrays; the old design's UTF-8 validation of keys
  (`jomodb-design/02` section 4) is therefore dropped — bytewise
  lexicographic comparison was already the ordering rule, so
  nothing else changes. The empty key stays rejected
  (`Error::InvalidArgument`), as the API has always done. This
  is the interpretation with the widest API-visible effect in
  this document and the one most worth the owner's attention.
- **Thresholds are format constants, not configuration**
  (section 1.2): `KEY_INLINE_MAX` = 1,024,
  `KEY_PREFIX_BYTES` = 64, `VALUE_INLINE_MAX` = 1,024.
- **Separators are shortened prefixes** (section 4.3), not
  copies of keys; separators were already fences rather than
  existence claims, and this extends the same licence.
- **Value chains are per-version; key chains are per-key**
  (sections 3.2, 4.1). The asymmetry is forced by the data:
  versions differ in their values and agree in their key.

Open decisions for the owner:

- **OD-A — The header's size constants. DECIDED (owner,
  2026-12-03).** `kMaxKeySize` / `kMaxValueSize` stay in the
  public header as the compiled-in defaults of section 1.1 —
  both 10 GiB, replacing 1,024 and 1,978 — and the `storage.*`
  configuration keys override them at open time. The constants
  state the defaults only; the operative limits are the
  configured values. Nothing remains open here.
- **OD-B — Separator chain sharing.** Section 4.3 gives each
  separator its own shortened string rather than referencing
  the leaf key's chain. The alternative — separators pointing
  into the key's chain, with reference counting or
  reachability-based freeing — saves the separator chain's
  bytes (usually zero or a handful of pages, since separators
  are shortened) at the price of a second lifetime mechanism
  for chains. Rejected here; recorded because it is the one
  place this design spends storage to buy simplicity.
- **OD-C — Threshold tuning.** The constants of section 1.2
  are chosen for healthy fanout and split behaviour at any key
  size, not measured against a workload. If large-key or
  large-value workloads become real, `KEY_PREFIX_BYTES` and
  the inline thresholds are the knobs; changing them is a
  format change (new format version), not a configuration
  change.
- **OD-D — Version chains that outgrow one leaf. DECIDED
  (owner, 2026-12-03): the bound is lifted.** The mechanism is
  `01` section 3.4's spill, built on this document's chain
  machinery exactly as anticipated here: the in-leaf segment
  stays bounded by a placement budget, the tail beyond it
  moves into version-chain batches (chain kind 3, section
  2.1), and section 3.4's remaining role is the one it always
  had — the newest-version clause keeps spilled records at
  their 32-byte fixed part. No per-key version bound remains.
- **OD-E — Streaming reads and writes. DECIDED (owner,
  2026-12-04): the streaming API is added.** The API
  materializes results (section 6.2); the streaming
  operations that complement it — `Tx::stream_put`,
  `Tx::stream_get`, `Tx::stream_scan_range` — are
  specified in `08-streaming-api.md`, built on this
  document's one-frame streaming (section 6.1) and chain
  machinery, with the one format refinement of
  section 2.2 (publication finality for streamed chains).
  The materializing operations keep their shape.
