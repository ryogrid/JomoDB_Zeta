# 08. The Streaming API: `stream_put`, `stream_get`, `stream_scan_range`

The public API materializes (`06-overflow-storage.md` section
6.2): `Tx::get` returns a whole value as one
`std::vector<std::byte>`, `Tx::scan_range` returns whole entries,
and `Tx::put` takes a whole value as one span. A host moving a
multi-gigabyte value must therefore hold it entire, twice over
(once to hand it in, once to receive it), even though the
storage layer underneath already moves every large payload one
page at a time (`06` section 6.1). This document adds the
streaming half of the API that `06` section 6.2 and open
decision OD-E anticipated: three operations on `Tx` that hand a
value — and, for a scan, a key — across the API boundary in
caller-sized chunks, never holding more than a bounded number
of payload bytes in library memory at any moment.

The owner's decisions of 2026-12-04 fix the contract; this
document fixes the mechanics:

- The operations are `Tx::stream_put(key)`,
  `Tx::stream_get(key)`, and `Tx::stream_scan_range(start,
  end)`. Each returns a stream object; the caller drives it
  with repeated `write` / `read` calls and ends it explicitly.
- `stream_put` has `put`'s semantics: the exclusive key lock,
  publication at the transaction's commit, discard on abort.
  After `finish()`, the transaction's own later reads see the
  value (read-your-writes), exactly as after a `put`.
- `stream_get` is sequential only — no seek, no re-read. The
  value's total length is known when the stream opens.
  Abandoning a read stream at any point leaves nothing behind.
- **At most one stream is open on a transaction at any
  moment** — any kind, any key. Opening a second stream while
  one is open is an error. While a `stream_put` is open on a
  key, a regular `put` or `delete_` of the same key by the
  same transaction is likewise an error.
- A mid-stream error, or abandoning a put stream without
  `finish()`, **aborts the whole transaction**.
- Value limits stay configuration-driven
  (`storage.max_value_bytes`, default 10 GiB); the limit binds
  streamed values exactly as it binds `put` values.

Everything else in this document is the working out of those
six points against the existing machinery: the version and
lock rules of `01`, the WAL rules of `03`, the chain machinery
of `06`, and the memory budget of `07`. One headline result is
worth stating here: **the streaming API needs no new WAL
record type.** Section 3 evaluates the alternative — a record
type carrying value chunks — and rejects it; the chosen design
publishes overflow chain pages incrementally, by the
first-publication `PageImage` rule that already exists, and
`03`'s record catalogue is unchanged.

## 1. The public surface

### 1.1 Declarations added to the header

`include/jomodb/jomodb.hpp` gains three classes and three `Tx`
methods — additions only; no existing declaration changes.
Keys are `std::string_view` and values are spans, as in the
existing `Tx` methods. All fallible operations return
`std::expected<T, ErrorState>`, as everywhere in the header.

```cpp
// A streamed write of one key's value, opened by
// Tx::stream_put. Move-only. The value is published by the
// owning transaction's commit, exactly as a put's is; the
// stream itself only assembles it. Destroying a stream that
// was never finished aborts the owning transaction.
class PutStream {
  public:
    PutStream(PutStream&& other) noexcept;
    PutStream& operator=(PutStream&& other) noexcept;
    PutStream(const PutStream&) = delete;
    PutStream& operator=(const PutStream&) = delete;
    ~PutStream();  // aborts the transaction if unfinished

    // Appends `chunk` to the value. The whole span is
    // consumed or the call fails; there are no partial
    // writes. An empty span is a no-op success.
    std::expected<void, ErrorState> write(
        std::span<const std::byte> chunk);
    // Ends the value and installs it as the transaction's
    // write of the key, as a put at this point in the
    // operation order would. After a successful finish the
    // stream is spent: further calls report TxNotActive.
    std::expected<void, ErrorState> finish();
    // Bytes accepted by write() so far.
    std::uint64_t bytes_written() const;

  private:
    friend class Tx;
    // (implementation state: shared DbInner + unique
    // stream state, mirroring Tx's own members)
};

// A streamed read of the value visible to the owning
// transaction, opened by Tx::stream_get. Move-only,
// sequential only. Destroying or closing it at any point is
// harmless and leaves nothing behind.
class GetStream {
  public:
    GetStream(GetStream&& other) noexcept;
    GetStream& operator=(GetStream&& other) noexcept;
    GetStream(const GetStream&) = delete;
    GetStream& operator=(const GetStream&) = delete;
    ~GetStream();  // closes, silently

    // The visible version's total value length, fixed when
    // the stream opened.
    std::uint64_t size() const;
    // Copies the next bytes of the value into `dst` and
    // returns how many were copied: dst.size(), or fewer at
    // the end of the value; 0 means the value is exhausted.
    // There is no way to move backwards.
    std::expected<std::size_t, ErrorState> read(
        std::span<std::byte> dst);
    // Releases the transaction's stream slot early.
    // Idempotent; destruction does the same.
    void close();

  private:
    friend class Tx;
    // (implementation state, as above)
};

// A streamed scan over a key range, opened by
// Tx::stream_scan_range. Move-only. The stream is positioned
// on one entry at a time; that entry's key and value are
// themselves read sequentially, in chunks.
class ScanStream {
  public:
    ScanStream(ScanStream&& other) noexcept;
    ScanStream& operator=(ScanStream&& other) noexcept;
    ScanStream(const ScanStream&) = delete;
    ScanStream& operator=(const ScanStream&) = delete;
    ~ScanStream();  // closes, silently

    // Advances to the next entry of the range; true when the
    // stream is now positioned on an entry, false at the end
    // of the range. Advancing discards the previous entry:
    // the key/value readers then serve the new entry from
    // its first byte.
    std::expected<bool, ErrorState> next();
    // The current entry's key length / value length. Fail
    // with InvalidArgument when there is no current entry
    // (before the first next(), or after it returned false).
    std::expected<std::uint64_t, ErrorState> key_size();
    std::expected<std::uint64_t, ErrorState> value_size();
    // Sequential reads of the current entry's key and value,
    // with read()'s contract in GetStream: bytes copied,
    // fewer at the string's end, 0 when exhausted. The two
    // readers are independent; each entry starts both at 0.
    std::expected<std::size_t, ErrorState> read_key(
        std::span<std::byte> dst);
    std::expected<std::size_t, ErrorState> read_value(
        std::span<std::byte> dst);
    // Releases the transaction's stream slot early.
    // Idempotent; destruction does the same.
    void close();

  private:
    friend class Tx;
    // (implementation state, as above)
};
```

And on `Tx`, beside the existing operations:

```cpp
    // Opens a streamed write of `key`'s value (section 2).
    // Takes the key's exclusive lock, waiting as put does;
    // a deadlock-victim or timeout outcome aborts the
    // transaction and returns Error::TxAborted, as put; a
    // wait interrupted by Db shutdown returns
    // Error::DbClosed, as put.
    std::expected<PutStream, ErrorState> stream_put(
        std::string_view key);
    // Opens a streamed read of the value visible to this
    // transaction (section 4), or Error::NotFound when no
    // version is visible; the transaction continues either
    // way, as with get.
    std::expected<GetStream, ErrorState> stream_get(
        std::string_view key);
    // Opens a streamed scan over [start, end) with
    // scan_range's bound conventions (section 5); an
    // oversized bound fails with Error::KeyTooLarge, as in
    // scan_range.
    std::expected<ScanStream, ErrorState> stream_scan_range(
        std::string_view start, std::string_view end);
```

The stream classes live in `namespace jomodb` beside `Tx`,
are implemented in `src/core/` with their state beside
`TxState`, and are friends of `Tx` exactly as `Db` is. Their
internal state is not public surface.

### 1.2 Lifetime and the one-stream rule

- **Lifetime.** A stream is a child of its transaction. The
  transaction must outlive its streams — through whichever
  `Tx` object currently owns it (the move rule below; the
  tie is the same one `Tx` itself has to `Db`); a stream holds the `DbInner` alive
  through the same `shared_ptr` `Tx` holds, but it borrows
  the transaction's state, so using a stream after the
  transaction's owning `Tx` object is destroyed is a
  contract violation, as with `Tx` after its `Db` handles
  are gone (a moved-from `Tx` owns nothing — see the move
  rule below). The reverse order is
  safe: destroying a stream first is always defined (below),
  and every stream method called after the owning
  transaction's terminal transition — commit, rollback, or
  abort, however triggered — returns `Error::TxNotActive`
  (the infallible methods, `size()`, `bytes_written()`, and
  `close()`, simply report their last state or do nothing).
  The same holds after an explicit `close()` of a read
  stream while the transaction lives on: the slot is
  released, the transaction is unaffected, and the stream's
  fallible methods return `Error::TxNotActive` from then
  on. Stream destruction is always safe and never throws,
  including after the transaction has ended.
- **Moving a `Tx` does not disturb its stream.** A stream
  borrows the transaction's *state*, and `TxState`'s
  address is stable across a `Tx` move (it is held by
  `unique_ptr`; `TxState`'s own header states the
  invariant). Moving a `Tx` therefore transfers the handle
  and leaves an open stream fully usable, bound to the
  same state; destroying the moved-from `Tx` object is a
  no-op for the stream. The terminal transitions are then
  invoked on the moved-to `Tx`, with the effects below.
- **The one-stream slot.** `TxState` carries one open-stream
  slot: empty, or the kind and (for `stream_put`) the key of
  the stream currently open. Opening a stream claims the
  slot; `finish()` / `close()` / destruction releases it.
  The checks at any stream open run in this order, each
  before any state changes:
  1. the transaction is usable (`check_usable`:
     `TxNotActive` on a finished transaction, `DbClosed` on
     a closed database — the existing rule for every `Tx`
     operation);
  2. the arguments are valid (section 1.3);
  3. the slot is empty — otherwise `Error::InvalidArgument`,
     and the transaction and the already-open stream are
     both unaffected. A rejected second open never blocks:
     this check runs before any lock wait (section 2.1).
- **Same-key exclusion.** While a `PutStream` is open on key
  `K`, a regular `put(K, …)` or `delete_(K)` by the same
  transaction returns `Error::InvalidArgument` before
  staging or locking anything; the transaction and the
  stream are unaffected. `get(K)` and scans are not
  restricted: nothing of the stream's is installed yet, so
  they observe the pre-stream state (section 2.4). Read
  streams exclude nothing on their key: a `put` may proceed
  while a `GetStream` is open on the same key — the stream
  resolved its version when it opened (section 4.1) and the
  transaction's snapshot does not move. (A second *stream*
  is still excluded by the slot, whatever its kind.) A
  `ScanStream` is the one read stream that does exclude
  something — not a key, but its whole range: while it is
  open, `put` / `delete_` of an in-range key returns
  `Error::InvalidArgument` (section 5.1).
- **Ending the transaction with a stream open.** The slot
  must be empty at the terminal transition, and the three
  ways of arriving there treat an open stream by what the
  stream carries:
  - `rollback()`: any open stream is discarded as part of
    the rollback — a put stream's artefacts are the abort
    procedure's to clean (section 3.5) — and the rollback
    proceeds and reports as usual.
  - `commit()` with a `PutStream` open: the stream is
    unfinished, which is abandonment (below), so the
    transaction aborts and `commit()` returns
    `Error::TxAborted` — the taxonomy's existing "the
    transaction was rolled back" report. Nothing is
    published.
  - `commit()` with a `GetStream` or `ScanStream` open: a
    read stream carries no effects, so it is closed
    implicitly and the commit proceeds normally. Later
    calls on the stream object report `TxNotActive`.
  - `Db::shutdown()` and the destructor's internal close
    abort every active transaction (existing protocol);
    open streams die with their transactions under the
    rollback rule.
  - Destroying the `Tx` object with a stream still open is
    the destructor's existing rollback, with the stream
    discarded as in the rollback rule; the stream object's
    own later destruction is a no-op.
- **Abandonment of a put stream.** A `PutStream` destroyed
  (or move-assigned over) while unfinished and its
  transaction still active runs the transaction's abort
  procedure — the owner's decision: an unfinished streamed
  value is not a state the transaction can continue from,
  because its chain pages are already published under the
  transaction (section 3) and its key lock is held. The
  abort is the ordinary one (`01` section 4.3): undo,
  abort cleanup, lock release, outcome publication. A
  moved-from `PutStream` is inert: destroying it does
  nothing, and its methods report `TxNotActive`.
- **Moved-from read streams, and move-assignment.**
  Moving a `GetStream` or `ScanStream` transfers the open
  stream — slot included — to the target; the source is
  inert exactly as a moved-from `PutStream` is: its
  fallible methods return `Error::TxNotActive`, its
  infallible accessors report an empty state (`size()`
  returns 0), and its `close()` and destruction do nothing
  (in particular, they do not release the slot a second
  time). Move-*assigning* over an open read stream closes
  the overwritten stream first — silently, as its
  destruction would — and then takes over the source's;
  move-assigning over an unfinished `PutStream` is the
  abandonment above.

### 1.3 Argument rules

The stream opens validate their arguments exactly as the
corresponding one-shot operations do:

- `stream_put` / `stream_get`: an empty key is
  `Error::InvalidArgument`; a key longer than
  `storage.max_key_bytes` is `Error::KeyTooLarge` — both at
  open, before any lock or slot claim beyond the checks of
  section 1.2. (The slot is claimed only when the open
  succeeds; a failed open leaves the slot empty.)
- `stream_scan_range`: the bounds follow `scan_range`'s
  conventions exactly — both bounds are validated with
  empty permitted (`validate_key_arg(allow_empty=true)`),
  so a bound longer than `storage.max_key_bytes` is
  `Error::KeyTooLarge` at open; an empty `start` scans
  from the first key, an empty `end` is unbounded, and a
  non-empty `start >= end` opens a stream whose first
  `next()` returns false.
- A streamed value's length limit is enforced during the
  stream, not at open (the length is not known at open):
  section 2.3.

## 2. `stream_put`: assembling a value incrementally

### 2.1 Open: the lock comes first

`stream_put(key)` performs, in order: the checks of
sections 1.2–1.3; then the exclusive lock on `key`, acquired
**waiting**, in exactly `put`'s order (`01` sections 5.2 and
6: the key lock precedes any tree operation, and no latch is
held while waiting). The one-stream slot is claimed only
when the lock is granted and the stream object is created.
If the wait ends as a deadlock victim or in a lock-wait
timeout, the transaction is rolled back by the lock
manager's existing rule and `stream_put` returns
`Error::TxAborted`; no stream exists and the slot was never
claimed. If the wait is interrupted because the `Db` is
shutting down (`LockResult::kInterrupted`), the shutdown's
abort pass rolls the transaction back and `stream_put`
returns `Error::DbClosed` — the `lock_failure_error`
mapping of the one-shot path, unchanged. A transaction that already holds the key's lock
(an earlier `put` or `delete_` of the same key) proceeds
without waiting, as `put` does.

The lock is then held to the transaction's terminal
transition, as for any write (strict 2PL, `01` section 6).

Once the lock is granted, open reads the chain head and runs
the first-committer-wins check of `01` section 6 against it —
the same check `apply_put` runs again at `finish()`, where it
cannot fire, because the lock has been held throughout and
the stream exclusions forbid a same-key `put` / `delete_` by
the same transaction in between. If the head's creator, or
its deleter mark, committed after the transaction's snapshot,
`stream_put` aborts the transaction and returns
`Error::TxAborted` — before any byte is streamed, before any
chain page exists, and before the slot is claimed. Checking
at open rather than only at `finish()` is what keeps a
doomed stream from assembling a value it can never install.

Nothing else happens at open: no version is installed, no
page is touched, and in particular the previous head is
**not** converted yet (`06` section 3.4's conversion is part
of installation, section 2.4).

### 2.2 Assembly: an inline prefix, then chain pages

The stream assembles the value in two stages, mirroring the
representation rule of `06` section 1.2 — a value of at most
`VALUE_INLINE_MAX` (1,024) bytes is stored whole in its
version's cell, and the representation must remain a pure
function of the length, so a short streamed value has to be
able to land inline:

1. **Inline prefix buffer.** The first 1,024 bytes are
   accumulated in a fixed buffer in the stream state. If
   `finish()` arrives with a total of at most 1,024 bytes,
   no chain exists and installation stores the bytes
   inline, byte-for-byte the representation a `put` of the
   same value would choose.
2. **Chain assembly.** The byte that takes the total past
   1,024 starts a value chain (kind 1, `06` section 2.3):
   the buffered prefix becomes the chain's first payload
   bytes, and subsequent bytes fill overflow pages one at a
   time — a 4,032-byte payload buffer in the stream state,
   flushed into a freshly allocated overflow page whenever
   it fills. Section 3 specifies how filled pages are
   published; the stream state the transaction retains is
   the two bounded buffers, the running total, and the
   chain's head and tail PageIDs — never the value.

An empty `write` is a no-op; a value of total length 0 is
legal and installs as an empty inline value, as a `put` of
an empty span does today.

### 2.3 The length limit, enforced on the running total

Each `write` adds its span's length to the running total.
A write that would take the total past
`storage.max_value_bytes` fails with
`Error::ValueTooLarge` and accepts none of its bytes — and,
being a mid-stream error, aborts the transaction
(section 2.5). The limit therefore surfaces at the write
that crosses it, not at `finish()`; a stream that finishes
is known to be within the limit.

### 2.4 `finish()`: installation is `put`'s second half

`finish()` ends the value and installs it. Installation is
exactly the installation half of `Tx::put` (`06` section
3.3 step 2, under the writer's-view rules of `01` section
5.3 and the conversion rule of `06` section 3.4), with the
chain — if the value overflowed — already written by the
stream instead of during the call:

- the chain's tail page is published (section 3.2), so the
  chain is complete before anything references it, in
  `06` section 3.3's order;
- the staged write-set entry for the key is created at this
  point in the operation order: `finish()` is, for
  write-set purposes, a `put` of the streamed value at the
  finish point. It supersedes any earlier staged entry for
  the key exactly as a second `put` would, and a later
  `put` or `delete_` of the key supersedes it in turn —
  including the detached-chain consequences of `06` section
  3.4 when a later overwrite replaces its representation;
- the version cell is installed under the leaf's write
  latch by the ordinary physiological path (an immediate
  apply, like a memory-resident staged `put`): conversion
  of an inline previous head, the spill of `01` section
  3.4 if the segment overflows, and the Update records of
  `03` section 2.3 all proceed as for a `put` whose value
  representation is (inline bytes | chain head, total
  length). This immediate apply is subject to the one
  exception below.

**Deferral behind an earlier unapplied entry.** The
immediate apply has one exception, forced by `07`
sections 4 and 5.3: if the key already has an *unapplied*
staged entry — spill-staged, or memory-staged and deferred
by the contagion rule — a later entry for the key may not
apply ahead of it, because a key's writes must reach the
tree in operation order. `finish()` therefore does not
force-apply the earlier entries; the streamed entry
**defers**, joining the staged write set as an unapplied
entry that the commit path applies in operation order
(`07` section 7.3), after the entries ahead of it. Its
staged representation is the one thing new here:

- if the streamed value finished inline-sized, the entry
  is an ordinary memory-staged entry holding the prefix
  buffer's bytes, marked deferred — indistinguishable
  from a contagion-deferred `put`;
- if the value overflowed, the entry is **chain-resident**:
  it names the chain the stream already wrote (head
  PageID and total length) instead of staged bytes or a
  spill reference. Commit-time application installs the
  version cell naming that chain directly — no re-read of
  the payload, no second chain, and no spill-file round
  trip. The chain is already in the transaction's
  `created_chains` (section 3.3), so an abort before
  commit frees it by the ordinary rule, and the deferred
  entry itself, being unapplied, needs no undo (`07`
  section 7.4).

Deferral is observably equivalent to immediate apply, by
`07` section 5.3's existing argument: the transaction
holds the key's lock throughout, other transactions read
the pre-transaction committed version by snapshot, and
the writer's own reads resolve through the staged entry —
for a chain-resident entry, `get` and the read streams
serve the value from the chain (section 4.1), exactly as
they serve a spill-resident entry from its file. The
alternative — force-applying the earlier entries inside
`finish()` — was rejected: applying a spill-staged
predecessor is O(its value) of streaming and chain
writing inside a call whose contract is merely "end the
value", and it would duplicate `07` section 7.3's ordered
apply phase at a second site with its own partial-failure
states, which is precisely what the contagion rule exists
to keep in one place.

Before `finish()`, the stream has installed nothing, so
the transaction's own reads of the key — `get`, scans, and
any read stream — observe the state as if the stream did
not exist: the snapshot plus the transaction's earlier
staged writes. Read-your-writes begins at `finish()`,
which is the owner's decision stated operationally: the
streamed value is not a value until it is finished.

A successful `finish()` releases the stream slot and
spends the stream. A `finish()` that fails on a storage
error aborts the transaction (section 2.5); a `finish()`
on an already-spent or moved-from stream returns
`Error::TxNotActive` and does nothing.

### 2.5 Errors during the stream abort the transaction

A storage-class failure from `write` or `finish` —
`Error::Io`, `Error::BufferFull`, `Error::Corrupt`,
`Error::ValueTooLarge` — leaves the stream dead and runs
the transaction's abort procedure before the call returns
the error; every later operation on the transaction
reports `TxNotActive`. This is the owner's decision, and it
is also the codebase's existing discipline for operations
that have already made page changes under the transaction
(a failed `put` apply, a failed scan overlay: the operation
returns its error with the transaction aborted). Caller
misuse is not in this class: the `InvalidArgument`
rejections of sections 1.2–1.3 and 2.4 change no state and
never abort.

The published chain pages of an aborted stream are freed
by the abort procedure's existing cleanup: the stream
registers its chain head in the transaction's
`created_chains` list when the first chain page is
allocated (section 3.2), so runtime abort cleanup and
recovery's loser cleanup treat the chain exactly like a
`put`'s chain (`06` section 5.3, case 1). The unpublished
tail page is covered by the same walk (`06` section 5.3's
`free_chain` tolerance, section 3.5 below).

## 3. The WAL design for streamed values

A streamed value's bytes have to reach the log somehow;
the value can be 10 GiB, it arrives over an unbounded
number of calls, and the design's standing rules are that
no WAL record carries a value body (`03` section 2.3) and
that an overflow page's entire WAL footprint is its
first-publication `PageImage` (`06` section 5.1). Three
designs were considered.

### 3.1 The candidates

**(A) Incremental chain publication (chosen).** The stream
assembles the value chain directly, as section 2.2
describes, and publishes each page as it becomes final —
by the existing `PageImage` record (type 6), under the
streaming transaction, chained into its prev-LSN chain,
exactly as `write_chain` publishes today (`06` section
5.1). The one new mechanic is *when* a page becomes final:
a chain page's next pointer names its successor, which a
stream cannot know when the page fills. Publication
therefore lags one page: when page *N*+1 is allocated,
page *N*'s next pointer is set to it and page *N* is
published; the page currently filling is the only
unpublished one, and `finish()` publishes it with next
pointer 0. Section 3.2 specifies the one format refinement
this needs (the header's total-length field).

**(B) A chunk record type (rejected).** A new record
(type 11, `ValueChunk`: transaction ID, prev LSN, a chunk
sequence number, and up to 4,032 payload bytes) appended
per filled buffer, with chain pages assembled later from
the logged chunks. Its one advantage is abort cleanliness
— a loser leaves only log records, no pages to free. Its
costs are structural:

- Assembly has to happen somewhere. At `finish()`, it
  means re-reading the transaction's own chunks — the log
  manager has no runtime read-back path; recovery's reader
  is not a runtime component — and then writing the chain
  pages and their `PageImage`s anyway: the value is logged
  **twice**, once as chunks and once as page images,
  doubling WAL volume for exactly the payloads streaming
  exists for. Deferring assembly to recovery instead makes
  redo materialise pages from chunk sequences — a second,
  logical redo path beside the physiological one `03` is
  built on, and the torn-page rule of `03` section 3.2
  loses its source: a torn chain page is repaired from its
  image, and a chunk sequence is not an image of the page
  (its header fields — next pointer, total length — exist
  in no chunk).
- A chunk record *is* a value body in the log, against
  `03` section 2.3's stated invariant; the record-size
  bound survives (chunks are page-sized), but the
  invariant's purpose — the log describes page changes,
  never payloads — does not.
- Truncation gains nothing material: the pin begins at
  the streaming transaction's first record under either
  design, and the ATT term of `03` section 5.1 holds
  truncation there until the transaction ends. The
  pinning LSNs are not identical — (B)'s first chunk is
  appended when the first 4,032-byte buffer fills, while
  (A)'s first `PageImage` appears only when the *second*
  chain page is allocated (or at `finish()`, for a stream
  that never fills a second page) — so (A)'s pin starts
  at most one page of value later. The qualitative point
  stands: once either design has written anything, the
  log is held from that point for the transaction's life
  (section 3.4).

**(C) Deferred publication (rejected).** Assemble the
pages in the DB file during the stream but append no
`PageImage` until `finish()`, which then publishes every
page (the tail-assembly variant of the spill staging of
`07` section 5.3, with the DB file in place of the spill
file). This keeps the record catalogue untouched, but
`finish()` becomes O(value): ~2.66 million page fetches
and `PageImage` appends for a maximal value, under the
key lock, at the moment the caller asked only to end the
value — the opposite of the incremental progress the API
exists to provide. It also parks a long-lived population
of dirty, unpublished, unlogged pages in the buffer pool
whose write-back has no WAL meaning at all. Staging
through `07`'s spill file instead has the same O(value)
commit-side assembly plus a second full write of the
value to a side file; `07` staging remains what it is
for — the memory-budget path of the one-shot `put`
(section 6.1) — and is not reused here.

### 3.2 The streamed-chain format refinement

Design (A) publishes a page before the value's total
length exists, and `06` section 2.1 puts the whole
string's total length in every chain page's header.
A streamed chain therefore carries a defined variant,
marked in the page itself:

- The overflow header's **flags byte gains bit 1:
  "streamed chain"** (bit 0 remains "initialized"). Only a
  value chain written by a `stream_put` carries it; chains
  written whole (`put`, conversions, key chains, separator
  chains) never do, and version batches (kind 3) are never
  streamed.
- In a streamed chain, the header's total-length field
  holds, on each page, the **cumulative length**: the
  number of the value's bytes stored in the chain up to
  and including this page — `min(total, (i+1) × 4032)` for
  page *i*. The last page's field is therefore the true
  total, equal to the referencing cell's total length,
  and every earlier page's field is exactly checkable
  from its position. The strict chain reader (`06`
  section 2.1's consistency rules, as implemented by
  `read_chain`) verifies the field by this formula when
  the bit is set, and by equality with the total when it
  is clear; payload lengths sum to the total under both
  conventions. Walks that take the total from the
  referencing cell or descriptor — the strict reader, and
  every read path of sections 4 and 5 — keep the walk
  bound of `06` section 7 (`ceil(total / 4032)` pages)
  unchanged.
- **Head-derived walks use a different bound for a
  streamed chain.** Two existing walks start from a head
  PageID alone and derive their page bound from the head
  page's own total-length field: `OverflowChains::
  free_chain` (abort cleanup, detached-chain freeing, and
  recovery's loser-chain freeing) and vacuum's chain
  enumeration (`06` section 5.4). For a streamed chain
  that derivation is wrong: the head declares only the
  cumulative 4,032, so the bound would compute to one
  page and the walk would free or enumerate the head
  alone, leaking the rest. For a chain whose head page
  carries bit 1, both walks therefore bound the walk by
  the **file's page count** — no chain in the file can
  have more pages than the file has pages, so the bound
  still terminates a cyclic walk — and end the walk on
  the first of: a next pointer of 0, a page that is not
  an overflow image, or the bound. The unpublished tail
  terminates the walk by one of the first two: it is the
  page currently filling, so its next pointer is 0 (it
  has no successor yet) when its formatted image is what
  the walk fetches — the runtime case, where the page
  sits in the buffer pool — and it is not an overflow
  image at all when it was never written back, the
  recovery case, where the tail is left to the FSM
  rebuild (section 3.5). For chains written whole, the
  head-derived bound is unchanged. `06` sections 5.3 and
  7 state this rule where they state the walk rules.
- A streamed page's content is final **at its
  publication**, not at its allocation. Before publication
  the page is private to the creating transaction: it is
  allocated (the FSM marks it `InUse` at allocation, as
  for any chain page), formatted with its header (type,
  kind, flags, cumulative length as projected at its
  position — final once the page is full), and filled in
  its buffer-pool frame; its payload-length field and
  cumulative field are completed as it fills, and its
  next pointer is written at the moment its successor is
  allocated, immediately before its `PageImage` is
  appended. `06` section 2.2's write-once rule is
  therefore refined, for streamed chains only: **no
  published overflow page is ever modified** — the
  exception of the batch previous-batch field aside — and
  an unpublished page is not yet part of any chain: no
  cell, and no published page, names it except its
  predecessor's next pointer, which is set only as part
  of publishing the predecessor. A reader can never reach
  an unpublished page, so the refinement is invisible
  outside the creating transaction.
- The unpublished page's page LSN is 0 until publication
  stamps it with its `PageImage` record's LSN (`06`
  section 6.1's rule), so buffer-pool write-back before
  publication is a write of unreachable bytes under a
  stamp no record owns — harmless if a crash preserves
  it, because nothing references the page and the FSM
  rebuild's reachability pass reclaims it (`06` section
  5.4). Checkpoint write-back treats it as any dirty
  frame; the FPI trigger 1 of `03` section 3.1 never
  fires for an overflow page, published or not.

`06` sections 2.1 and 2.2 gain this refinement in place;
it is a header-bit addition, not a format version change.
Every field except the total-length field reads exactly
as today whether or not a reader knows bit 1; the
total-length field is the one field whose meaning the
bit changes, so any reader that consults that field
consults the bit first — the convention is
self-describing through the bit, and no reader needs the
descriptor's total to interpret a page correctly under
the rules above.

### 3.3 Publication order and the chain-staging rule

The stream's publications obey `06` section 5.1 and `03`
section 2.7 unchanged, with the stream as the creating
transaction:

- Each published page's `PageImage` is appended under
  the streaming transaction and chained into its prev-LSN
  chain, in fill order. If the stream is the transaction's
  first write, its first `PageImage` is the transaction's
  first record and creates its ATT entry — the same
  position a `put`'s chain occupies today (`06` section
  3.3 writes chains before the cell).
- The chain is complete in the log before the cell that
  names it: `finish()` publishes the tail page first and
  only then appends the installation's Update records, so
  `06` section 5.2's winner argument holds verbatim — a
  committed cell never names a partially logged chain.
- The stream registers its chain head in the
  transaction's `created_chains` list at the first page
  allocation, so the chain is abort-cleanup property
  from that moment, not from `finish()`.

### 3.4 Truncation: an open stream pins the log like any open transaction

No truncation rule changes. A checkpoint's bound is
`T = min(redo start, min first LSN over the ATT
snapshot, begin LSN)` (`03` section 5.1). A transaction
with an open stream is in the ATT from its first record;
if the stream is its first write, that record is the
stream's first `PageImage`, so the log prefix from that
LSN forward survives every checkpoint until the
transaction ends. A long-lived stream therefore holds
truncation at the start of its chain — exactly as a
long-lived transaction that wrote a large value by `put`
does today, and (section 3.1) as design (B)'s first chunk
would, from a pinning LSN at most one page of value
earlier. This is the honest cost of incremental
publication, stated rather than engineered around: the
alternative — letting truncation pass records a live
transaction's undo may still walk — is not available at
any price, because the stream's transaction can still
abort, and its undo chain is its prev-LSN chain.

### 3.5 Crash recovery of a half-streamed value

A crash with a stream open makes its transaction a
loser: no Commit record exists, and nothing of the stream
is visible — visibility lives in the referencing cell
(`06` section 5.2), which `finish()` never installed.
Recovery walks the ordinary loser path:

- Analysis builds the loser's ATT entry from its first
  record (a `PageImage`, an Update of an earlier
  operation, whichever came first) and marks it loser at
  the log's end, as for any incomplete transaction.
- Undo steps over the stream's `PageImage` records by
  the existing skip rule (`04` section 6.1); the skip
  rule's chain clause (`06` section 5.3, case 1) adds
  each skipped value-chain page to the loser's free
  list, freed when its undo completes. The published
  prefix of the chain is reclaimed here.
- The unpublished tail page has no record. If write-back
  never reached it, it exists only as an allocated
  PageID beyond or inside the file, unreachable from
  every cell; if write-back did reach it, its bytes sit
  in the file equally unreachable. Either way the FSM
  rebuild's reachability pass marks it `Free` (`06`
  section 5.4) — the leak-not-corruption catch-all of
  `03` section 2.7.
- A crash **after** `finish()` but before commit is not
  a streaming case at all: the value is an ordinary
  uncommitted `put`'s, and undo removes its cell and
  frees its (complete) chain by the same rules. A crash
  after the Commit record is durable redoes the complete
  chain and the cell, per section 3.3's ordering.

Runtime abort is the same story without the crash:
rollback's undo plus abort cleanup frees the registered
chain (section 2.5), and `free_chain`'s walk — bounded by
the file's page count for a bit-1 chain, per section
3.2 — reaches the unpublished tail through its
predecessor's published next pointer and ends there: the
tail is in the buffer pool, formatted, with a next
pointer of 0. In recovery the same walk stops one page
earlier, at the last published page, when the tail was
never written back; the tail page itself is then the FSM
rebuild's to reclaim, as above. Either way every
published page is freed and no walk treats the partial
chain as a complete one (`06` section 5.3).

## 4. `stream_get`: reading the visible version sequentially

### 4.1 Open resolves the version, once

`stream_get(key)` resolves the key **exactly as `get`
does**: the transaction's own staged writes first (`07`
section 7.2), and only when no unapplied staged entry
decides the key, the visibility walk of `01` section 5.1
against the transaction's snapshot. The resolution is
made **at open** and never revisited. The cases, in the
order `get` checks them:

- **The key's latest staged entry is unapplied.** That
  entry — not the snapshot — is the transaction's value
  for the key, and the stream binds to it:
  - a staged `Delete` → `Error::NotFound` at open; the
    transaction continues, no stream exists, and the slot
    was never claimed;
  - a memory-resident staged `Put` (a memory-staged entry
    deferred by the contagion rule) → the stream serves
    the entry's staged bytes in place. The bytes cannot
    be released under the stream: a deferred entry applies
    only on the commit path, and `commit()` closes an
    open read stream before its apply phase (section
    1.2), so the entry outlives every read the stream
    makes;
  - a spill-resident staged `Put` → the stream serves the
    value by `pread`ing the spill record sequentially,
    in bounded chunks at increasing offsets from the
    reference the entry holds — the value is never
    assembled whole in library memory, which is the
    point of the stream. `size()` is the record's value
    length, known at open from the reference. A spill
    read failure is `Error::Io` and aborts the
    transaction (`07` section 9.2), as in `get`;
  - a chain-resident staged `Put` — the deferred entry a
    `finish()` leaves behind an earlier unapplied entry
    (section 2.4) → the stream binds to the entry's chain
    exactly as to a committed version's chain, below: the
    chain is complete, published, and the creating
    transaction's own, so no other outcome is possible.
- **Otherwise** (no staged entry for the key, or its
  latest entry is applied) the snapshot walk decides —
  the in-leaf segment under the leaf's read latch, then
  the spill batches if the walk is undecided:
  - No visible version → `Error::NotFound`; the
    transaction continues, no stream exists, and the slot
    was never claimed — `get`'s behaviour, unchanged.
  - A visible version → the stream is bound to that
    version's value representation, copied out under the
    latch as in `06` section 3.3: for an inline value, the
    bytes themselves (at most 1,024) move into the stream
    state; for a chained value, the chain head PageID and
    total length. A version resident in a spill batch is
    treated identically — the walk resolves it to the
    same two forms (a batch record's stored bytes, or its
    value chain head), because where a version sits does
    not change its value's representation (`01` section
    5.1).

`size()` is the bound value's total length, fixed at
open in every case. A snapshot taken before a concurrent
commit does not see it (`01` section 2): a stream opened
before the commit serves the version its snapshot sees,
and a stream opened after it serves the new one — the
stream adds no visibility rule of its own.

### 4.2 Reading: one frame at a time, no latch held

`read(dst)` serves the value's bytes in order from a
cursor that only moves forward. For an inline value the
bytes come from the stream's buffer; for a staged value,
from the staged bytes in place or by sequential `pread`
of the spill record (section 4.1). For a chained value
the stream walks the chain through the buffer pool
exactly as `06` sections 3.3 and 6.1 prescribe for `get`:
fetch a page, copy its payload (or its remainder) into
`dst`, unpin, move on — one frame at a time, no latch held
between or within calls, and the chain walk bounded by
`ceil(total / 4032)` pages (`06` section 7), so a damaged
chain fails with `Error::Corrupt` rather than looping.
`read` returns the number of bytes copied: `dst.size()`
until the value's end approaches, then the short
remainder, then 0 on every call once the value is
exhausted. An empty `dst` returns 0 without distinguishing
"empty span" from "end of value"; callers loop on a
non-empty buffer, as with any sequential reader.

### 4.3 Why the chain cannot be freed under an open read stream

The stream holds no latch and no page pin between calls,
so its safety is the safety of `get`'s latch-free chain
streaming, extended over the stream's longer life — and
the extending argument is the same one: **`06` section
5.3, case 2.** A version's value chain is freed only when
vacuum collects the version, and a collectable version is
visible to no live snapshot. The stream's transaction is
active for the stream's whole life — a stream cannot
outlive its transaction (section 1.2) — and its snapshot
sees the bound version, so that version is not
collectable, and its chain is not freed, while the stream
can still read. The transaction's own liveness is the
pin; no operation ticket is needed for a value or key
chain (`06` section 5.3: chain addresses are used under
the protection of the copier's snapshot, never held
across operations by a descent). The one place an
operation ticket *is* taken is inside the open's walk,
when it continues into spill batches: that walk holds its
ticket from the descent until the batch streaming ends,
per `01` section 5.1 — which, for `stream_get`, is
entirely within the open call, because the walk's outcome
(the value representation) is copied out before the
stream exists.

Vacuum running while a get stream is open is therefore
a non-event for the stream: it may collect other keys'
versions, and this key's older or newer garbage, under
the horizon the stream's own snapshot helps pin (`01`
section 7) — the bound version and its chain are exactly
what the horizon protects.

### 4.4 Errors

A storage-class failure from `read` — `Error::Io`,
`Error::Corrupt` (a chain page's checksum or structure
fails), `Error::BufferFull` — aborts the transaction
before the error is returned, under the uniform rule of
section 2.5; this matches the existing discipline of the
one-shot reads, where a failed chain walk or overlay
inside `get` / `scan_range` already aborts the
transaction rather than leaving it to proceed on a
half-read state. `close()` and destruction are
infallible and silent at any point, including mid-value:
abandoning a read leaves nothing behind — no lock was
taken, nothing was staged, and the slot is simply
released. After `close()`, `read` returns
`Error::TxNotActive` while the transaction lives on
(section 1.2).

## 5. `stream_scan_range`: a scan that hands over one entry at a time

### 5.1 The view is fixed at open — and in-range writes are refused

`stream_scan_range(start, end)` opens a cursor over the
same result `scan_range` would return if called at that
moment: the keys of `[start, end)` in ascending order,
each resolved against the transaction's snapshot per
`01` section 5.2, merged with the transaction's staged
write set as the overlay of `07` section 7.2 presents it
**at the moment the stream opens**. Other transactions'
commits never affect it, as for any read under the
transaction's snapshot. The stream occupies the
transaction's one stream slot for its whole life
(section 1.2), so no second stream can interleave with
it.

The fixed view is enforced, not merely observed:
**while a `ScanStream` is open, a `put` or `delete_` of
a key inside `[start, end)` returns
`Error::InvalidArgument`** — before staging or locking
anything; the transaction and the scan are unaffected,
and the caller may close the scan and retry the write.
(A key is in range under the bound conventions of
section 1.3: `start` empty or `key >= start`, and `end`
empty or `key < end`. An empty range — non-empty
`start >= end` — refuses nothing.) Writes *outside* the
range are unrestricted, as are `get` and the one-shot
`scan_range`: they proceed against the live state by
their own rules and are never consulted by the stream.
The frozen overlay is then well-defined without any
cutoff bookkeeping: the overlay set — the in-range keys
whose latest staged entry at open is unapplied, with
that entry's kind and payload location (staged bytes, or
a spill reference, or a chain-resident entry's chain,
section 2.4) — cannot change while the stream lives,
because the only operations that could add an in-range
entry are refused, and an unapplied entry's payload
cannot be released early: it applies only on the commit
path, and `commit()` closes an open scan stream before
its apply phase (section 1.2).

The choice is deliberate, and it is the owner's own
rationale for the one-stream rule applied one level
down: an unfinished operation should not have the next
operation started underneath it. The alternative — a
write-sequence cutoff freezing the overlay while in-range
writes proceed — would make the scan's membership depend
on staged-vector indices staying stable under discards
for the stream's whole life, machinery no other operation
maintains, to protect a distinction (write now vs. write
after closing the scan) the caller can already express.
The refusal is `InvalidArgument`, discoverable and
recoverable; it never aborts.

**The cursor.** The stream's position is a key, never a
page: the stream retains the last returned entry's key
as a *locator*, in whichever form that key already has —
the key bytes when they are memory-resident (a leaf
cell's stored whole key, or a staged entry's key copy;
charged as scan state, `07` section 2), a key descriptor
(stored prefix, total length, chain head) when the key
is chained, or the staged entry's spill reference when
the key is spill-resident. No latch and no page pin is
held between calls. Each `next()` re-descends from the
root seeking the first key strictly greater than the
cursor key (the first call seeks `>= start`), then walks
forward within the call — leaves left to right with
latch coupling, as `01` section 5.2 — merging the tree's
ascending keys with the frozen overlay set in key order
and resolving each candidate against the snapshot and
the overlay, until it positions on the next visible
in-range entry or exhausts the range. Comparisons
against a descriptor-form cursor use the exact
comparison primitive of `06` section 4.4. The mechanism
is indifferent to structural change between calls, by
construction:

- **Leaf splits** move keys between pages; the cursor
  names a key, so re-descent lands on whichever leaf now
  holds the successor range, and B-link right links
  handle splits concurrent with a descent as usual.
- **Vacuum leaf unlinks** likewise remove pages, not
  keys; and the versions the scan can still return are
  protected while it lives — committed versions by the
  snapshot horizon (`01` section 7), batch pages by the
  operation ticket below, a chained cursor key's chain
  by its key's visible version, which the horizon keeps
  uncollectable.
- **Own writes outside the range** stage entries the
  merge never consults: the overlay set is fixed and
  in-range only, and in-range writes are refused, so no
  post-open entry can enter the scan's key order.

The scan stream holds an **operation ticket** from open
until close. Its per-entry resolution repeatedly enters
the version-batch walk of `01` section 5.1 across the
stream's whole life, and batch pages are protected by
the operation epoch, not by the snapshot (`06` section
5.3): holding one ticket for the walk's duration is
precisely `01` section 5.1's rule — a chain walk holds
its ticket from the descent until its streaming ends —
with the scan's streaming ending at `close()`. The cost
is stated plainly: an idle open scan stream holds back
the reuse of quarantined batch pages, as any long
in-flight tree operation does, and the one-stream rule
bounds a transaction to one such ticket.

### 5.2 Entries: keys are streamed too

`next()` advances the cursor over the underlying scan —
leaves left to right with latch coupling, as `01`
section 5.2 — resolving each key's logical chain and the
overlay in key order, and positions the stream on the
next entry that is visible and in range. On an entry,
four accessors describe it and two readers serve it:

- `key_size()` / `value_size()` — the entry's total key
  and value lengths.
- `read_key(dst)` / `read_value(dst)` — sequential reads
  with `GetStream::read`'s contract (bytes copied, short
  at the end, 0 when exhausted), each with its own
  cursor, both starting at 0 for every entry.

**The key is streamed, not materialized.** This is the
one place the scan stream departs from `scan_range`'s
shape, and it is forced by the size model: a key can be
up to `storage.max_key_bytes` (10 GiB by default), and an
API whose purpose is to never hold a whole payload in
memory cannot hand the caller a whole key per entry. The
entry's key bytes are served from wherever they live —
the cell's stored bytes, the key chain (`06` section
4.1), or, for an entry of the frozen overlay set, the
staged entry's key copy or its spill record (read by
sequential `pread`, as in section 4.1) — as one byte
sequence; the value likewise, from its inline bytes, its
chain (section 4.2's walk), or the overlay entry's
staged bytes / spill record / chain. Neither the key nor
the value of any entry is ever assembled whole in
library memory; the caller's buffer is the only assembly
point. (The one-shot `scan_range`'s merged-map overlay,
which materialises every entry, is exactly what this
stream does not do: the merge of section 5.1 is an
iterator over two sorted streams — the tree walk and the
frozen overlay set — not a map.) The trade-off is stated
for the record: a caller with ordinary short keys pays a
copy loop (or one `read_key` into a `key_size()`-sized
buffer of its own choosing) where `scan_range` hands
over a `std::string`. That is the caller's memory
decision to make, which is the point of the API;
`scan_range` keeps its materializing shape for callers
who prefer it.

Advancing discards the current entry: after a successful
`next()`, both readers serve the new entry from byte 0,
and the old entry's unread remainder is simply gone —
there is no way back, as befits a sequential scan.
Calling `next()` again after it returned false returns
false again. The entry accessors with no current entry —
before the first `next()`, or after it returned false —
fail with `Error::InvalidArgument`; the readers fail the
same way (they do not report a spurious 0, which would be
indistinguishable from an exhausted entry).

### 5.3 Errors

A storage-class failure from `next()` or either reader
aborts the transaction under section 2.5's uniform rule
(the one-shot `scan_range` already aborts on a failed
walk or overlay; the stream inherits the discipline).
`close()` and destruction are infallible at any point,
including before the first `next()` and mid-entry; after
`close()`, `next()`, the accessors, and both readers
return `Error::TxNotActive` while the transaction lives
on (section 1.2).

## 6. Cross-cutting rules

### 6.1 The memory budget (`07`): streamed bytes are not charged

`07` section 2 charges a transaction for the payload
bytes the library **holds** for it. A stream holds none:

- A put stream's retained state is the inline prefix
  buffer (1,024 bytes), one payload assembly buffer
  (4,032 bytes), two PageIDs, and the running total —
  bounded by construction, independent of the value's
  length. The payload bytes themselves are in chain
  pages (buffer-pool frames: shared infrastructure,
  explicitly not charged, `07` section 2) or already
  written back. The stream's fixed state is charged as
  ordinary per-transaction bookkeeping under `07`
  section 2's bookkeeping clause, like a `TxState`'s
  containers; the bytes a `write` call passes through are
  a transient operation copy for the call's duration,
  charged by a scoped charge while the call runs, as
  `07` section 2 already provides for transient copies.
- A get or scan stream's retained state is smaller
  still: a cursor, a chain head, and at most one inline
  value (≤ 1,024 bytes) copied out at open or at an
  entry. Its per-call transient copies are charged
  scoped, as a `get`'s are. The scan stream does **not**
  accumulate result entries, so `scan_range`'s per-call
  result charge (`07` section 2, scan state) has no
  analogue; that difference is the memory point of the
  streaming scan.
- **Streaming does not use spill staging.** A streamed
  value never enters the staged-payload path of `07`
  section 5: it is not held, so there is nothing to spill,
  and its chain is written during the stream, not
  assembled from a spill file at commit (`07` section
  7.3's streaming chain writer is therefore not on this
  path either). A host streaming a 10 GiB value under the
  default 256 MiB budget is charged bookkeeping only.
  The one-shot `put` is untouched: its payload arrives
  whole, is charged, and spills exactly as `07`
  specifies. Whether a staged entry already exists for
  the stream's key affects only *when* the streamed entry
  applies, never its accounting: behind an earlier
  unapplied entry, `finish()`'s entry defers to commit
  (section 2.4), and its payload — already in its chain —
  is no more charged than a spill file's payload is.

The exemption is about memory, not about disk: a
transaction that streams many large values grows the WAL
and the DB file by the sum of what it writes — bounded
only by the per-value configuration limit times the
number of writes, exactly the exposure of repeated
one-shot `put`s — and, per section 3.4, holds WAL
truncation at its first record for as long as it lives.

### 6.2 Checkpoint and vacuum while streams are open

No new interaction exists, and the document states why
rather than adding machinery:

- **Checkpoint.** A checkpoint is page- and log-level;
  streams are transaction-level. A put stream's published
  pages are ordinary dirty pages with `PageImage`
  records; a checkpoint flushes and truncates around
  them under the bound of section 3.4. Its unpublished
  tail is one dirty frame among others (section 3.2).
  Read streams hold no pages at all between calls.
- **Vacuum.** Vacuum collects under the horizon that
  every live snapshot pins (`01` section 7). An open
  read stream's bound version is protected by its
  transaction's liveness (section 4.3); a scan stream's
  batch walks are protected by its operation ticket
  (section 5.1); a put stream's chain is the creating
  transaction's own property, referenced by no cell yet
  and already `InUse` in the FSM from allocation, so
  vacuum has nothing to decide about it. The FSM
  rebuild at open remains the catch-all for every
  crash-leftover (section 3.5).

### 6.3 The REPL

The REPL gains no stream commands. Its values are
keyboard lines; a streaming command would need a byte
source and sink the REPL does not have (files, by name,
are the obvious future candidates — `put` from a file,
`get` to a file — and are a CLI design question, not a
library one). `jomodb-cli` behaviour is unchanged.

### 6.4 What changes where — the complete list

- `include/jomodb/jomodb.hpp`: the additions of
  section 1.1, nothing else.
- `design-mvcc/03-wal-checkpoint-meta.md`: **no change.**
  No record type is added; the catalogue, the truncation
  bound, and the recovery rules are used as they stand.
- `design-mvcc/06-overflow-storage.md`: section 2.1's
  flags byte gains bit 1 and the cumulative-length
  convention for streamed chains; section 2.2 gains the
  publication-finality refinement and its opening
  statement is qualified by it; section 5.1 notes the
  incremental publication of streamed chains; sections
  5.3 and 7 state the page-count walk bound for freeing
  and enumerating a streamed chain from its head; OD-E
  is decided by this document.
- `design-mvcc/01-mvcc-2pl.md`: section 5.2 gains the
  three stream operations beside the four it lists.
- `design-mvcc/07-memory-limit-and-spill.md`: section 2
  gains the stream accounting of section 6.1.
- `design-mvcc/00-overview.md`: this document joins the
  set's table, and section 1's API list grows the three
  operations.
- Implementation homes, for orientation only: the stream
  state lives beside `TxState` in `src/core/`; chain
  assembly extends `OverflowChains` (`src/tree/`) with an
  incremental writer beside `write_chain`; the read side
  reuses the version store's walk (`src/tx/`).

## 7. Error summary

Every error a stream operation can return, and its
effect. "Aborts" means the transaction's abort procedure
runs before the call returns; afterwards the transaction
reports `TxNotActive` from every operation.

| Call | Error | Effect |
|---|---|---|
| any open | `TxNotActive` / `DbClosed` | none (the transaction or database is already over) |
| any open | `InvalidArgument` (bad key/bounds; second stream) | none; transaction and any open stream unaffected |
| `stream_put` open | `KeyTooLarge` | none |
| `stream_put` open | `TxAborted` (deadlock victim / lock timeout) | the transaction was rolled back by the lock wait's outcome |
| `stream_put` open | `DbClosed` (lock wait interrupted by Db shutdown) | the transaction was rolled back by the shutdown's abort pass |
| `stream_put` open | `Io` / `BufferFull` (lock path's storage failures) | aborts |
| `stream_get` open | `NotFound` (no visible version, or a staged delete) | none; transaction continues |
| `stream_scan_range` open | `KeyTooLarge` (oversized bound) | none |
| `stream_scan_range` open | `Io` / `Corrupt` / `BufferFull` (building the frozen overlay) | aborts |
| `stream_scan_range` open | — (an empty range is a stream whose first `next()` is false) | — |
| `put` / `delete_` on an open put stream's key | `InvalidArgument` | none; the stream stays open |
| `put` / `delete_` on an in-range key while a scan stream is open | `InvalidArgument` | none; the scan is unaffected |
| `write` | `ValueTooLarge` (running total crosses the limit) | aborts |
| `write` / `finish` | `Io` / `BufferFull` / `Corrupt` | aborts |
| `read` / `read_key` / `read_value` / `next` | `Io` / `Corrupt` / `BufferFull` | aborts |
| entry accessors, no current entry | `InvalidArgument` | none |
| any method after the transaction ended | `TxNotActive` | none |
| `finish` on a spent stream | `TxNotActive` | none |
| `write` on a spent stream | `TxNotActive` | none |
| `read` / `next` / accessors / `read_key` / `read_value` after `close()` | `TxNotActive` | none; the transaction lives on |

## 8. Testing obligations

The implementation must land with tests covering, at
minimum:

1. **Round-trips across the size boundaries**: streamed
   values of total length 0, 1, 1,024 (inline boundary),
   1,025 (first chained value), one full chain page
   (4,032 payload bytes), a page boundary ±1, several
   pages, and several MiB — each read back by `get`,
   by `stream_get`, and after a clean reopen; chunked
   writes at awkward chunk sizes (1 byte, prime sizes,
   chunk boundaries that straddle the inline threshold
   and page boundaries).
2. **Read-your-writes**: after `finish()`, the same
   transaction's `get` and `scan_range` see the streamed
   value; before `finish()`, they do not.
3. **Snapshot isolation of read streams**: a `stream_get`
   opened before a concurrent transaction commits a new
   version serves the old value to its end; opened after,
   the new one. The same for a scan stream's entries.
4. **Abort discards streams**: a finished stream's value
   is absent after rollback (and after a crash-reopen);
   an unfinished stream abandoned by destruction aborts
   the transaction (later operations report
   `TxNotActive`, the key's prior committed state is
   intact, and the partial chain's pages are reclaimed —
   FSM free count recovers).
5. **Crash mid-stream**: a database frozen while a stream
   is mid-value (pages published, tail unpublished)
   reopens cleanly; the key reads as its last committed
   state; the tree checker is clean; the partial chain
   does not leak into visibility. Crash after `finish()`,
   before commit: same, through the ordinary loser path.
6. **Scan streaming**: a range mixing inline values,
   chained values, chained keys, and keys whose versions
   are resident in spill batches; overlay of the
   transaction's own staged writes as of open; empty
   ranges; `next()` past the end; entry accessors with
   no current entry.
7. **The one-stream rule**: every pairing of a second
   open (put/get/scan × put/get/scan) fails with
   `InvalidArgument` while the first stream is
   unaffected and completable; `put`/`delete_` on an
   open put stream's key fail likewise; after
   `finish()`/`close()`, a new stream opens.
8. **Error-mid-stream aborts**: an injected I/O failure
   during `write`, during `finish`, and during a chained
   `read` each abort the transaction; a write crossing
   `storage.max_value_bytes` (configured small) returns
   `ValueTooLarge` and aborts.
9. **Lock behaviour**: `stream_put` on a key another
   transaction holds waits, then proceeds on its commit;
   a deadlock cycle through a stream's lock aborts the
   victim, whose `stream_put` returns `TxAborted`.
10. **Interoperation**: a value written by `stream_put`
    is read by `get` and vice versa, in both
    representations (inline and chained), including
    after the version is superseded and its inline
    predecessor converted (`06` section 3.4), and after
    the version itself spills to a batch (`01` section
    3.4), where `stream_get` must still serve it.
11. **Multi-page streamed-chain reclamation**: abort —
    by destruction and by rollback — of a stream whose
    chain spans several pages returns *every* page to
    the FSM free count (the head-derived bound of
    section 3.2 would free only the head); vacuum
    collection of a committed multi-page streamed chain
    likewise returns all of its pages.
12. **Crash in the publication-lag window**: a database
    frozen while the last published page points at an
    allocated-but-unpublished successor reopens cleanly;
    no reader treats the published prefix as a complete
    chain; the key reads as its last committed state;
    the unpublished tail is reclaimed by the FSM
    rebuild, not leaked into visibility or lost from the
    free count.
13. **Corrupted cumulative length**: a streamed chain
    page whose cumulative-length field is corrupted
    (checksum resealed) is detected by the strict reader
    and reported as `Error::Corrupt`.
14. **`stream_get` over staged state**: on a key whose
    latest staged entry is an unapplied spill-resident
    `put` (the stream serves the value from the spill
    file, without assembling it), an unapplied
    memory-resident `put`, a chain-resident deferred
    entry, and a staged delete (`NotFound` at open, the
    transaction continues).
15. **`finish()` behind a deferred entry**: with an
    earlier unapplied entry for the same key, `finish()`
    defers the streamed entry; a `get` between `finish()`
    and commit serves the streamed value; commit applies
    both entries in operation order and the streamed
    value is the final one.
16. **Idle scan stream across vacuum**: an open scan
    stream held idle across a vacuum round that collects
    batches the scan has yet to walk — the round's
    quarantined pages are not reused while the scan
    lives, the scan then completes with exactly its
    at-open result, and reuse proceeds after `close()`.
17. **Scan cursor and the refusal rule**: a scan stream
    held open across leaf splits and a vacuum leaf
    unlink resumes by key and returns exactly the
    at-open result; `put` / `delete_` of an in-range key
    during the open scan fail with `InvalidArgument`
    (the scan unaffected and completable), while writes
    outside the range proceed and never enter the scan.

## 9. Interpretations and open decisions

Interpretations made in this document, stated for
review:

- **No new WAL record type.** The owner's brief asked
  for the WAL design to be evaluated, chunk records
  included; section 3 records the evaluation and the
  rejection. If the owner prefers the chunk design
  despite its costs, section 3.1 (B) is the seed of that
  design and sections 3.2–3.5 would be rewritten around
  it; everything outside section 3 is independent of
  the choice.
- **The cumulative-length convention** (section 3.2) is
  this document's refinement of `06` section 2.1 for
  streamed chains, contained by the flags bit: existing
  chains are byte-identical to today, and the strict
  reader's checks stay exact under both conventions.
  The alternative — publishing a streamed page only
  once the whole chain exists — is design (C) of
  section 3.1, rejected for its O(value) `finish()`.
- **Uniform abort on storage errors, including read
  streams.** The owner's decision names mid-stream
  errors generally; the write side was its context.
  This document applies it to all three streams
  (section 2.5), noting that the one-shot `get` /
  `scan_range` already abort on a failed walk, so the
  streams are consistent with the codebase's discipline
  rather than inventing one. Caller-misuse errors
  (`InvalidArgument`) never abort.
- **Commit with an open stream** is not covered by the
  owner's decisions; section 1.2 rules it by what the
  stream carries (put stream: abandonment, hence abort;
  read streams: implicit close). The alternative —
  `InvalidArgument` from `commit()` with the
  transaction left active — was rejected because it
  leaves a host holding a transaction it believes it
  ended, in the put case with a half-built value inside
  it.
- **The scan stream's view is fixed at open**, overlay
  included (section 5.1). A live overlay would make an
  entry's existence depend on when the cursor reaches
  it, which no other read in the design does. The freeze
  is enforced by refusing in-range `put` / `delete_`
  while the scan is open, rather than by a
  write-sequence cutoff over the staged set: the refusal
  is the owner's one-unfinished-operation rationale
  applied to the scan's range, and it keeps the frozen
  overlay free of index-stability bookkeeping.
- **`finish()` defers behind an earlier unapplied
  entry** (section 2.4), in a chain-resident staged
  representation, rather than force-applying the earlier
  entries: application order stays in the one place
  `07` section 7.3 already defines it, and `finish()`
  stays O(1) in the value instead of inheriting a
  predecessor's streaming cost.
- **Keys are streamed in scans** (section 5.2), against
  `scan_range`'s materialized shape, because the size
  model permits keys as large as values. This is the
  one place the streaming API is not merely "the
  one-shot operation, chunked".
