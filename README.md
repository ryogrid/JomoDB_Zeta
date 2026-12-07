# JomoDB-Z

A embedded on-disk key-value store written in C++23,
for x86-64 Linux and AArch64 macOS.


JomoDB-Z stores key/value pairs in a single namespace on top of a
concurrent B-link tree whose nodes are 4 KiB pages, managed by a
Clock-eviction buffer pool. All access happens inside
transactions: reads run against an MVCC snapshot, writes take
strict two-phase locks that wait (with deadlock detection), and
an ARIES write-ahead log with fuzzy checkpoints provides crash
recovery. A database is a small family of files: the database
file plus a sequence of WAL segment files (see
[Files](#files)).

## Status

The implementation is complete and tested. The original build
(phases 0–8 of [`jomodb-design/`](jomodb-design/README.md)) is
complete, and so is the *mvcc-and-super-enhance* round
([`design-mvcc/`](design-mvcc/00-overview.md), progress in
[`TODO-ENHANCE.md`](TODO-ENHANCE.md)), which replaced the
concurrency control and recovery machinery:

- MVCC snapshot reads combined with strict 2PL writes, waiting
  locks, deadlock detection, and first-committer-wins write
  conflict resolution (was: SS2PL-NoWait).
- ARIES recovery with fuzzy checkpoints, full page images
  (FPI), and WAL truncation (was: a single append-only log,
  never truncated, scanned from offset 0 at every start).
- Overflow storage for keys and values too large for a leaf
  cell; size limits are configuration-driven (was: fixed
  in-page limits).
- A free space map, background vacuum, and a background
  scheduler thread that runs checkpoints, vacuum, and deadlock
  sweeps.
- A configuration file (`jomodb.conf`) read at open, and an
  optional human-readable text log.

A later addition ([`design-mvcc/08`](design-mvcc/08-streaming-api.md))
added a streaming API — `Tx::stream_put`, `Tx::stream_get`,
and `Tx::stream_scan_range` — for moving values too large to
handle whole, in caller-sized chunks (see
[API summary](#api-summary)).

A further change ([`design-mvcc/09`](design-mvcc/09-first-committer-wins.md))
adopted first-committer-wins: a write whose key was committed
by another transaction after the writer's snapshot aborts the
writer with `Error::TxAborted` instead of overwriting a version
its snapshot never saw, so lost updates are no longer possible
(see [Design](#design)).

Earlier starts in Mojo and in Rust were retired before
implementation (the Mojo standard library lacks threading
primitives; both attempts remain in the git history).

## Building and running

```sh
# Debug build — assertions on; the build the test suite runs against
cmake -S . -B build -DCMAKE_BUILD_TYPE=Debug
cmake --build build -j
ctest --test-dir build --output-on-failure   # the full suite
./build/jomodb-cli /tmp/example.db              # the REPL client

# Release build — the build to deploy, and the only build to benchmark
cmake -S . -B build-release -DCMAKE_BUILD_TYPE=Release
cmake --build build-release -j
./build-release/jomodb-bench                  # the throughput benchmark
```

The test suite (CTest, 33 tests) covers the page/WAL codecs,
the buffer pool, the B-link tree against a model, transactions
and MVCC visibility, the lock manager and deadlock detection,
ARIES recovery and a kill -9 crash harness, checkpoints and
restart cases, overflow storage, the memory limit and spill,
the free space map, vacuum, the scheduler, the streaming API,
API boundary tests, graceful shutdown, configuration parsing,
and the scripted REPL end-to-end test. Three fuzzers run as
part of the suite: a WAL record-stream fuzzer; `fuzz_ops`, an
operation-sequence fuzzer that drives interleaved
transactions — the streaming operations included, in random
chunkings — against a snapshot-isolation model, with vacuum
and checkpoint rounds, frozen-copy crash phases, and reopens;
and `fuzz_bytes`, a mutational fuzzer that damages
configuration text and database/WAL bytes (including the
headers of streamed overflow chains, under a resealed
checksum) and exercises the result through the real
open/recovery path in a forked child under a timeout.
Library line coverage is measured with the `JOMODB_COVERAGE`
build option and `tools/coverage.sh` (gcov-based). The
throughput benchmark is a standalone binary, not a CTest
test. Always benchmark the Release build — a Debug build's
numbers (unoptimized code, assertions checked on every
operation) say nothing about throughput. Recorded runs are in
[`bench/RESULTS.md`](bench/RESULTS.md).

Sanitizer passes:

```sh
cmake -S . -B build-asan -DCMAKE_BUILD_TYPE=Debug \
  -DCMAKE_CXX_FLAGS="-fsanitize=address,undefined -fno-sanitize-recover=all" \
  -DCMAKE_EXE_LINKER_FLAGS="-fsanitize=address,undefined"
cmake --build build-asan -j && ctest --test-dir build-asan

cmake -S . -B build-tsan -DCMAKE_BUILD_TYPE=Debug \
  -DCMAKE_CXX_FLAGS="-fsanitize=thread" \
  -DCMAKE_EXE_LINKER_FLAGS="-fsanitize=thread"
cmake --build build-tsan -j
ctest --test-dir build-tsan -R "stress|contention|storm|log_concurrency"
```

(ThreadSanitizer needs ASLR disabled for its shadow mapping on
some kernels — e.g. run the test binaries under `setarch -R`.)

## Using JomoDB-Z as a library

JomoDB-Z is an embedded library: build it once as a static
archive and link it into your own program. The only header a
consumer needs is `include/jomodb/jomodb.hpp`; the library
itself depends on nothing beyond a C++23 standard library and
POSIX file I/O.

Build the static library (`-DBUILD_SHARED_LIBS=OFF` guarantees
a static archive; it is also the default):

```sh
cmake -S . -B build-release -DCMAKE_BUILD_TYPE=Release -DBUILD_SHARED_LIBS=OFF
cmake --build build-release --target jomodb
# produces build-release/libjomodb.a
```

Link it with a plain command line:

```sh
g++ -std=c++23 -I include your_app.cpp build-release/libjomodb.a -pthread -o your_app
```

Or, from a CMake project, take the library target in-tree —
this is the route [`app-sample/`](app-sample/) uses:

```cmake
add_subdirectory(path/to/JomoDB jomodb)
target_link_libraries(your_app PRIVATE jomodb)
```

[`app-sample/`](app-sample/) contains a small, complete
example program (open, insert, get, range scan, update, delete,
snapshot reads, shutdown) with build instructions for both the
in-tree route and a prebuilt `libjomodb.a`.

## API summary

The public header is [`include/jomodb/jomodb.hpp`](include/jomodb/jomodb.hpp);
the contract is [`jomodb-design/07-public-api.md`](jomodb-design/07-public-api.md),
with the enhanced semantics in [`design-mvcc/`](design-mvcc/00-overview.md).

- `Db::open(filepath)` / `Db::open_with_options(filepath, Options)`
  — create the database files if none exist, otherwise open and
  run recovery. `Options` carries `frame_count` (buffer pool
  size) and `config_path` (an explicit configuration file; see
  [Configuration](#configuration)).
- `Db::begin()` — start a transaction, stamped with the current
  MVCC snapshot. `Db` is a copyable handle, safe to share across
  threads. `Db::shutdown()` is the only public termination
  operation and the graceful stop: it refuses new transactions,
  stops the background scheduler, aborts the active
  transactions, takes a final checkpoint, and closes the files
  (idempotent on success; a failed shutdown leaves the files
  open and may be retried).
- `Tx::get(key)` / `Tx::scan_range(start, end)` — read the
  transaction's snapshot. Reads take no key locks and never
  block on a lock conflict. `scan_range` returns all entries
  with `start <= key < end` in ascending order; an empty `end`
  is unbounded and an empty `start` scans from the first key.
- `Tx::put(key, value)` / `Tx::delete_(key)` — take the key's
  exclusive lock, waiting if another transaction holds it, and
  act on the latest state. Three outcomes roll the transaction
  back and report `Error::TxAborted`: a lock wait that ends as
  a deadlock victim, a lock wait that times out, and a
  first-committer-wins conflict — the key's current version
  (or, for `put`, its deleter mark) was committed after this
  transaction's snapshot, so the write would overwrite state
  the snapshot never saw. A conflict abort applies nothing and
  needs no deadlock or timeout; landing the write means
  retrying the whole transaction under a fresh snapshot. For
  `delete_`, the conflict check runs before the `NotFound`
  outcome.
- `Tx::stream_put(key)` / `Tx::stream_get(key)` /
  `Tx::stream_scan_range(start, end)` — the streaming forms of
  the operations above, for values too large to handle whole:
  a `PutStream` assembles one key's value from caller-fed
  chunks and stages it at `finish()` with `put`'s
  semantics: the staging transaction's own reads see the
  value from `finish()` on, and other transactions see it
  at commit, exactly as with `put`. A `GetStream` serves
  the visible value
  sequentially, its total length known at open; a `ScanStream`
  walks a range one entry at a time, each entry's key and
  value themselves read in chunks. At most one stream may be
  open on a transaction at any moment. Opening a `PutStream`
  takes the key's lock and runs the same first-committer-wins
  check as `put`, so `stream_put` itself can return
  `Error::TxAborted` before any byte is streamed. The full
  contract is [`design-mvcc/08`](design-mvcc/08-streaming-api.md).
- `Tx::commit()` — append the Commit record and flush the WAL
  past it (the durability point), then release all locks.
  Writes staged for deferred application (the spill path) are
  applied during commit through the same paths as `put`, so a
  first-committer-wins conflict there makes `commit()` itself
  return `Error::TxAborted`.
  `Tx::rollback()` — append an Abort record, undo the write
  set, release all locks. Destroying a live `Tx` rolls it back.
- Every fallible call returns `std::expected<T, ErrorState>`;
  the `ErrorState` payload carries the `Error` taxonomy
  (`NotFound`, `TxAborted`, `TxNotActive`, `DbClosed`,
  `InvalidArgument`, `KeyTooLarge`, `ValueTooLarge`,
  `BufferFull`, `Io`, `Corrupt`) plus the OS error preserved
  behind `Io`. `NotFound` and the validation errors leave the
  transaction active.
- Limits: keys and values are arbitrary byte arrays, each up to
  a configuration-driven maximum (10 GiB by default for both;
  `storage.max_key_bytes` / `storage.max_value_bytes`). An
  empty value is legal and distinct from a missing key.

## Configuration

The library reads a flat `key = value` configuration file at
open: an explicit path from `Options::config_path` if given,
else `<db file path>.conf` next to the database file if it
exists, else the compiled-in defaults. The repository ships
[`jomodb.conf`](jomodb.conf) with every key present at its
default and explained by a comment — copy it next to a database
file and edit the copy. An unknown or malformed key is a
startup error naming the file and line; nothing is silently
ignored. Keys cover, among others, the storage size limits
above, the WAL segment size, checkpoint and vacuum triggers,
the lock wait timeout, the transaction memory limit below, and
the text log.

The text log is an optional human-readable operations log
(open/recovery summaries, checkpoint and vacuum runs, deadlock
victims). It is not the WAL: nothing reads it back and it plays
no part in durability. It is disabled by default and enabled
through the `log.*` keys (`log.file`, `log.level`, rotation
limits).

## Design

Two design sets live in this repository:

- [`jomodb-design/`](jomodb-design/README.md) — the original
  design: architecture, file and page formats, the B-link tree,
  the buffer pool, the public API, and the REPL client. It
  remains the specification of everything the enhancement round
  does not touch.
- [`design-mvcc/`](design-mvcc/00-overview.md) — the
  *mvcc-and-super-enhance* design: the overview and component
  map (00), MVCC and 2PL (01), deadlock detection (02), the WAL,
  checkpoints, and the meta page (03), ARIES recovery (04),
  vacuum and the free space map (05), overflow storage (06),
  the transaction memory limit and spill (07), the
  streaming API (08), and first-committer-wins (09). Where the
  two sets disagree, `design-mvcc/` wins.

Key design points:

- Keys and values are arbitrary byte arrays — no encoding (UTF-8 or
  otherwise) is imposed on either. Size limits are configuration
  driven (10 GiB each by default).
- Public API: `jomodb::Db::open`, `Db::begin`, `Tx::put`, `Tx::get`,
  `Tx::delete_`, `Tx::scan_range`, `Tx::stream_put`, `Tx::stream_get`,
  `Tx::stream_scan_range`, `Tx::commit`, `Tx::rollback` —
  fallible calls return `std::expected<T, ErrorState>`, and the database handle is
  safe to share across threads.
- Concurrency control: MVCC snapshot reads plus strict 2PL for
  writes, with first-committer-wins on top. A transaction reads
  a fixed snapshot (the last commit timestamp at its begin)
  without locking, so reads are repeatable and never dirty.
  Writers lock keys exclusively and hold the locks to the end
  of the transaction; a conflicting request waits, subject to
  deadlock detection and a lock wait timeout. When the wait
  ends, the waiter's snapshot decides whether its write may
  land: if the key's current version was committed after the
  waiter's snapshot, the waiter aborts with `Error::TxAborted`
  instead of overwriting it. Lost updates are therefore
  impossible — a transaction that read `k = 10` cannot
  overwrite a `k = 100` committed meanwhile; it must retry
  under a fresh snapshot. The resulting isolation is snapshot
  isolation: concurrent transactions can still exhibit write
  skew and read skew, which the design accepts and documents
  (`design-mvcc/01`, `design-mvcc/09`).
- Recovery: ARIES. The WAL carries physiological update
  records, compensation log records (CLR) for undo, and full
  page images (FPI), written on the first modification of a
  page after a completed checkpoint and on the first
  publication of a newly allocated page. Checkpoints are
  fuzzy — foreground work continues while one runs — and
  record the active transaction table and dirty page table;
  afterwards the log prefix they make unnecessary is truncated
  away. A checkpoint's dirty page table seeds each page at the
  position of the page image emitted for it in the current
  checkpoint epoch — the runtime remembers that position
  across write-backs — so the image a torn page would be
  repaired from is the one recovery will actually consult
  (see [Known limitations](#known-limitations-by-design)).
- Fast restart: two meta pages inside the DB file (written
  alternately, each generation CRC-protected) persist the
  restart point. A cleanly shut-down database takes the fast
  path only if the meta page's clean-shutdown flag is set, the
  WAL size still equals the log end recorded at shutdown, and
  the checkpoint record it names verifies with an empty
  transaction table and dirty page table; any failed check
  falls back to full recovery. After a crash, recovery
  analysis starts from the last completed checkpoint's begin
  point and reads only the retained log tail — never the whole
  log.
- Large keys and values: a key or value too large for a leaf
  cell is held in a chain of overflow pages referenced from the
  cell; `Tx::get` still returns the value whole, and the
  streaming API moves such values in caller-sized chunks
  without ever holding them whole. Oversized keys index by a
  stored prefix plus their chain.
- Transaction memory: staged writes are charged against a soft
  limit over all live transactions (256 MiB by default,
  `memory.transaction_limit_bytes`). Payloads that do not fit
  are staged in a per-transaction spill file instead of memory
  and applied at commit; no transaction fails for memory alone.
  Only payloads of at least 1 MiB are spill-eligible — smaller
  payloads always stay in memory, still charged to the budget.
- Space reuse: a free space map tracks reusable space per page
  (in-memory derived state: snapshotted into the WAL as
  FsmSnapshot records at checkpoints and re-derived by a
  reachability walk at open), and vacuum — run by the
  background scheduler — reclaims versions no live snapshot
  can still see and returns emptied pages to the map.
- Background work: one scheduler thread per open `Db` runs the
  checkpoint, vacuum, and deadlock-sweep tasks on configured
  time and workload triggers. The thread starts only when some
  task has a live trigger; with every trigger disabled no
  thread runs, and maintenance can still be driven manually.
- C++ standard library (including the STL) only; no third-party
  libraries. ISO C++ has no fsync, so file I/O goes through POSIX
  file descriptors (`::pread` / `::pwrite` / `::fsync`) behind the
  disk manager.

### Files

A database at `filepath` is a small file family:

- `filepath` — the database file: 4 KiB pages holding the two
  meta pages, the B-link tree, and overflow chains. (The free
  space map is not stored here: it is derived state, carried
  in the WAL as checkpoint snapshots — see below.)
- `filepath.wal.NNNNNNNNNN` — the WAL segment files. An LSN is
  a byte offset in the logical stream the segments concatenate;
  a checkpoint deletes whole segments below its truncation
  bound, so several segment files commonly exist at once.
- `filepath.conf` — the optional configuration file (above).
- A configured text log file (plus its rotations), and a
  transient `filepath.spill.<txid>` file for each transaction
  currently spilling staged writes; spill files are removed at
  the transaction's end and are never recovery input.

Source layout: the public header is the only file under
`include/`; the implementation is organised by component under
`src/` (`core`, `common`, `storage`, `tree`, `wal`, `recovery`,
`tx`, `scheduler`, `cli`).

## Lean port and formal verification

The [`lean/`](lean/) tree carries two related bodies of work,
both in Lean 4 (v4.36.0, Lean core only — no Mathlib).

**Implementation port.** [`lean/JomoDB/`](lean/JomoDB/) is a
complete re-implementation of the C++ feature set — MVCC and
2PL transactions, ARIES recovery, overflow storage, the
streaming API — written module-for-module against the C++
sources ([`lean/PORTING.md`](lean/PORTING.md) records the
mapping and every deliberate deviation). The C++ test suites
were ported with it: the full run is 1,477,566 counted checks
with 0 failures, and the port's CLI reproduces the C++ client's
output byte-for-byte on the scripted transcripts.

**Formal proofs.** [`lean/Proofs/`](lean/Proofs/) proves the
two core properties of the DBMS design as theorems about a
pure state-machine model of the design semantics
([`lean/PROOF-PLAN.md`](lean/PROOF-PLAN.md); progress and gate
records in [`lean/TODO-PROOF.md`](lean/TODO-PROOF.md); a
Japanese overview in [`lean/overview/`](lean/overview/)):

- *Isolation (P1).* In the model of the design as adopted —
  including first-committer-wins — every cycle in the
  serialisation graph of a committed execution contains a
  dangerous structure, and every dangerous structure is either
  a write skew or a read skew: those two are the only ways a
  committed execution can fail to be serialisable. The theorem
  is proved without the commissioned size bounds (it holds for
  executions of any size), and both skew shapes are proved to
  actually occur, by concrete exhibits.
- *Recovery (P2).* The recovered content equals the committed
  content of the durable valid prefix of the retained log —
  the transactions with a Commit record in that prefix — and,
  as a corollary, no transaction committed before the last
  completed checkpoint is lost unless a later transaction that
  also committed within the prefix overwrote it. An earlier
  form of this statement, which read the committed set from
  the final status table instead of from the prefix, was
  falsified by machine-checked counterexamples during the
  proof work; that was a defect of the proof statement, not of
  the design or the implementation, and the falsified files
  are kept in the tree as the record. Recovery is also proved
  idempotent under a crash during recovery itself.

*When recovery cannot succeed.* The proofs characterise the
failure conditions exactly, at the level of the model:

- Without torn pages, open fails only under the failure event
  F: both meta page copies are invalid **and** a log segment
  needed for reconstruction is missing. F is proved
  unreachable at every state the writer can reach, so within
  the model's premises recovery always succeeds; no
  unconditional quantitative claim (such as a proved
  "≥ 99 %") is made — the residual real-world risk lives
  entirely in the premise exclusions below.
- With torn data pages admitted, open fails exactly when F
  holds or some torn page's recovery start point holds an
  ordinary update record rather than a page image — the
  mechanism behind the residual cases named under
  [Known limitations](#known-limitations-by-design). Under
  the condition that every torn page does have a page image at
  its start point, the recovery theorem above is proved to
  hold unchanged. A third behaviour the model admits — a torn
  page absent from the rebuilt dirty page table going silently
  unrepaired — is excluded in the implementation, whose
  recovery marks redone pages dirty and ends with a sharp
  checkpoint before opening.

*Scope and premises.* The theorems are about the design
model, not an IO-level refinement of the C++ code: the
correspondence between model steps and implementation
functions is argued in
[`lean/Proofs/Correspondence.md`](lean/Proofs/Correspondence.md),
with its remaining gaps (G1–G11, among them the tie between
the model's abstract log prefix and the byte-level scanner)
named rather than hidden. Machine-checked ties to real code
exist for the pure components: the CRC32C laws and test
vector, the log-record and meta-page codecs, and the page
splice operation. The premises are stated explicitly (A1–A10
in the plan; among them: the disk never fills, counters never
overflow, I/O errors are fail-stop, corruption the CRC cannot
detect is excluded, and — for the base theorems — a page
write-back is never torn, the assumption the torn-page work
then relaxes). The free space map is outside the recovery
scope: it is derived state, rebuilt at open. The final audit
counts 252 theorems, every one depending only on Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`)
— no `sorry`, no project axioms. Open strengthenings are
recorded in `lean/TODO-PROOF.md`; none is a gap in a proved
statement.

## REPL client

`jomodb-cli [--config <file>] <dbfile>` opens (or creates) a
database and starts a command session:

```
$ jomodb-cli /tmp/fruit.db
JomoDB REPL — opened /tmp/fruit.db (created)
jomodb> begin
ok
jomodb> put apple red
ok
jomodb> get apple
red
jomodb> commit
ok
jomodb> quit
bye
```

Commands: `begin`, `put`, `get`, `del`, `scan`, `commit`,
`rollback`, `help`, `quit`. All access happens inside an explicit
transaction. See
[`jomodb-design/08-client-repl.md`](jomodb-design/08-client-repl.md)
for the full specification.

## Requirements

- A C++23-conforming compiler (GCC ≥ 13 or Clang ≥ 17)
- CMake ≥ 3.20
- x86-64 Linux or AArch64 macOS

## Known limitations (by design)

- Snapshot isolation is not serializability: two concurrent
  transactions can commit a write skew or a read skew (each
  reads a snapshot the other's writes would have changed).
  Lost updates, by contrast, cannot occur: first-committer-wins
  aborts the later writer (see [Design](#design)). Write and
  read skew are the documented semantics of `design-mvcc/01`,
  not defects.
- There is no page-geometry bound on how many versions one
  key can retain: when a key's in-leaf version segment grows
  past its placement budget, its oldest versions spill into
  overflow batches, so a hot key can be updated indefinitely.
  `Error::BufferFull` means the buffer pool itself is
  exhausted. Vacuum is space reclamation only — it collects
  dead versions (in whole spill batches) whether or not any
  write is waiting on the space.
- A torn database page after a power loss is repaired at open
  only when a full page image for it stands at or after the
  page's recovery start point (its recLSN) in the retained WAL;
  an older image that merely survives in the log does not
  repair it. The checkpoint machinery is arranged so that such
  an image exists for every modified page the dirty page table
  names, including pages written back and re-dirtied within one
  checkpoint epoch. Two residual cases are known in which a
  modified page can nevertheless have no usable image, and the
  open then fails with `Error::Corrupt` rather than fabricating
  data: a page that was clean when a checkpoint began but is
  re-modified inside that checkpoint's window (its earlier
  image becomes unreachable, and truncation may remove it), and
  a page not modified since the last completed checkpoint that
  is torn by the checkpoint's own write-back (no image for it
  exists in the epoch at all; the checkpoint protocol's
  ordering is designed to make this unreachable in practice).
  The exposure of the first case is quantified in
  [`lean/overview/torn-page-probability-model.md`](lean/overview/torn-page-probability-model.md),
  and the exact conditions under which recovery can and cannot
  succeed are stated in
  [Lean port and formal verification](#lean-port-and-formal-verification).
- One `Db`, one process: the database files are not locked
  against other processes, and opening the same database from
  two processes is outside the design's scope.

## License

MIT — see [`LICENSE`](LICENSE).
