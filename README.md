# JomoDB

A simple embedded on-disk key-value store written in C++23,
for x86-64 Linux and AArch64 macOS.

JomoDB stores key/value pairs in a single namespace on top of a
concurrent B-link tree whose nodes are 4 KiB pages, managed by a
Clock-eviction buffer pool. All access happens inside transactions
(SS2PL No-Wait: Strong Strict 2Phase Locking with No-Wait conflict resolution), and a
write-ahead log provides crash recovery. The database consists of
exactly two files: the database file and its append-only WAL file
(`<dbfile>.wal`, never truncated).

## Status

The implementation is complete: all six phases of the plan in
[`jomodb-design/09-implementation-plan.md`](jomodb-design/09-implementation-plan.md)
are implemented and tested, and the post-plan Phase 7 (the
torn-page rebuild, decision D8(b)) is implemented as well;
progress is tracked in [`TODO.md`](TODO.md).

- Implementation language is C++23 (The build
  setting, `CMAKE_CXX_STANDARD 23`). Earlier starts
  in Mojo and in Rust were retired before implementation (the Mojo
  standard library lacks threading primitives; both attempts remain
  in the git history).
- Phase 1 (the storage layer) is implemented: page format with
  checksums and compaction, the disk manager, the Clock buffer pool,
  the page allocator and meta page, and `Db::open` / `Db::shutdown`.
- Phase 2 (the B-link tree) is implemented as the internal,
  transaction-less layer: descent with move-right and latch
  coupling, insert with splits and separator posting by re-descent,
  root installation, delete without merge, and range scans.
- Phase 3 (WAL and transactions) is implemented: the log manager
  with its durable-watermark flush discipline, the WAL rule wired
  into buffer-pool write-back, page LSN stamping, the striped key
  lock manager, the transaction API (`Db::begin`,
  `Tx::put/get/delete_/scan_range/commit/rollback`) with runtime
  rollback from the write set, and recovery in `Db::open`
  (analysis, redo, per-key undo) that ignores a torn WAL tail.
  Single-threaded semantics are complete and covered by unit,
  recovery, and kill -9 crash-harness tests.
- Phase 4 (concurrency hardening) is implemented: the shared
  structures were audited against the concurrency model (five
  defects found and fixed during the audit, plus a sixth, F6,
  during the pre-commit review; the audit is recorded in
  `jomodb-design/01-architecture.md` section 3), and a
  multithreaded concurrency suite (serializability-checked stress,
  contention behaviour, buffer-pool fetch storms, concurrent
  log-manager appenders/flushers) passes, including 100
  consecutive stress runs and a ThreadSanitizer run with no data
  races. A throughput benchmark lives in `bench/` with results
  and a scaling analysis in `bench/RESULTS.md`.
- Phase 5 (the REPL client) is implemented: `jomodb-cli` opens
  or creates a database and runs a command session, covered by
  scripted end-to-end tests that drive it over a pipe — the
  documented example session, persistence across processes, and
  a kill -9 smoke test.
- Phase 6 (hardening) is implemented: hand-rolled WAL fuzzing
  (random truncation/corruption of the log tail against the
  recovery scanner and `Db::open`, plus codec mutation fuzzing),
  public-API boundary tests (size limits, empty value,
  single-entry database, multi-level growth, scan edges), a
  graceful shutdown API (`Db::shutdown`, with a CHECKPOINT record
  written to the WAL), and a
  full-suite pass under AddressSanitizer + UndefinedBehaviorSanitizer
  complementing the Phase 4 ThreadSanitizer run. One acceptance
  item remains open through no fault of the code: the
  disjoint-key benchmark's near-linear scaling (decision D15)
  cannot be demonstrated on the development VM, whose shared
  ~1.5-CPU quota saturates first — see `bench/RESULTS.md` and
  `TODO.md`.
- Phase 7 (torn-page rebuild, decision D8(b)) is implemented: if
  `Db::open`'s recovery detects a torn DB page — including a torn
  meta page — it automatically rebuilds a fresh DB file by
  replaying the WAL's valid prefix (committed transactions only),
  atomically swaps it in, and opens normally; the WAL is never
  truncated or rotated. Covered by a dedicated test suite that
  corrupts data, internal, and meta pages between opens, plus the
  refusal cases (an emptied or missing WAL still fails the open
  with a corruption error rather than fabricating an empty
  database).

## Building and running

```sh
# Debug build — assertions on; the build the test suite runs against
cmake -S . -B build -DCMAKE_BUILD_TYPE=Debug
cmake --build build -j
ctest --test-dir build --output-on-failure   # the full suite
./build/jomodb-cli /tmp/example.db           # the REPL client

# Release build — the build to deploy, and the only build to benchmark
cmake -S . -B build-release -DCMAKE_BUILD_TYPE=Release
cmake --build build-release -j
./build-release/jomodb-bench                 # the throughput benchmark
```

The test suite (CTest, 20 tests) covers the page/WAL codecs,
the buffer pool, the B-link tree against a model, transactions,
recovery and a kill -9 crash harness, the concurrency suite,
WAL fuzzing, API boundary tests, graceful shutdown, and the
scripted REPL end-to-end test. The throughput benchmark is a
standalone binary, not a CTest test: it runs the disjoint-write,
disjoint-read, and shared-write workloads at 1, 2, 4, and 8
threads and prints the median committed ops/sec of three runs
per configuration. Always benchmark the Release build — a Debug
build's numbers (unoptimized code, assertions checked on every
operation) say nothing about throughput. Recorded runs are in
[`bench/RESULTS.md`](bench/RESULTS.md).

Sanitizer passes, as run for Phase 4 (ThreadSanitizer) and
Phase 6 (AddressSanitizer + UndefinedBehaviorSanitizer):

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

## Formal verification (Lean 4)

The repository also contains a Lean 4 port of the implementation
under [`lean/JomoDB/`](lean/JomoDB/), written as an executable
specification: same on-disk formats, same WAL procedures, same
locking rules. The two implementations produce byte-identical
database/WAL files and can open each other's databases
(correspondence record: [`lean/PORTING.md`](lean/PORTING.md)).

On top of the port, the [`lean/Proofs/`](lean/Proofs/) development
machine-checks the two headline properties of the model, with no
`sorry` and no axioms beyond Lean's standard three (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Isolation** — every execution satisfies ANSI REPEATABLE READ:
   no dirty reads, and re-reading a key a transaction has read
   returns the same value unless the transaction itself wrote it.
   Phantoms on range rescans are permitted by the statement — and
   do occur in the implementation (pinned by a regression test).
2. **Crash recovery** — after a crash at any point, recovery
   restores exactly the committed state of the WAL's decodable
   valid prefix, both for the checkpoint-restart path and for the
   D8(b) rebuild-from-scratch path.

Both theorems' literal first formulations turned out to be false
and were refuted by machine-checked counterexamples; what is
proved is the strongest true form of each (for Theorem A the
original statement is kept in the source with the strongest true
form proved alongside it; Theorem B's statement was amended to
the proved form). The step from the proved model to the IO code
rests on the port correspondence above; the model↔IO refinement
layer itself remains open — three items in
[`lean/TODO-PROOF.md`](lean/TODO-PROOF.md), all standing on the
missing IO execution semantics for tree operations.

Two parallel lines: `lean/` (summarized above) and `lean-2/`, a
snapshot of an independently developed proof line (branch
`openrouter-lene` at commit `4af2056c`, where its development
continues; it packages the remaining refinement obligations into
a single explicitly labelled assumption). A comparison of the two
lines is in [`lean/proof-comparison.md`](lean/proof-comparison.md).

Pointers: Japanese overviews for non-experts —
[`lean/PROOF_ABSTRACT_JA.md`](lean/PROOF_ABSTRACT_JA.md) and
[`lean-2/PROOF_ABSTRACT_JA.md`](lean-2/PROOF_ABSTRACT_JA.md);
proof scale reports —
[`lean/ProofScaleReport.md`](lean/ProofScaleReport.md)
(40 proof files, 39,346 lines) and
[`lean-2/ProofScaleReport.md`](lean-2/ProofScaleReport.md)
(25 proof files, 33,129 lines); progress and the full audit
trail — [`lean/TODO-PROOF.md`](lean/TODO-PROOF.md).

```sh
cd lean        # or: cd lean-2
lake build                             # lean/: 197 jobs; lean-2/: 167 jobs
lake env lean Proofs/AxiomAudit.lean   # lean/: 222 theorems; lean-2/: 260 entries — standard axioms only
lake exe jomodb-test                   # 1,281,142 checks, 0 failures (both lines)
```

## API summary

The public header is [`include/jomodb/jomodb.hpp`](include/jomodb/jomodb.hpp);
the full contract is
[`jomodb-design/07-public-api.md`](jomodb-design/07-public-api.md).

- `Db::open(filepath)` / `Db::open_with_options(filepath, Options)`
  — create the two files if neither exists, otherwise open and
  run recovery. Exactly one file present is `Error::Corrupt`.
  `Options` carries `frame_count` (buffer pool size).
- `Db::begin()` — start a transaction. `Db` is a copyable
  handle, safe to share across threads. `Db::shutdown()` is the
  only public termination operation and the graceful stop: it
  refuses new transactions, aborts the active ones, verifies
  none remain, flushes all dirty pages, syncs the DB file,
  appends a CHECKPOINT record to the WAL certifying the
  recovery point, and closes the files (idempotent on success;
  a failed shutdown leaves the files open and may be retried).
- `Tx::put(key, value)` / `Tx::get(key)` / `Tx::delete_(key)` /
  `Tx::scan_range(start, end)` — the operations. `scan_range`
  returns all entries with `start <= key < end` in ascending
  order; an empty `end` is unbounded and an empty `start`
  scans from the first key.
- `Tx::commit()` — append the Commit record and flush the WAL
  past it (the durability point), then release all locks.
  `Tx::rollback()` — append an Abort record, undo the write
  set, release all locks. Destroying a live `Tx` rolls it back.
- Every fallible call returns `std::expected<T, ErrorState>`;
  the `ErrorState` payload carries the `Error` taxonomy
  (`NotFound`, `TxAborted`, `TxNotActive`, `DbClosed`,
  `InvalidArgument`, `KeyTooLarge`, `ValueTooLarge`,
  `BufferFull`, `Io`, `Corrupt`) plus the OS error preserved
  behind `Io`. A no-wait lock conflict
  aborts the calling transaction and reports `TxAborted`;
  `NotFound` and the validation errors leave it active.
- Limits: keys up to 1,024 bytes; values up to 1,978 bytes
  guaranteed for any key (per-operation values up to 4,025
  bytes may fit, depending on the key and the target leaf —
  see `jomodb-design/02-files-and-pages.md` section 5). An
  empty value is legal and distinct from a missing key.

## Design

The full design and implementation plan live in
[`jomodb-design/`](jomodb-design/README.md): architecture, file and
page formats, the B-link tree, the buffer pool, WAL and recovery,
transactions and locking, the public API, and the REPL client.

Key design points:

- Keys and values are arbitrary byte arrays — no encoding (UTF-8 or
  otherwise) is imposed on either. Size limits are configuration
  driven (10 GiB each by default).
- Public API: `jomodb::Db::open`, `Db::begin`, `Tx::put`, `Tx::get`,
  `Tx::delete_`, `Tx::scan_range`, `Tx::commit`, `Tx::rollback` —
  fallible calls return `std::expected<T, ErrorState>`, and the database handle is
  safe to share across threads.
- Concurrency control: SS2PL-NoWait. A transaction that hits a lock
  conflict is rolled back immediately and reports an error.
- C++ standard library (including the STL) only; no third-party
  libraries. ISO C++ has no fsync, so file I/O goes through POSIX
  file descriptors (`::pread` / `::pwrite` / `::fsync`) behind the
  disk manager.

## REPL client

`jomodb-cli <dbfile>` opens (or creates) a database and starts a
command session:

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

- The WAL file grows without bound (no truncation, no checkpoints).
- A torn database page after a power loss is detected by checksum
  and rebuilt at open by replaying the WAL — but only up to the
  WAL's valid prefix: if the WAL itself is empty or missing, the
  open still fails with a corruption error rather than fabricating
  an empty database, and a checksum failure during normal
  operation (after a successful open) is reported, not rebuilt.
- `scan_range` may observe phantoms under concurrent writers (no
  snapshot is provided).
- One `Db`, one process: the database files are not locked
  against other processes, and opening the same database from
  two processes is outside the design's scope.

## License

MIT — see [`LICENSE`](LICENSE).
