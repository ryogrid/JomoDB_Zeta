# JomoDB_Zeta Lean port — implementation TODO

Lean 4 port of the C++23 JomoDB_Zeta embedded key-value store (the
MVCC + ARIES enhance line). The C++ implementation in `../src` and
`../include` is the ground truth; `../design-mvcc/` records the
design. The governing instruction is to preserve the C++ semantics as
far as possible; every deliberate deviation is recorded in
PORTING.md.

Progress is managed in this file: one task (or a few small ones) per
commit, each commit pushed with the checkbox ticked.

Toolchain: leanprover/lean4:v4.36.0 (same as the original JomoDB
port). Build with `lake build` in this directory; run the test suite
with `lake exe jomodb-test` once Phase 10 lands the harness.

## Phase 0 — scaffold

- [x] Lake project scaffold (lean-toolchain, lakefile.lean, native
      POSIX shim, library root) — builds green
- [x] PORTING.md with the module-mapping table (filled in as modules
      land) and the representation choices

## Phase 1 — common

- [x] Crc32c — table-driven CRC-32C, byte-identical
      (`src/common/crc32c.hpp`)
- [x] Config — `jomodb.conf` parsing, defaults and overrides
      (`src/common/config.hpp/.cpp`)
- [x] TextLog — the human-readable text log (`src/common/text_log.hpp/.cpp`)
- [x] Api — error taxonomy, `Options`, `Entry`, public constants
      (`include/jomodb/jomodb.hpp` surface types)

## Phase 2 — storage

- [x] Page — format v2 page images: header, cell layout, leaf and
      internal pages (`src/storage/page.hpp/.cpp`)
- [x] File — positioned I/O over the POSIX shim (`src/storage/file.hpp/.cpp`)
- [x] DiskManager — pure pass-through over File (page-id × 4096
      offsets; allocation lives in DbInner, growth is implicit in
      positioned writes) (`src/storage/disk_manager.hpp/.cpp`)
- [x] BufferPool — Clock eviction (`src/storage/buffer_pool.hpp/.cpp`)
- [x] MetaPage — A/B meta pages and fast restart
      (`src/storage/meta_page.hpp/.cpp`)
- [x] FreeSpaceMap — free-space tracking (`src/storage/free_space_map.hpp/.cpp`)

## Phase 3 — tree and overflow

- [x] OverflowChain — chains of kind 1 (value), 2 (key), 3 (version
      batch): read, write, free (`src/tree/overflow_chain.hpp/.cpp`)
- [x] PageDiff / PageChangeSink — page-image diffs for WAL logging
      (`src/tree/page_diff.hpp`, `src/tree/page_change_sink.hpp`)
- [x] Tree — B-link tree: search, insert, delete, split/merge, scan
      cursor (`src/tree/tree.hpp/.cpp`)

## Phase 4 — WAL

- [x] LogRecord — the ARIES record set: page writes with FPI, CLR,
      transaction and checkpoint records (`src/wal/log_record.hpp/.cpp`)
- [x] LogManager — segment files, append/flush, truncation
      (`src/wal/log_manager.hpp/.cpp`)

## Phase 5 — checkpoint and recovery

- [x] Checkpoint — fuzzy checkpoint with ATT/DPT and EndCheckpoint
      (`src/wal/checkpoint.hpp/.cpp`)
- [x] Recovery — ARIES analysis / redo / undo and the fast-restart
      path (`src/recovery/recovery.hpp/.cpp`)

## Phase 6 — transactions

- [x] TxState — transaction state, staged writes, read-your-writes
      (`src/core/tx_state.hpp`)
- [x] VersionStore — in-leaf version segments, version-batch spill,
      snapshot visibility (`src/tx/version_store.hpp/.cpp`)
- [x] MemoryBudget + SpillFile — the per-database soft memory limit
      and spill staging (`src/tx/memory_budget.hpp`,
      `src/tx/spill_file.hpp/.cpp`)
- [x] LockManager — waiting locks with deadlock detection and victim
      selection (`src/tx/lock_manager.hpp/.cpp`)
- [x] Tx — put/get/delete/scan, commit/abort with undo; strict 2PL
      writes + snapshot-isolation reads (`src/core/tx.cpp`)

## Phase 7 — background processing

- [x] Scheduler — checkpoint / vacuum triggers
      (`src/scheduler/scheduler.hpp/.cpp`)
- [x] Vacuum — version garbage collection, batch collection,
      quarantine (`src/scheduler/vacuum.hpp/.cpp`)

## Phase 8 — streaming API

- [x] StreamState + stream_put — overflow-chain assembly with the
      one-page publication lag; values ≤ 1,024 bytes stay inline
      (`src/core/stream_state.hpp`, `design-mvcc/08-streaming-api.md`)
- [x] stream_get — sequential reads, total length known at open
- [x] stream_scan_range — streamed scan keys, in-range write refusal

## Phase 9 — assembly

- [x] DbInner — composition: allocator, registries, subsystem wiring
      (`src/core/db_inner.hpp/.cpp`)
- [x] Open — create / open-existing / recovery dispatch
      (`src/core/jomodb.cpp`, `Db::open`)
- [x] Db / Tx public handles — the Api surface completed

## Phase 10 — CLI and tests

- [x] Cli — the REPL client (`src/cli/main.cpp` → `Cli/Main.lean`)
- [x] Test harness — counted checks mirroring the C++ `CHECK`
      discipline (`Test/Main.lean`)
- [x] Port the C++ test suites (`../tests/*.cpp` → `Test/*Test.lean`);
      suite green — batches 1–4 landed (1,398,953 checks; recovery /
      restart / crash / shutdown / scheduler / vacuum green).
      ConcurrencyTest's stress witness failure is RESOLVED: root
      cause was port-specific — DbInner keeps all subsystem state in
      one IO.Ref record, and eight sites updated it with get-then-set
      pairs, so an update from another lock domain landing between
      the get and the set was silently reverted (a reverted status
      entry made an aborted version read as committed@0; a reverted
      pageCount handed one PageID out twice). All sites now use
      atomic modifyGet / modify.
      The FCW mirror has landed (2026-12-05): the
      first-committer-wins check (C++ ba5c32d, design-mvcc/09,
      OD-F1–F7) is in Tx's apply paths and stream_put's open, and
      the deferred chain frees of the chain-free race fix (C++
      74364fc, design-mvcc/06 section 5.3) are mirrored in DbInner
      — the audit found the hazard live in the port (VersionStore
      materialises chains after the leaf latch, over shared
      buffer-pool frames), so abort cleanup defers instead of
      freeing on the spot; see PORTING.md ("Post-adoption
      mirrors"). Test deltas re-ported: MvccTest (interposed
      delete reworked + five fcw_* scenarios), TxTest (deferred
      commit conflict), ConcurrencyTest (contention retry form,
      fcwrace, chainfree), RecoveryTest (loser replay with the
      draining commit and the new loser E). Verified so far:
      concurrency suite standalone green (634 checks; chainfree
      1,984,502 reads, 0 bad) and storm+logmt standalone green.
      The FULL-suite hang is RESOLVED (2026-12-05): the freeze was
      at process EXIT, not inside a scenario (the earlier
      attribution came from stdout buffered to a file and lost on
      kill; under a pty the suite prints its final total and only
      then blocks). Lean's exit path waits for every outstanding
      task, and the Scheduler / LockManager deadline timers slept
      uncancelled until their deadlines — a backed-off checkpoint
      timer can be an hour out — so the finished process hung on
      the longest surviving timer. Both timers now poll in 50 ms
      chunks and retire early (scheduler: on stop, or when a
      newer timer supersedes it via the timerGen claim; lock
      manager: when the wait resolves), and `LogReader` gained
      the explicit `close` its C++ destructor implied —
      openExisting and the tests close their readers, ending the
      per-open descriptor leak (308 fds to deleted files at the
      hang). Full suite green with a prompt exit: 1,399,656
      checks, 0 failures; concurrency standalone 3x green (634
      checks each). See PORTING.md (Scheduler / LockManager /
      LogManager notes).
      Batch 5 (stream / repl / fuzz) has landed (2026-12-05):
      StreamTest (1,219 checks, incl. the fcw_stream_put and
      stream_locking reworks), ReplTest (26), WalFuzzTest
      (18,519), FuzzBytesTest (40,140), FuzzOpsTest (17,966;
      oracle mirrors TxAborted exactly as the C++ oracle does).
      FULL suite green: 1,477,523 checks, 0 failures, exit 0
      (all 30 suites; per-suite counts identical standalone and
      in the full run). Phase 10 is complete.

## Open decisions

- OD-I1: RESOLVED (recorded in PORTING.md with the TxState task,
  before Phase 6). Concurrency representation: follow the original
  JomoDB port — subsystem state as explicit structures threaded
  through IO operations, real `Std.BaseMutex` / `Std.Condvar`
  where the C++ synchronises, page images as pure values, and
  injected function-value interfaces (ChainDb / TreeDb /
  CheckpointDb / RecoveryDb) for DbInner-owned operations.
- OD-I2: formal proofs are out of scope for this file. This TODO is
  the implementation port only.
