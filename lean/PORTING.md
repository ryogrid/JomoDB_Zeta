# JomoDB_Zeta Lean port — porting notes

The C++23 implementation in `../src` and `../include` is the ground
truth; the design documents in `../design-mvcc/` explain intent.
This file records the module mapping and every deliberate deviation
from the C++ semantics, with reasons. The governing instruction is
to preserve the original semantics as far as possible: anything not
listed here is intended to behave exactly as the C++ does.
Implementation progress is tracked in TODO-impl.md.

## Module mapping

| C++ | Lean | Notes |
|---|---|---|
| `src/common/crc32c.hpp` | `JomoDB/Crc32c.lean` | |
| `src/common/config.hpp/.cpp` | `JomoDB/Config.lean` | |
| `src/common/text_log.hpp/.cpp` | `JomoDB/TextLog.lean` | |
| `include/jomodb/jomodb.hpp`, `src/core/jomodb.cpp` | `JomoDB/Api.lean` (+ `Db`, `Tx`) | |
| `src/storage/page.hpp/.cpp` | `JomoDB/Page.lean` | |
| `src/storage/file.hpp/.cpp` | `JomoDB/File.lean` | POSIX shim in `native/posix_io.c` |
| `src/storage/disk_manager.hpp/.cpp` | `JomoDB/DiskManager.lean` | |
| `src/storage/buffer_pool.hpp/.cpp` | `JomoDB/BufferPool.lean` | |
| `src/storage/meta_page.hpp/.cpp` | `JomoDB/MetaPage.lean` | |
| `src/storage/free_space_map.hpp/.cpp` | `JomoDB/FreeSpaceMap.lean` | |
| `src/tree/overflow_chain.hpp/.cpp` | `JomoDB/OverflowChain.lean` | |
| `src/tree/page_diff.hpp`, `src/tree/page_change_sink.hpp` | `JomoDB/PageDiff.lean` | |
| `src/tree/tree.hpp/.cpp` | `JomoDB/Tree.lean` | |
| `src/wal/log_record.hpp/.cpp` | `JomoDB/LogRecord.lean` | |
| `src/wal/log_manager.hpp/.cpp` | `JomoDB/LogManager.lean` | |
| `src/wal/checkpoint.hpp/.cpp` | `JomoDB/Checkpoint.lean` | |
| `src/recovery/recovery.hpp/.cpp` | `JomoDB/Recovery.lean` | |
| `src/core/tx_state.hpp` | `JomoDB/TxState.lean` | |
| `src/tx/version_store.hpp/.cpp` | `JomoDB/VersionStore.lean` | |
| `src/tx/memory_budget.hpp`, `src/tx/spill_file.hpp/.cpp` | `JomoDB/Spill.lean` | |
| `src/tx/lock_manager.hpp/.cpp` | `JomoDB/LockManager.lean` | |
| `src/core/tx.cpp` | `JomoDB/Tx.lean` | |
| `src/scheduler/scheduler.hpp/.cpp` | `JomoDB/Scheduler.lean` | |
| `src/scheduler/vacuum.hpp/.cpp` | `JomoDB/Vacuum.lean` | |
| `src/core/stream_state.hpp` | `JomoDB/Stream.lean` | with the stream operations in `Tx.lean` |
| `src/core/db_inner.hpp/.cpp` | `JomoDB/Db.lean` + `JomoDB/Open.lean` | |
| `src/cli/main.cpp` | `Cli/Main.lean` (`jomodb-cli`) | |

Tests: `../tests/*.cpp` → `Test/*Test.lean`, run by the
`jomodb-test` executable with counted checks, mirroring the C++
`CHECK` macro discipline.

## Representation choices (semantics preserved)

_To be filled in as modules land; every deviation from the C++
semantics is recorded here with its reason._

- Config (`JomoDB/Config.lean`): the C++ `ConfigError` carries a
  full `ErrorState` — the taxonomy code plus the `std::error_code`
  (errno) behind `Error::Io`. The Lean `ConfigError` carries only
  the code (as `ConfigErrorCode`, restricted to the two codes the
  loader can produce) and the message, because Lean's IO layer does
  not expose the raw errno of a failed open/read. The observable
  behaviour matches: parse failures are `invalidArgument` with the
  `<file>:<line>: <detail>` message, and an unreadable file is `io`
  with the path as the message.
- TextLog (`JomoDB/TextLog.lean`): the C++ class owns a
  `std::FILE*` behind a `std::mutex` and closes it from its
  destructor. The Lean `TextLog` holds an `IO.FS.Handle` in a
  `Std.Mutex`-guarded state record and has an explicit, idempotent
  `close` standing in for the destructor (logging after `close` is
  a no-op); callers close where the C++ object would go out of
  scope, and dropping the last reference closes the file as well.
  One observable difference remains: when a rotation step fails,
  the C++ stderr report embeds `std::error_code::message()` — the
  OS error text — while the port embeds Lean's rendering of the
  `IO.Error`, because Lean's IO layer does not expose the raw
  errno string (the same limitation recorded for Config above).
  The line format, the other failure reports, and the rotation
  behaviour are byte-identical.
