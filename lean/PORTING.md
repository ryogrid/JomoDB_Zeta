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

- Page (`JomoDB/Page.lean`): the C++ `TreePage` / `OverflowPage`
  are mutable views over a caller-owned page image; here every
  operation is a pure function over the 4 KiB `ByteArray` image —
  accessors read it, mutators return the updated image — the
  representation the original JomoDB port used. Consequences, all
  confined to this layer's surface: the `bool` insert results
  become `Option PageImage` (`none` = the cell does not fit even
  after compaction, or the page's layout fields disagree; the
  original image is then simply kept by the caller); `std::span`
  results (`high_key`, `cell_content`, a cell's stored key/value,
  an overflow page's `payload`) become owned `ByteArray` copies;
  and the C++ precondition `assert`s (slot ranges, descriptor
  shapes) are documented on each operation rather than checked.
  The byte format, the derived stored-size rules, and the readers'
  defensive clamping on damaged pages are exactly the C++'s. One
  representation note: the C++ `PageType` is a cast of the type
  byte, so a byte naming no page type still compares unequal to
  `kLeaf` in the cell-size parser and falls into its internal
  branch; `PageType.ofByte` mirrors that by reading 1 as `leaf`,
  3 as `overflow`, and every other byte as `internal`.

- Config (`JomoDB/Config.lean`): the C++ `ConfigError` carries a
  full `ErrorState` — the taxonomy code plus the `std::error_code`
  (errno) behind `Error::Io`. The Lean `ConfigError` carries only
  the code (as `ConfigErrorCode`, restricted to the two codes the
  loader can produce) and the message, because Lean's IO layer does
  not expose the raw errno of a failed open/read. The observable
  behaviour matches: parse failures are `invalidArgument` with the
  `<file>:<line>: <detail>` message, and an unreadable file is `io`
  with the path as the message.
- Api (`JomoDB/Api.lean`): keys and values are `ByteArray`
  throughout the public surface. The C++ spells keys as
  `std::string` / `std::string_view` and values as
  `std::span<const std::byte>` / `std::vector<std::byte>`, all of
  which hold arbitrary bytes — keys in particular have no UTF-8
  requirement (design-mvcc/01 section 3.3, OD-1 byte-array keys) —
  while a Lean `String` is UTF-8 and cannot hold them. So
  `Entry`'s fields are both `ByteArray`, and the operation
  signatures that land with the handles follow the same rule
  (key/value spans are `ByteArray`; a `scan_range` result,
  `std::vector<Entry>`, is an `Array Entry`). Paths and other
  genuine text (e.g. `Options.config_path`) remain `String`.
  `ErrorState.os_error` carries only the value of the C++
  `std::error_code`, as an `Option Int` (`none` is the empty
  error code), and only when the failure source exposes one: the
  category is dropped (it is always the system category on the
  POSIX-only target), and Lean's IO layer does not expose the
  raw errno of most failures — the same limitation recorded for
  Config and TextLog above. `std::expected<T, ErrorState>` is
  `Except ErrorState T` (abbreviated `Result`); the C++
  `to_string(Error)` fallback of `"Unknown"` for an out-of-range
  enum value has no counterpart, because a Lean `Error` has no
  such value.
- Api handle deferral: `Api.lean` declares no handle types. The
  C++ classes `Db`, `Tx`, `PutStream`, `GetStream`, and
  `ScanStream` consist entirely of a `shared_ptr<DbInner>` plus
  (for `Tx` and the streams) a `unique_ptr` to a state struct —
  `TxState`, `PutStreamState`, `GetStreamState`,
  `ScanStreamState`, all forward-declared in the header — so no
  part of them can be declared before `DbInner` and the state
  structs exist, and a placeholder handle would invent semantics
  later phases would have to break. The handles land with the
  modules that define that state: `Db` in `JomoDB/Open.lean`
  (Phase 9 — over `openDatabase` there, since `Db.lean`
  cannot import the open procedures that import it), `Tx` in
  `JomoDB/Tx.lean` (Phase 6), the stream classes in
  `JomoDB/Stream.lean` (Phase 8).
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
- File (`JomoDB/File.lean`): the C++ class is RAII — the
  destructor closes the descriptor. Lean has no destructor, so
  `close` is explicit (and idempotent, as in the C++); a
  descriptor never closed explicitly is released by the OS at
  process exit, and the Db close protocol closes its files
  explicitly, as do the tests. `read_at` fills a caller-owned
  span; the port's `readAt` returns the bytes as an owned
  `ByteArray` of exactly the requested size (the short-read
  failure is unchanged: `Error.io` with an empty `os_error`).
  The Darwin branch of the C++ `sync_fd` (`F_FULLFSYNC`, with an
  `::fsync` fallback) has no counterpart: the port targets
  Linux, where the shim calls `::fsync` / `::fdatasync`
  directly, exactly as the C++ does there. Everything else —
  the operation set, the loop-until-transferred positioned I/O
  with EINTR retries inside the shim, the 0644 creation mode,
  and errno preserved in `os_error` — is the C++'s.
- DiskManager (`JomoDB/DiskManager.lean`): a pure delegation,
  exactly as in the C++, and no deviation of its own — the
  `read_page` span/image difference is `File`'s, recorded above.
  Despite the TODO-impl.md wording, the C++ class does no page
  allocation and no file-growth management: allocation is
  `DbInner`'s (free-space map plus the meta page's
  `page_count`), and growth is implicit in positioned writes
  past EOF. The class owns the DB file and maps page ids to
  offsets (`id * kPageSize`); nothing else.
- BufferPool (`JomoDB/BufferPool.lean`): the C++ split of
  bookkeeping (`FrameMeta`) under the pool mutex from page
  images behind one `std::shared_mutex` latch per frame is kept
  exactly: the pool state is an `IO.Ref` behind a
  `Std.BaseMutex`, each frame is a `Std.BaseSharedMutex` plus an
  `IO.Ref` image, and a fetch that finds its page loading or
  evicting waits on a `Std.Condvar` and restarts its lookup, as
  the C++ `continue` does. No thread interleaving is modelled
  beyond what this structure expresses — the general
  concurrency representation is OD-I1 in TODO-impl.md, to be
  settled before Phase 6. There is no RAII, so
  `PageGuard.release` is explicit and idempotent (a released
  guard is inert, like a moved-from C++ guard); callers release
  guards where the C++ guard would go out of scope. Latch
  acquisition cannot throw the way `std::shared_lock` can, so
  the C++ try/catch pin-leak guards around `guard.acquire()`
  have no counterpart; the pin protocol itself is unchanged.
  As in the Page layer, a guard's `bytes` is an owned image
  copy and mutation goes through `setBytes`. The C++
  `assert`s (pin_count > 0 on unpin, frame_count >= 1 in the
  constructor) are not checked: `Nat` pin counts saturate at 0,
  and a zero-frame pool finds no victim and reports
  `BufferFull` on every miss. The WAL flush hook is a plain
  function value and is always invoked (DbInner injects a
  no-op until the log manager exists); the C++'s additional
  skip of an empty `std::function` has no counterpart. The
  Clock sweep, the pin/dirty rules, the recLSN transitions
  (`notePageRecord`, the `unpin` backstop, write-back), and
  the audit fixes F1/F3 are the C++'s, step for step;
  `BufferFull` remains pool exhaustion only.
- MetaPage (`JomoDB/MetaPage.lean`): a pure codec with no
  semantic deviation — the byte layout, the validation ladder
  (checksum, magic, format version, page size; every failure
  `Error::Corrupt`), the generation comparison with copy B
  winning a tie, and the both-invalid result are the C++'s
  exactly, cross-checked byte-for-byte against the compiled
  C++ codec. Two surface differences only: `encodeMetaPage`
  returns a fresh zero-filled image where the C++ overwrites
  its `out` image in place (the Page layer's representation,
  recorded above); and `MetaSelection`'s content field is
  spelled `metaPage`, because Lean reserves the word `meta`
  and cannot use the C++ field name. This layer is the codec
  and copy selection only — DbInner owns the copies'
  placement and the publish protocol (write the alternate
  copy with generation + 1, then fsync), as in the C++.
- FreeSpaceMap (`JomoDB/FreeSpaceMap.lean`): the C++ class is
  a mutex-guarded in-memory map; the port follows the buffer
  pool's representation — the state (entry array plus the
  Free / Quarantined accelerator sets, `Std.TreeSet` for the
  C++ `std::set`) sits in an `IO.Ref` behind a
  `Std.BaseMutex`, and every operation is a short locked IO
  action that does no I/O under the lock, exactly as in the
  C++. The entry computation (`computeTreePageEntry`), the
  claim/zeroing rules of `take_free` / `mark_free`, the growth
  and no-op rules of the setters, and the snapshot chunk
  splitting and completeness validation are the C++'s exactly.
  Two things are deferred, not deviated: `load_fsm_snapshot`,
  the one function in the C++ file that touches the log,
  needed `LogReader` / `LogRecord` and has now landed with
  them in `JomoDB/LogManager.lean` (see the LogManager entry
  below; the byte-to-enum validation it applies to wire
  entries is here as `FsmKind.ofByte?` / `FsmState.ofByte?`);
  and the open-time rebuild itself — the reachability walk
  that corrects a loaded snapshot — is `DbInner::rebuild_fsm`
  in the C++ and lands with DbInner (Phase 9); this module
  owns the `reset` / `install` it feeds, as in the C++.
- OverflowChain (`JomoDB/OverflowChain.lean`): the
  `OverflowChains` class is ported whole — the three write
  forms (whole, copy, streaming), the strict readers
  (`readChain`, `materialise`, `readBatch`), the descriptor
  comparison pair (`compare` / `firstDifference`, with the
  C++ span overload as `compareBytes`), the spill-batch codec
  and `freeChain` — with the batch-allocation /
  in-order-publication shape, the strictness rules and the
  free walk's bound rules exactly the C++'s. Four surface
  differences, all forced by what does not exist yet: (1) the
  C++ class holds a `DbInner&`; DbInner lands in Phase 9, so
  the operations take an `OverflowChains` value wrapping
  `ChainDb` — the slice of DbInner this layer consumes (pool,
  `allocatePages`, `notePageKind`, `markPageFree`,
  `pageCount`) as injected function values, on the buffer
  pool's WAL-hook pattern, which DbInner will supply from its
  own state. DbInner's `PageKind` / `PageState` vocabulary
  lands here with it, as this layer is its first consumer.
  (2) The `PageChangeSink&` parameter is represented by the
  one operation this module ever calls, `page_created`, as a
  function parameter `PageGuard → IO (Result Unit)`; the full
  sink lands with `JomoDB/PageDiff.lean` (the next Phase 3
  task), whose callers will pass that field. (3) The C++
  `PageId* head_out` out-parameters become the `headOut`
  field of the returned `ChainWriteResult`: set as soon as
  allocation lands, `none` when allocation itself fails —
  the same information at the same points. (4) The file-local
  `DescriptorCursor`'s RAII guard release is an explicit
  `close`, funnelled through a `withCursor` scope helper so
  every exit closes it. One deferral, not a deviation: the
  incremental stream writer / reader of design-mvcc/08 (the
  C++ `ChainWriter` / `ChainReader` at the end of
  overflow_chain.cpp) are the streaming API's machinery and
  land in Phase 8 with `JomoDB/Stream.lean`; the streamed
  chain *format* they produce (flags bit 1, cumulative
  totals) is already honoured here by `readChain` and
  `freeChain`, exactly as in the C++.
- PageDiff (`JomoDB/PageDiff.lean`): the diff writer
  (`diffPageSpans`) and the sink interface are the C++'s
  exactly — the stamp normalisation, the 16-byte coalescing
  gap, the whole-page collapse bound, and the four sink
  callbacks with their WAL treatment are unchanged. Three
  placement/surface notes, no semantic deviation: (1)
  `LogSpan` is defined in `src/wal/log_record.hpp` in the
  C++, but lands here because the diff is its first
  consumer; `JomoDB/LogRecord.lean` (Phase 4) uses the
  same type (the `PageKind` / `PageState` precedent in
  OverflowChain). (2) The splice that applies spans is
  recovery.cpp's file-local `splice_spans` in the C++; it
  lands here as `spliceSpans`, taking the span list
  directly rather than a whole `LogRecord`, because it is
  the diff mechanism's other half — recovery (Phase 5)
  passes its records' spans. Its rules are unchanged:
  offsets address the image the splice starts from,
  overlapping or page-overrunning spans are `Corrupt`, and
  a result that is not exactly one page is `Corrupt`, for
  equal-length and length-changing spans alike. (3) The
  C++ abstract class `PageChangeSink` becomes a structure
  of function fields (the buffer pool's WAL-hook pattern);
  the virtual default of `page_rewrite` — refuse with
  `Error::Corrupt` — becomes the field's default value, so
  a sink serving no batch-copy path omits the field, as a
  C++ subclass omits the override. The reconciliation with
  OverflowChain needed no change there: the sink's
  `pageCreated` field has exactly the
  `PageGuard → IO (Result Unit)` type its chain writers
  already take, and callers pass the field.
- Tree (`JomoDB/Tree.lean`): the B-link tree is ported whole
  — descent with right-link following, leaf/internal insert
  with split propagation (multi-page split chains and root
  growth through the injected root swap), the version-group
  writer primitives (insert / rewrite / tombstone / erase /
  clear-deleter over in-leaf segments and spill batches),
  empty-leaf unlink, and the chain-walking range scan with
  latch coupling. The C++ has no merge or redistribution:
  emptied leaves are unlinked, shrunken internal pages stay.
  Placement/surface notes, no semantic deviation: (1) The
  `DbInner` services the tree uses are injected as the
  `TreeDb` structure (the `ChainDb` pattern of
  OverflowChain): allocation, the root page ID and its
  compare-and-swap, page quarantine notes, the closed flag,
  and the operation-ticket RAII as a scope combinator
  (`withOpTicket`); DbInner itself lands in Phase 9 and
  supplies the real record. Because `withOpTicket`
  quantifies over `Type`, `TreeDb`/`Tree` live in `Type 1`;
  nothing returns a `Tree` from `IO`, and Phase 9's DbInner
  will hold it accordingly. (2) Page mutation follows the
  port's pure-image threading: a guard's new image is
  computed with the `TreePage` pure functions and installed
  with `setBytes` before any point where the C++ re-reads
  the page, hands the guard on, or reports to the sink;
  guards are released explicitly exactly where the C++
  destroys, resets, or moves-from them, and the split
  functions consume their guard argument like the C++
  by-value parameters. (3) The C++ file-local
  `OwnedDescriptor` is the identity here (`KeyDescriptor`
  is already an owned value); `BatchTransform`'s `bool&`
  out-parameter becomes the returned pair's second
  component; the scan visitors are `IO` functions and scan
  keys are `ByteArray`s. (4) `Tree::Entry` is the public
  API's `Entry` (identical shape). (5) Two C++ identifiers
  collide with Lean keywords: `HeadState`'s `exists` field
  is spelled `«exists»`, and range-end locals named `end`
  are spelled `stop`. (6) The fit computations in
  `rewriteHere` and in `eraseVersion`'s promotion path
  subtract in `Int` behind a `0 ≤` guard where the C++
  relies on `size_t` wraparound never being observed on
  well-formed pages; the outcomes agree on every page the
  format admits. No Phase-6 entanglement: `tree.cpp` never
  consults the status table or visibility — the writer
  primitives trust the caller's head-state derivation, and
  `put`/`erase` implement the latest-state view directly
  from the creator/deleter fields, exactly as the C++ does.
- LogRecord (`JomoDB/LogRecord.lean`): the codec is
  byte-identical to the C++ — cross-checked against the
  compiled C++ codec for one record of every type (the two
  4 KiB page-image forms included) — and the decoder's
  structural-defect ladder is the C++'s step for step: short
  span, impossible length, CRC mismatch, unknown type, body
  fields running past the record end, the span rules in
  before-image coordinates (ascending, non-overlapping,
  before-ranges inside the page; after lengths unchecked in
  those coordinates), the ATT status range, the FsmSnapshot
  chunk consistency rules, the count-versus-remaining bounds
  (25 / 16 / 6 bytes per entry), and exact body consumption.
  Every defect is `Error::Corrupt` with an empty `os_error`,
  as in the C++. The C++'s one flat `LogRecord` struct
  becomes the same flat structure: all body fields coexist
  and the encoder reads only its type's fields, as the C++
  switch does; the internal parse runs in `Option` because
  every failure is the same defect. Two placement notes, no
  semantic deviation: (1) `LogSpan` is shared from
  `JomoDB/PageDiff.lean`, where it landed with its first
  consumer (recorded there), and `kFsmSnapshotEntrySize`
  stays in `JomoDB/FreeSpaceMap.lean`, which defined it
  first. (2) The log's read side is not codec-level:
  `LogReader`, its `Scanner`, and `read_record_at` live in
  `src/wal/log_manager.hpp/.cpp` (segment enumeration and
  positioned reads over segment files), so they land with
  `JomoDB/LogManager.lean`, the next Phase 4 task; the
  scanner's stepping is `decodeLogRecord` at successive
  `totalLength` offsets. `load_fsm_snapshot` — deferred in
  the FreeSpaceMap entry above — consumes that scanner and
  lands with the log manager as well.
- LogManager (`JomoDB/LogManager.lean`): the segment scheme,
  LSN arithmetic, append/flush/truncation rules and reader
  validation are the C++'s exactly: records never straddle
  segments (zero padding consumes LSNs), a record larger than
  a segment is `InvalidArgument` and does not poison, the
  first write/sync failure poisons with a sticky error whose
  stored form carries the error code only (the C++
  `poison_locked` drops the `os_error`; the constructor, by
  contrast, latches the full `ErrorState` it met, as in the
  C++), truncation unlinks whole segments below
  min(bound, flushed) and never the current segment, and the
  reader requires a contiguous segment run with every
  non-final segment exactly full. The concurrency structure
  is preserved, not simplified: the state sits in an `IO.Ref`
  behind a `Std.BaseMutex` (append mutex), flushers and
  truncators serialise on a second `Std.BaseMutex` taken
  first (the C++ lock order), waits are
  `Std.Condvar.waitUntil` on the append mutex, and the claim
  discipline — at most one out-of-buffer write in flight,
  performed with the append mutex released and reacquired
  around the file write, `writtenLsn` advanced by max so the
  watermark invariant holds at every instant — is step for
  step the C++'s. Three surface notes: (1) directory
  enumeration, existence checks and unlink use Lean core's
  filesystem operations (`readDir`, `pathExists`,
  `IO.FS.removeFile`) where the C++ uses `std::filesystem` —
  neither goes through the POSIX shim, and a remove failure's
  errno is recovered from the `IO.Error` where the runtime
  exposes one; directory durability uses the shim's
  `syncParentDir`, as in `File`. (2) The `Scanner` cursor
  state sits in an `IO.Ref`, so `scannerFrom` is an IO action
  where the C++ returns a plain value; the reader's segment
  file cache is likewise an `IO.Ref` hash map, unsynchronised
  exactly like the C++'s mutable map (recovery opens its
  reader on a quiescent log). The cache's descriptors are
  closed by an explicit `LogReader.close` — the C++
  destructor's closes, which the port originally omitted,
  leaking one descriptor per cached segment per reader for
  the process's life (hundreds across an open-heavy suite
  run); `DbInner.openExisting` closes its reader once
  recovery has run, and the tests close theirs. (3) `load_fsm_snapshot` lands
  in this module rather than in `FreeSpaceMap.lean`: it is a
  driver over the log scanner, both Lean module headers
  recorded it as landing with the log manager, and placing it
  here keeps the storage layer from importing the WAL layer
  (the C++ has the same cross-layer reach —
  `free_space_map.cpp` includes `wal/log_manager.hpp` "for
  the loader only" — but Lean has no forward declarations to
  soften it). Its semantics are the C++'s unchanged: `none`
  on any shortfall, the chunk set collected until the final
  chunk or the first non-chunk record, wire kind/state bytes
  validated through `FsmKind.ofByte?` / `FsmState.ofByte?`,
  and coverage beyond the meta page's `page_count` rejected.
- Checkpoint (`JomoDB/Checkpoint.lean`): a step-for-step port
  of `run_checkpoint` — sharp pre-flush, Begin + flush, ATT/DPT
  snapshot, snapshot-page flush + DB sync, FsmSnapshot chunks,
  End + flush, FPI note, step 5 meta publish, step 6
  truncation, with the fuzzy-only stop-flag polls at exactly
  the C++'s points (after Begin, after the snapshot, after
  the page flush, before each chunk, and as the last poll
  before the End append). Three surface notes, no semantic
  deviation: (1) The C++ runs over `DbInner&`; the port runs
  over a `CheckpointDb`, the DbInner slice in the
  injected-interface style of `ChainDb` / `TreeDb` — the
  landed subsystems (pool, disk, log, FSM, text log) are
  carried as values, and DbInner's own operations (the
  ATT-maintaining appends, `att_snapshot`, root / page-count
  reads, the scheduler stop flag, `note_checkpoint_end`, and
  `publish_checkpoint_meta` — whose publish-to-the-other-copy,
  next-generation, fsync-before-return mechanics stay inside
  it, as they stay inside DbInner's `write_meta_locked` in
  the C++) are injected as functions for the Phase 9 assembly
  to supply. The ATT snapshot is the injected
  `attSnapshot : IO (Array AttEntry)` returning the log
  codec's entry type, exactly `DbInner::att_snapshot`'s
  contract. (2) The step sequence runs in
  `ExceptT ErrorState IO`, with `runCheckpoint` as the one
  boundary that logs a failure once at ERROR — the C++
  `fail` lambda's home; no step catches an error, so a run
  aborts at the failing step and leaves exactly what the C++
  leaves (a durable Begin and any FsmSnapshot chunks stand,
  the previous meta page and the untruncated log stay in
  place). (3) The done line's `duration_ms` is an
  `IO.monoMsNow` difference where the C++ reads
  `std::chrono::steady_clock`; the text log lines are
  otherwise byte-identical in content.
- Recovery (`JomoDB/Recovery.lean`): a step-for-step port of
  `analyze_log` / `find_last_end_checkpoint` / `run_recovery`
  — the seeded analysis scan with the 04 section 4.2 restart
  rule, the clean-shutdown fast path substantiated by the one
  direct positioned read (`readRecordAt`) plus the stream-size
  equality, redo under the pageLSN test, the anchor-replay
  reconstruction of loser key effects, the descending
  undoNextLSN chain walk with the CLR sink, the backstop
  sweep, loser chain reclamation, and the recovery-end
  checkpoint. The 2026-12-04 fuzz fix is mirrored as written
  in recovery.cpp: version groups of a historical leaf image
  are matched by descriptor identity (the `GroupId` triple —
  total length, chain head, stored bytes) in `leafChainsOf`,
  and a full key is materialised only for a group the loser
  record under reconstruction actually changed. Surface notes,
  no semantic deviation: (1) The C++ runs over `DbInner&`; the
  port runs over a `RecoveryDb` — the tree layer's `TreeDb`
  slice carried as a value (the pool and the chain layer are
  reached through it, as the C++ reaches `inner.pool` and
  constructs `Tree(inner)` / `OverflowChains(inner)`), with
  DbInner's own operations (`append_log_record`,
  `last_checkpoint_end_lsn`, `note_tree_page`,
  `take_checkpoint`) injected as functions for the Phase 9
  assembly to supply. (2) The ATT/DPT are `Std.TreeMap`s
  threaded as values where the C++ mutates `LogAnalysis` in
  place. (3) The reconstruction keeps a page's groups as
  (identity, cells) pairs in slot order where the C++ keeps
  them in a `std::map` ordered by the descriptor triple;
  matching is by identity equality either way, and the order
  across groups within one record is immaterial — the changes
  are to distinct keys and the walk applies each record's
  changes in reverse list order. (4) The chain walk's
  `std::priority_queue` of (LSN, tx) pairs is an array with
  linear max-extraction; the pop order is the C++'s
  (descending LSN, larger transaction ID on ties), including
  the stale-entry skip. (5) The undo sink's `last_lsn`
  reference is an `IO.Ref` created per record (chain walk) or
  per application (backstop sweep) from the walk's chain
  bookkeeping and read back into it afterwards; the sink is a
  `PageChangeSink` value plus a state reference carrying the
  C++ sink's two public out-flags (`wrote_clr`,
  `split_happened`).
- Concurrency representation (OD-I1 in TODO-impl.md, resolved
  with the TxState task, before Phase 6): the approach the
  port has used since Phase 2, following the original JomoDB
  port. Subsystem state is explicit structures threaded
  through IO operations (in an `IO.Ref` where the C++ object
  is shared and mutable); where the C++ synchronises, the port
  uses the real `Std.BaseMutex` / `Std.Condvar` structure, not
  a sequential stand-in — the buffer pool's per-frame latches
  and load/evict waits, the log manager's append/flush mutex
  pair and claim discipline, and the FSM's locked map are the
  C++'s structure, step for step. Page images are pure values
  throughout. Operations an owner performs for a subsystem
  (DbInner's, above all) are injected function values — the
  WAL flush hook, `ChainDb`, `TreeDb`, `CheckpointDb`,
  `RecoveryDb` — supplied by the Phase 9 assembly. No thread
  interleaving is modelled beyond what this structure
  expresses; the remaining concurrency semantics (lock waits,
  deadlock cycles) are modelled explicitly by the components
  that own them (the lock manager, Phase 6).
- TxState (`JomoDB/TxState.lean`): the state struct and its
  pure transitions; the procedures of tx.cpp land in
  `JomoDB/Tx.lean`. Surface notes, no semantic deviation:
  (1) The C++ `DbInner* db` back-pointer is omitted — it is
  wiring, and the Tx handle and every operation receive the
  DbInner slices they need, as with the `DbInner&` members of
  the classes ported earlier. (2) The two `std::atomic<bool>`
  terminal-transition flags and the `std::atomic` update
  record counter are plain fields: the claim is the pure
  transition `claimAbort` (a second caller gets `none` and
  waits — the spin on `terminalDone` is part of the abort
  procedure in Tx.lean), and the counter is incremented at
  the capture sink's append site in Tx.lean. (3) Three types
  the header includes land here with their first consumer
  (the `LogSpan` / `PageKind` precedent): `MemoryCharge`,
  the RAII charge handle of `src/tx/memory_budget.hpp`, as
  its data carrier — byte count plus whether a budget stands
  behind it, which is all `bytes()` / `active()` observe;
  `MemoryBudget` itself and the counter effects land in
  `JomoDB/Spill.lean`, and charge/discharge sites reach the
  budget through the DbInner slices, with `heldChargeBytes`
  naming the total a staged-set clear releases. Likewise
  `SpillReference` and the `SpillFile` state land here; the
  spill file's operations land in `JomoDB/Spill.lean`.
  (4) The one-stream slot's `void* owner` becomes a
  `StreamOwner` identity token, minted one per stream state
  and stored in both the state and the slot, so the C++'s
  pointer-identity comparison (release only by the holding
  stream) is preserved; the dereference at the terminal
  transitions is over the concrete stream states and lands
  with them in Phase 8. (5) The overlay lookup is split at
  the IO boundary: `findLatestStagedResident` is the pure
  core (resident keys compare directly, as in the C++);
  spilled keys compare only through the spill file, so the
  full `find_latest_staged` is the transaction layer's IO
  form in Tx.lean, and the pure core skips — never matches —
  a spilled entry. `discardStaged` likewise hands a retired
  spill file back to its caller to unlink, where the C++
  closes it inline.
- VersionStore (`JomoDB/VersionStore.lean`): the visibility
  walk and the four snapshot reads, step for step. Surface
  notes, no semantic deviation: (1) The status table is
  DbInner's, not this module's — the C++ class only asks it.
  `TxStatus` (db_inner.hpp's struct) lands here with its
  first consumer (the `LogSpan` / `PageKind` precedent), and
  `VersionStoreDb.statusOf` is asked fresh at each version
  the walk tests, as the C++ locks the table per
  `status_of` call — the walk never works from a snapshot
  of the table. The commit-sequence counter, the vacuum
  horizon (`oldest_active_snapshot`) and the outcome-drop
  cleanup of 01 section 4.3 rule 3 are DbInner's too and
  land with it in Phase 9; the FreeSpaceMap's restated
  `FsmTxResolution` is its own storage-layer copy and is
  unaffected. (2) The C++ template `walk_segment` over
  `Tree::VersionInfo` / `VersionRecord` becomes one walk
  over a `VersionView` projection (creator, deleter, value
  representation); its `representation_of` is exactly that
  projection. (3) `Tree tree(inner_)`, built per call in the
  C++, is `Tree.new` over the injected `treeDb`; the batch
  walk's `page_count` bound is reached through the chain
  slice (`treeDb.chainDb.pageCount`), the same DbInner
  value the C++ reads as `inner_.page_count()`, and the
  operation ticket is the tree slice's `withOpTicket`.
  (4) `scan_first_visible`'s `end` parameter is spelled
  `finish` — `end` is a Lean keyword; the Tree's scan uses
  the same spelling.
- Spill (`JomoDB/Spill.lean`): the memory budget's counter
  effects and the spill file's operations; the per-transaction
  data (the `MemoryCharge` carriers, `SpillReference`, the
  `SpillFile` state) stays in `TxState.lean`, where it landed
  with its first consumer. Surface notes, no semantic
  deviation: (1) The C++ `MemoryCharge` is an RAII handle whose
  destructor discharges it; Lean has no destructor, so
  discharge is the explicit `MemoryBudget.discharge` the
  owning site calls on the carrier — the same explicit-close
  convention as `File`. The budget itself is an `IO.Ref` total
  behind a `Std.BaseMutex`, the port's rendering of the C++
  class's mutex and counter. (2) The spill operations thread
  the `SpillFile` state by value: an append returns the state
  with its append point advanced, where the C++ mutates the
  object in place; the out-span reads (`read_key_at` /
  `read_value_at`) return the bytes read. (3) The C++
  `std::string_view` key arguments are `ByteArray`, as
  everywhere in this port (keys are byte strings; see the Api
  entry). (4) `unlink_and_close`'s `::unlink` is
  `IO.FS.removeFile`, with the C++'s ENOENT-is-success rule
  rendered as: a removal failure whose file is gone afterwards
  is success, any other is `Error.io` with the OS error where
  the runtime exposes one. The open-time cleanup's
  `std::filesystem` walk is `System.FilePath.readDir`, and its
  regular-file test is the path metadata's file type. (5)
  `cleanupSpillFiles` takes the text log as an `Option` where
  the C++ takes a nullable pointer; a directory that cannot be
  listed ends the scan silently, as the C++'s error-code
  iterator does.
- LockManager (`JomoDB/LockManager.lean`): a step-for-step port
  of the striped waiting-lock table and the 02 deadlock
  machinery; the protocol, grant rule, victim criteria, and
  event texts are the C++'s. Surface notes, no semantic
  deviation: (1) The C++ `Waiter` is a shared_ptr whose
  identity is its pointer; the port's `LockWaiter` is a
  reference object whose identity is an `id` token from a
  manager counter (guarded by its own mutex, since waiters
  are created outside any stripe), its flags live in an
  `IO.Ref` all parties mutate under the stripe mutex, and it
  carries its own `Std.Condvar` — the three-party sharing
  (waiting thread, grant pass, detector) is the C++'s. Each
  stripe's entry map likewise sits in an `IO.Ref` behind the
  stripe's `Std.BaseMutex`, accessed exactly where the C++
  holds that mutex; the C++ atomics (`interrupted_`, the
  timeout, the check enable) are `IO.Ref`s read and written
  at the same points. (2) The C++ `cv.wait_until(deadline)`
  has no counterpart in Lean's condvar API, so a blocking
  acquire with a deadline spawns a detached timer task that
  notifies the waiter's condvar when the deadline passes;
  the wait loop re-checks the deadline against
  `IO.monoMsNow` on every wakeup (the port's rendering of
  `steady_clock`), so the observable timeout behaviour is
  the C++'s. The timer polls in 50 ms chunks and retires
  as soon as the wait resolves (a flag set, or the
  manager-wide interrupt) instead of sleeping the whole
  budget: Lean's exit path waits for every outstanding
  task, so an uncancelled timer would hold the process
  open after `main` returned — the mechanism behind the
  full test suite's exit hang (see the Scheduler note). (3) The Update-count provider is a
  `TxId → IO UInt64` where the C++ takes a plain
  `std::function<std::uint64_t(TxId)>`: the registry it
  reads lives behind the port's IO state, and an unset
  provider counts 0, as in the C++. The event sink is
  likewise a `String → IO Unit`, called with no
  lock-manager mutex held, as in the C++. (4) The detector
  only flags the victim's waiter, exactly as in the C++
  (02 section 5.2): the victim's own thread observes the
  flag on its way out of `acquire` and runs the abort —
  that procedure is the transaction layer's (Phase 6, Tx),
  not this module's. The periodic sweep's invocation is
  the scheduler's (Phase 7); this module ports the sweep
  itself (`detectDeadlocks`) and the on-wait targeted
  check.

### Tx (src/core/tx.cpp) — `JomoDB/Tx.lean`

`Db::begin`, the `Tx` operations (put/get/delete_/
scan_range), commit, rollback, the internal abort procedure
with its write-set undo, and the CaptureSink in both modes.
DbInner-owned operations are injected as the `TxDb`
structure (the status table's accessors, the record-append
funnel, the WAL flush, publication, the registry), following
the established pattern; the tree is reached through
`TreeDb` and chains through `ChainDb`, exactly as in C++.

Deviations and notes:

- The transaction state lives in an `IO.Ref TxState`
  (TxState.lean's pure value), not in fields of the handle;
  the handle carries the `TxDb` slice, the state ref, and
  the claim mutex. The capture sink reaches its write-set
  entry by index and updates it through the ref (the C++
  holds a `WriteEntry&`); the sink's out-flags
  (wrote_clr/split_happened) live in a small `IO.Ref` beside
  it.
- `Tx.begin` returns the transaction's `Type` parts
  (`BeginParts`: the state ref and the claim mutex) and
  `Tx.ofParts` assembles the handle purely: the handle lives
  in `Type 1` (its `TxDb` embeds `TreeDb`, whose ticket
  scope quantifies over `Type`), and an `IO` action in this
  toolchain returns only `Type` payloads. The C++ returns
  the `Tx` directly.
- The terminal-transition claim is a critical section on
  the handle's `Std.BaseMutex` (the C++ uses the state
  mutex); a claim loser waits for the winner's terminal
  transition by polling `terminalDone` at 1 ms (the C++
  waits on the state's condition variable).
- `finishEntry`'s BufferFull retry keeps the C++'s 10 s
  budget and exit conditions, but the backoff runs at
  `IO.sleep`'s millisecond granularity (1 ms doubling to
  2 ms) instead of 100 µs doubling to 2 ms.
- The transient operation-copy charges (07 section 2) are
  charged and discharged within the call that materialises
  the copy (the C++ holds them in an RAII guard until the
  value leaves the library): the budget counter after the
  call is identical; no cross-call hold is observable.
- `clearStagedCharges` discharges each staged entry's
  charges individually (the C++ resets the RAII guards);
  the counter effect is the same.
- Stream handling is the Phase 8 surface: put/delete_
  consult `checkStreamExclusion` exactly as tx.cpp does,
  commit applies the open-stream rules (an open PutStream
  aborts, an open read stream is closed implicitly), and
  `discardOpenStream` takes the slot only — dereferencing
  and closing the concrete stream state lands with
  StreamState in Phase 8, as recorded in TxState.lean.

- Scheduler (`JomoDB/Scheduler.lean`): a step-for-step port
  of the generic trigger/backoff loop of 00 section 6; the
  framework knows nothing about checkpoints or wait-for
  graphs, exactly as in the C++ — DbInner (Phase 9) builds
  the three built-in registrations (checkpoint: interval
  plus the WAL-bytes workload predicate, priority 1,
  WAL-dependent, its body wrapping `runCheckpoint`;
  vacuum: priority 0, WAL-dependent; deadlock sweep:
  interval only, priority 2, not WAL-dependent, its body
  wrapping `LockManager.detectDeadlocks`) and the vacuum
  task replaces its placeholder registration by name when
  it lands. Surface notes, no semantic deviation:
  (1) The C++ guards all state with one `std::mutex` +
  `std::condition_variable`; the port keeps the state in
  an `IO.Ref` behind a `Std.BaseMutex` with a
  `Std.Condvar`, per OD-I1, and the C++ `std::atomic<bool>`
  stop flag is a separate `IO.Ref Bool` so task bodies
  poll it without the mutex, as they do in the C++.
  (2) Times are Nat milliseconds from `IO.monoMsNow` (the
  port's `steady_clock`) and intervals are Nat
  milliseconds; the "no gate" sentinel is 0, the C++'s
  default `time_point` epoch. (3) Lean's condvar has no
  timed wait, so the loop's `cv_.wait_until(deadline)`
  is rendered by a detached timer task that calls
  `notify` when the deadline passes (the LockManager
  pattern); every wakeup re-evaluates from scratch, so
  the extra wakeups are harmless by construction, as in
  the C++. The timer polls in 50 ms chunks and retires
  early — when the scheduler stops, or when a newer
  idle wait's timer supersedes it (a `timerGen` claim in
  the scheduler state) — rather than sleeping until its
  deadline: Lean's exit path waits for every outstanding
  task, and a backed-off checkpoint deadline can be an
  hour out, so the original one-long-sleep timer left
  the full test suite's process hanging at exit, its
  checks all printed, until the longest timer fired.
  (4) The thread is an `IO.asTask` handle
  (dedicated priority) joined by `stop` via `IO.wait`,
  where the C++ has a `std::thread` it moves out and
  joins; `threadRunning` therefore returns `IO Bool`.
  (5) `TaskSpec.workloadDue` and the WAL-poison check are
  `IO Bool` and `TaskSpec.run` is a
  `TaskTrigger → IO (Result TaskOutcome)` where the C++
  takes plain `std::function`s: the predicates read
  counters behind the port's IO state (the LockManager
  provider precedent). The C++ `catch (...)` guards carry
  over as exception handlers at the same points — a
  throwing body becomes a failed run with
  `ErrorState{Error::Io}` plus the "threw an exception"
  ERROR line, and a throwing predicate reads as not due.
  (6) The C++ destructor stops and joins the thread; the
  port has no destructor, so DbInner calls `stop`
  explicitly at shutdown (the TextLog `close` convention).

- Vacuum (`JomoDB/Vacuum.lean`): a step-for-step port of
  the bounded round of 05 sections 4–6 — phase 0 evaluation
  and overflow refresh, Empty leaves first, garbage leaves
  by aggregate garbage, the discovery sweep, and the
  round-end outcome drop gated on a complete pass with no
  aborted trace left in a retained batch; whole-batch
  release from the old end, severing by PageRewrite,
  promotion with its copy batch, and the operation-epoch
  quarantine with the aborted-outcome drop deferred to a
  released batch's release point. Surface notes, no
  semantic deviation: (1) The C++ runs over `DbInner&`;
  the port runs over a `VacuumDb` slice in the RecoveryDb
  style — the tree slice, FSM, config, text log and
  scheduler are carried as values, and DbInner's own
  operations (the log append, `status_of`, the horizon,
  the aborted set, the outcome drop and its deferral, the
  quarantine release, the delete counters) are injected
  functions for the Phase 9 assembly to supply. (2) The
  C++ `Round` struct is a mutable local; the port keeps
  it in an `IO.Ref` the phases and helpers spend from,
  with the steady-clock deadline read as Nat milliseconds
  from `IO.monoMsNow` (the Scheduler precedent). (3)
  `judge_version` / `walk_leaf` are IO actions because
  status resolution is IO in the port (the VersionStore
  precedent); the rule transcription is otherwise literal,
  and deliberately kept in step with
  `computeTreePageEntry`'s, as in the C++. (4) The
  round-start aborted set (C++ `std::unordered_set`) is an
  `Array TxId` used for membership only, and the phase-0
  aggregate map (C++ `std::map`) is an array of pairs used
  for lookup only. (5) `VacuumSink` does not override
  `page_rewrite` in the C++, so the port's sink omits the
  field and the `PageChangeSink` refusing default stands,
  as recorded there.

- Stream (`JomoDB/Stream.lean`): the streaming write path
  of 08 — `ChainWriter` (deferred here from the overflow
  task), `PutStreamState`, `Tx.streamPut`, and the
  `PutStream` handle's `write` / `finish` / `bytesWritten` /
  `destroy`. Surface notes, no semantic deviation: (1) The
  C++ keeps the state behind the slot's owner pointer
  (`StreamSlot.owner` as `void*`); the port mints a UInt64
  owner token per open from a module-level counter, and the
  state lives in the handle's `IO.Ref`. Stream liveness —
  the C++'s dereference of that pointer after
  `discard_open_stream` — is the three-part check the
  methods already assume: the state's own open flag, the
  slot still naming the token, the transaction active.
  Discarding (abort, commit's put-stream refusal) needs no
  change in Tx.lean: it empties the slot and aborts, and the
  handle's next call observes the dead stream and reports
  TxNotActive, never touching freed state. (2) The C++
  file-local helpers of tx.cpp serve both the Tx methods
  and the stream methods (one translation unit); the port
  splits them across two modules, so ten helpers were
  de-privatized in Tx.lean (visibility only, no behaviour
  change): the usable check, lock acquisition and its error
  mapping, the spill-file pair, the staged lookup, and the
  capture-sink / put-application pair the finish path
  reuses. `CaptureSinkState` stays private; the stream
  module binds it opaquely. (3) The C++'s scratch
  `sink_entry` — a write-set entry the sink's index-based
  `modify_entry` needs in hand before the streamed entry
  exists — has no counterpart: the port's `modifyEntry`
  bounds-checks, so the sink is built against the
  one-past-end index and never stores; the records still
  chain through the state's `lastLsn`, as the C++'s do
  through the scratch entry's. The deferred staged entry
  finish creates is appended by `stageStreamed` at its real
  index, mirroring where the C++'s finish writes the
  scratch entry's contents. (4) The staged-entry deferral
  at finish is contagion alone, as in the C++: a stream
  never stages its key to the spill file on its own behalf,
  only a deferred predecessor's spilled key carries the
  streamed entry's key with it. Chain-resident staged
  entries carry no payload charge, and the finish path
  discharges the staged entry's payload charge after a
  non-deferred application, as the C++'s finish does; the
  fixed stream-state charge taken at open is released by
  `destroy` and by the open's own failure paths, the C++
  close()/destructor placement.
  (5) `ChainWriter` takes the page-publication callback
  (`pageCreated`) as a function value, the OverflowChains
  precedent; it is the only sink operation the writer
  calls, so no sink type is named in its state.
  (6) The read paths land in the same module:
  `ChainReader` (deferred here from the overflow task,
  beside the `ChainWriter`), `GetStreamState` /
  `ScanStreamState`, the `GetStream` / `ScanStream`
  handles, and `Tx.streamGet` / `Tx.streamScanRange`.
  `GetStream.read` and the scan stream's `read_key` /
  `read_value` take a byte count and return a fresh
  `ByteArray` whose size is the count the C++ returns
  (the C++ fills a caller-owned span); the get stream's
  transient-copy charge is on the requested size, as in
  the C++. `GetStream.size` consults nothing but the
  state — no liveness check — as in the C++.
  (7) The scan stream's operation ticket: the C++ ticket
  is an RAII object held from open to close, and the
  scope combinator `TreeDb.withOpTicket` cannot express a
  hold across calls, so `TreeDb` gains the raw begin/end
  pair (`beginOpTicket` / `endOpTicket`) beside it and the
  scan state holds the ticket's number. The C++ also
  returns the ticket inside `discard_open_stream`, through
  the slot's owner pointer; the port's discard takes the
  slot only (see (1)), so the port returns the ticket at
  `close` / `destroy` and on the first stream call that
  observes the discard — the ticket's epoch protection
  therefore extends, never shrinks, relative to the C++.
  (8) Three more Tx.lean helpers were de-privatized for
  the read paths (visibility only, as in (2)): the
  spill-file accessor, the staged-key materialisation,
  and the latest-unapplied-indices computation the frozen
  overlay is built from.

- DbInner (`JomoDB/Db.lean`): the composition root —
  subsystem handles, the per-group mutexes, the compound
  state (meta page + current-copy marker, the ATT, the
  status table with its commit sequence and the aborted-drop
  deferrals, the registry, the in-flight op tickets, the
  quarantine map, the termination flags) in one `IO.Ref`
  behind those mutexes, and the C++ atomics as separate
  `IO.Ref`s (`IO.Ref.modifyGet` plays `fetch_add`). It owns
  the page allocator, root management, meta publishing, the
  append funnel with its scheduler workload notification,
  the FSM rebuild/correction walk, the checkpoint entry
  points, the close/shutdown protocols, and the scheduler's
  three built-in task registrations. Deviations:
  (1) The C++ statics `create` / `open_existing` and their
  file-local helpers (`write_fresh_database`,
  `check_options`, `defaults_loaded`, the section 6.5
  ladder) live in `Open.lean` (the next task), not here,
  though the C++ keeps them in db_inner.cpp; `DbInner.new`
  is the constructor-side assembly both paths call once the
  meta content, log start and TxId seed are known.
  (2) There is no destructor: `close` is explicit, and a
  successful `shutdown` sets the close-attempted flag so a
  later `close` is the no-op the C++ gets from its
  destructor's idempotence.
  (3) The registry is an array of (TxId, state ref) pairs
  rather than the C++'s set of `TxState*`: the port's
  registration signature (fixed by the Tx task) passes the
  ID with the state, and IDs are unique.
  (4) The abort pass (`forceRollbackAll`, and shutdown's
  step 1b) assembles `Tx` handles over the registered state
  refs with a FRESH claim mutex per pass, because the
  registry stores no handle. The claim flag itself lives in
  the state, so exactly-once still holds among callers
  sharing one handle; the residual difference is the
  get/set window between two claimers holding DIFFERENT
  mutexes over the same state — the C++'s per-state atomic
  exchange has no such window. (In practice the pass runs
  under the close mutex, and a user thread aborting the
  same transaction concurrently is the only second claimer.)
  (5) `fsmResolverFor` snapshots the status table once per
  `noteTreePage` / `rebuildFsm` call and resolves against
  the snapshot; the C++ locks and reads the live table on
  every `status_of` call inside one entry computation. The
  figures are hints either way (the free list is untouched
  by the resolver, and vacuum re-judges collectability
  fresh), so a snapshot can only shift which outcome a
  racing publication is seen by — never a page's fate.
  (6) The root latch is a plain `Std.BaseMutex`; the C++
  uses a `std::shared_mutex` whose shared side the tree
  layer's read paths take. Exclusion semantics are the
  C++'s; read/read concurrency under the latch is not
  reproduced.
  (7) The meta state field is spelled `metaPage`: Lean
  reserves `meta` (the same reason MetaPage.lean's
  selection record uses that spelling).
  (8) The five DbInner slices (`ChainDb`, `TreeDb`,
  `CheckpointDb`, `RecoveryDb`, `TxDb`, `VacuumDb`) are
  pure on-demand builders over the instance rather than
  stored members: the records live in `Type 1` (a
  `TreeDb.withOpTicket` quantifies over `Type`) while
  `DbInner` is a `Type` structure of `IO` handles, the
  same constraint that split `Tx.begin` (see the Tx
  entry). Each call assembles a fresh record of the same
  field values; the C++ constructs its facades the same
  way at each use site (`OverflowChains(inner)`,
  `run_checkpoint(*this, ...)`, `run_vacuum_round(*this,
  ...)`).

- Open (`JomoDB/Open.lean`): `Db::open` — the statics the
  DbInner entry's deviation (1) deferred here
  (`check_options`, `defaults_loaded`, `write_fresh_database`,
  `create`, `open_existing` from db_inner.cpp) plus
  `openDatabase`, jomodb.cpp's `open_with_options` without
  the handle: existence adjudication (database file vs a
  legacy `<path>.wal` or any `<file>.wal.` + exactly-ten-
  digits segment in the parent directory; disagreement is
  Corrupt), configuration discovery through
  `Config.loadForDatabase` with the `Options::frame_count`
  stamp applied over the loaded configuration, and dispatch
  to create / open-existing. Create writes the fresh meta
  copies (generation 0 to copy A, generation 1 to copy B)
  and the sealed empty root leaf at page 2, syncs, assembles
  through `DbInner.new` with log start 0 and TxId seed 1,
  takes the initial checkpoint, logs the open line, and
  starts the scheduler with the vacuum task registered.
  Open-existing runs the meta selection, the segment-size
  determination and cross-check, the design 03 section 6.5
  ladder when both copies are invalid (reconstruct the meta
  from the retained log's last EndCheckpoint — root page,
  page count and redo point from the record, nextTxId 1,
  fsmSnapshotLsn 0 — and republish both copies after
  recovery; Corrupt when the retained log holds no
  EndCheckpoint), analysis, TxId seeding from
  max(meta.nextTxId, analysis.maxTxId + 1), fast-restart vs
  full recovery dispatch on the analysis' fastPath flag,
  the FSM snapshot load / rebuild and quarantine seeding,
  and the same open line and scheduler start. The public
  `Db` handle lands at the bottom of this module, over
  `openDatabase`: a copyable structure wrapping the
  `DbInner` value (the value is itself IO handles and
  references, so a copy shares the instance as the C++'s
  `shared_ptr` copy does). `Db.open` is
  `open_with_options` with the default `Options`, exactly
  jomodb.cpp's forwarding. `Db.begin` is `Tx.begin` over
  the instance's slice — the C++ `Db::begin` body step for
  step — returning the transaction's `BeginParts` for
  assembly by `Tx.ofParts` (the Type-1 split of the Tx
  entry; the stream openers set the precedent). There is
  no public close (decision D17): `Db.shutdown` delegates
  to `DbInner.shutdown`, and the destructor's best-effort
  internal close is the explicit `Db.destroy`, which runs
  `DbInner.close` and discards its result — the port
  tracks no last-handle refcount, so the fallback fires
  where the caller calls it, not at a refcount zero.
  Deviations: (1) `openDatabase` returns the assembled
  `DbInner`; the public `Db` handle wraps it (above).
  (2) The three-argument C++ overloads of `create` /
  `open_existing` take an `options` parameter they never
  read; the port drops it (the with-options variants carry
  the parameter and run `check_options` / `defaults_loaded`
  exactly as the C++). (3) A configuration load failure
  surfaces through the Config entry's existing
  ConfigError-to-ErrorState mapping, so the C++'s
  `os_error` payload on that path is not reproduced.

- Cli (`Cli/Main.lean`): the REPL client — argument parsing
  (`[--config <file>] <dbfile>`, usage to stderr with exit
  1), the created/recovered banner, the single-Db /
  single-Tx loop with the terminal-only prompt
  (`posixIsatty 0`), and the session-end sequence (explicit
  rollback, `Db.shutdown`, then the destructor's close via
  `Db.destroy`). The command set, every output string, the
  bracketed `[Name] message` error format, the
  transaction-finishing error rule, and the flush-before-
  read discipline are main.cpp's verbatim; stored keys and
  values are written to stdout as raw bytes. Deviations:
  (1) The session's transaction is carried as
  `Tx.BeginParts` and the `Tx` handle assembled by
  `Tx.ofParts` at each command — the port's Type-1 split;
  the handle is a pure record over the same state
  reference, so this is not observable. Handle drops the
  C++ performs by destructor (the optional resets in
  commit / rollback / error reporting, the Db's scope
  exit) are explicit `Tx.destroy` / `Db.destroy` calls at
  the same points. (2) Input lines are Lean text:
  `getLine` decodes UTF-8 and replaces an invalid byte
  sequence with U+FFFD, where the C++ reads raw bytes.
  Keys and values at the REPL are text by design (08
  section 3), so well-formed UTF-8 input is
  byte-identical; arbitrary non-UTF-8 bytes cannot be
  entered through the Lean REPL. Verified against the
  compiled C++ client: the repl_test.cpp transcripts
  (example session, persistence, errors and EOF rollback,
  CRLF), the help text, tab-separated and
  trailing-space inputs, and the invocation-failure and
  --config cases match byte-for-byte on stdout, stderr,
  and exit code, as does an interactive (pty) session's
  prompt placement.

## Post-adoption mirrors: FCW and the deferred chain frees

After the port landed, the C++ adopted first-committer-wins
(FCW; design-mvcc/09, all of OD-F1–F7 as recommended) on top
of the chain-free race fix (design-mvcc/06 sections 3.4 and
5.3). Both changes are mirrored here; this section records
the mirror and the chain-free audit behind it.

### The FCW check

`Tx.checkWriteConflict` (`JomoDB/Tx.lean`) is
`check_write_conflict` step for step: the creator arm for
Put and Delete, the deleter arm for Put only, the raw
`TxStatus` read through the already-injected
`TxDb.statusOf` (aborted and unknown pass; committed with
csn > S(T) returns `Error.txAborted`). Call sites, as in
the C++: `applyPut` after the head read, before the
conversion step and any write-set push; `applyDelete`
guarded by the head's existence, before the NotFound
return; `Tx.streamPut` (`JomoDB/Stream.lean`) after the
lock grant and before the slot claim — a head-read failure
there aborts and reports the read error, a conflict aborts
and reports TxAborted, both as in the C++. The funnels
needed no changes: `Tx.put` aborts on any apply error,
`Tx.delete_` on any but NotFound, deferred entries surface
a commit-phase conflict through the existing non-I/O
phase-1 failure path (the ordinary abort), and
`PutStream.finish` re-runs the check inside `applyPut` as
the vacuous backstop. No placement deviation was forced
by the port's structure.

### The chain-free audit, and the deferral mirror

The C++ fix was declared to need no behavioural mirror; the
audit below is why the port mirrors it anyway. **The hazard
exists here, in the same shape.** `VersionStore.get` (and
`resolve`, which `stream_get` binds at open) copies the
visible version's representation out from under the leaf
latch and materialises its overflow chain *after* the latch
is released — the port carried the C++'s own rationale
("the chain is write-once, so its bytes are stable") — and
scan paths materialise key chains the same way. Page images
are pure values in the port, but buffer-pool frames are
not: a frame's bytes are the pool's shared mutable state,
and a page the FSM hands to a new chain is overwritten in
that frame. A reader fetching a resolved chain's pages one
by one across an abort's immediate free could therefore
read another key's bytes (or a non-overflow page, and fail
with Corrupt) — exactly the C++ failure. The pre-mirror
abort cleanup freed `createdChains` immediately, so the
exposure was live, not theoretical.

The port's chain-release sites, classified as design 06
section 5.3 classifies the C++'s:

1. **Runtime abort cleanup** (`Tx.abortTransactionImpl`) —
   the hazardous site. Now deferred: every head in
   `createdChains` goes to `DbInner.deferChainFree`, the
   whole list riding the deferral as in the C++.
2. **Detached chains at commit** (`Tx.commit`) — immediate,
   as in the C++; the versions were never visible, and the
   free follows publication.
3. **Vacuum collection** (`Vacuum.freeChainPages`) — the
   horizon argument of 05 section 4; collectable means
   visible to no live snapshot, and a reader that resolved
   a version holds a snapshot that sees it.
4. **Recovery loser cleanup** (`Recovery.lean`) —
   immediate; recovery runs before any reader exists.
5. **Never-referenced partials** — the write-failure
   cleanups in `Tree` (spill, batch copy, batch promotion),
   `Tree.put`'s failure cleanup, and `Vacuum`'s batch-copy
   failure cleanup: the chain was never named by any cell,
   so no reader can hold its address.
6. **Version-batch unlinks** — never freed directly; they
   pass through the operation-epoch quarantine (05 section
   5.3), as before.

The deferral itself is `DbInner.deferChainFree` /
`DbInner.releaseDeferredChainFrees` (`JomoDB/Db.lean`):
the bound is the transaction-ID counter's current value;
a chain drains once the status table holds no active entry
below its bound; the list is in-memory only (a crash leaks,
never corrupts — the open-time FSM rebuild reclaims). The
list lives in `DbInnerState` behind its own
`deferredChainMutex`, mirroring `deferred_chain_mutex_`.
Pump points mirror the C++: the page allocator, the start
of a vacuum round (through `VacuumDb`), the end of every
abort and of both commit paths, and shutdown after the
abort pass. Three structural notes, none semantic:

- The release is split into `takeDrainedDeferredChainFrees`
  (the bookkeeping partition) and
  `releaseDeferredChainFrees` (the chain walk), because the
  walk needs the allocator and page-kind definitions that
  sit later in `Db.lean` than the quarantine section the
  bookkeeping belongs with (Lean has no forward
  references).
- The allocator pumps sit in the `treeDb` / `chainDb`
  allocation wrappers — the boundary every allocation in
  the port crosses — rather than inside
  `DbInner.allocatePage` / `allocatePages` themselves.
- The drain partition exploits the prefix property (bounds
  are non-decreasing along the list, so drained entries
  form a prefix) and the oldest-active scan stops at the
  first active entry in ID order, where the C++ walks its
  whole vector per pump. The results are identical; on
  this port's allocation path the whole-list walk was
  quadratic in the deferred list's length (in the
  chainfree scenario below, long-lived readers keep every
  deferral undrained for the scenario's whole duration).
  Measured effect of the prefix rule: the scenario's
  readers completed 2.2M gets over the same writer work
  that previously stretched to 22.2M.

### Tests re-ported with the two changes

- `Test/MvccTest.lean`: `interposed_delete_hides_key` in
  its post-FCW form (the delete aborts; the walk case it
  guarded is unreachable through the API), plus the five
  `fcw_*` scenarios (the section 2 example inverted, no
  false positives including the deleter csn == S(T)
  boundary, the deleter arm and Delete ordering, own
  writes, the recovered head).
- `Test/TxTest.lean`: `fcw_deferred_conflict_aborts_commit`
  (a spill-staged put's conflict surfaces at commit, and
  the earlier immediate write is undone with it).
- `Test/ConcurrencyTest.lean`: `scenario_contention`'s
  wait-then-write in its retry-under-fresh-snapshot form;
  new `scenario_fcw_race` (60 rounds, exactly one winner)
  and `scenario_chainfree` (the deferred-free regression:
  long-lived readers, a converting-then-rolling-back
  writer, a page-churn thread; every read must return the
  seeded bytes exactly).
- `Test/RecoveryTest.lean`:
  `loser_replay_tolerates_reused_key_chain_page` in its
  post-fix form — B commits, which is what drains the
  deferral and frees A's key chain page for C's reuse, and
  the new transaction E is the crash-time loser.
- The stream suite (batch 5) has since landed; its
  `fcw_stream_put` scenario and the `stream_locking`
  rework exercise the `streamPut` check described above.

## Batch 5 test-port notes (stream / repl / fuzz)

The final test batch (StreamTest, ReplTest, WalFuzzTest,
FuzzBytesTest, FuzzOpsTest) needed four adaptations worth
recording; everything else is a check-for-check port.

- **MT19937-64 in the harness** (`Test/Harness.lean`): the
  fuzz suites' oracle draws must match the C++'s
  `std::mt19937_64` bit for bit, so the generator is ported
  exactly (seed expansion, in-place twist, tempering) and
  was verified against a g++ reference over 10,000 draws
  across the 312-draw twist boundary for five seeds.
- **REPL pump reads one byte at a time** (`Test/ReplTest.lean`):
  this runtime's `IO.FS.Handle.read n` waits until n bytes
  arrive or EOF, so a chunk-sized pump sees an interactive
  child's reply only when the child exits. Verified
  empirically against the CLI and /bin/sh; with byte-wise
  reads the kill -9 scenario's acknowledgements arrive
  promptly. Transcripts are a few hundred bytes, so the
  cost is nil. (No earlier suite read a live child's
  output, which is why this surfaced only now.)
- **WAL segment enumeration is a directory scan**
  (`Test/FuzzBytesTest.lean`, as in the C++ `segment_files`):
  truncation removes low segment indices, so probing upward
  from index 1 finds nothing after a checkpointing
  shutdown. Indices are preserved verbatim in the snapshot.
- **FuzzOpsTest's driver is continuation-passing**: `Tx`
  and the stream handles are `Type 1` and cannot be stored
  in `IO.Ref`s, loop state, or even returned from `IO`
  computations, so the campaign threads the handle array
  through explicit continuations while the model state
  (a `Std.TreeMap` oracle) stays `Type 0`. The oracle's
  TxAborted mirroring is the C++'s, unchanged under FCW.
