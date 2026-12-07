# 00. Overview of the Enhanced Design

This document is the entry point of the `design-mvcc/` set. It describes
the overall architecture of JomoDB after the *mvcc-and-super-enhance*
round: the component map, the hierarchical source layout, the
configuration file, the text log, and the background scheduler
framework that runs checkpoints and vacuum.

The detailed designs live in the sibling documents:

| File | Contents |
|---|---|
| `01-mvcc-2pl.md` | MVCC version storage and visibility, 2PL integration, conflict rules |
| `02-deadlock-detection.md` | Wait-for graph, detection cycle, victim selection, lock timeouts |
| `03-wal-checkpoint-meta.md` | WAL record set, full page images (FPI), checkpoint protocol, log truncation, meta page format, fast restart |
| `04-aries-recovery.md` | ARIES analysis (ATT/DPT), redo, undo with CLR, restart cases |
| `05-vacuum-and-fsm.md` | Free space map, vacuum algorithm and scheduling inputs |
| `06-overflow-storage.md` | Overflow chains for oversized keys and values |
| `07-memory-limit-and-spill.md` | Transaction memory budget (soft limit) and the spill file |
| `08-streaming-api.md` | The streaming public API: `stream_put`, `stream_get`, `stream_scan_range` |

## 1. What changes and what does not

**Unchanged, by the terms of the commission:**

- The public embedded API in `include/jomodb/jomodb.hpp` is the
  same contract: `Db::open` / `Db::open_with_options` / `Db::begin` /
  `Db::shutdown`, `Tx::put` / `get` / `delete_` / `scan_range` /
  `commit` / `rollback`, the `Error` taxonomy, and
  `std::expected<T, ErrorState>` returns. (One deliberate
  addition postdates this round: the streaming operations
  `Tx::stream_put` / `stream_get` / `stream_scan_range` of
  `08-streaming-api.md`, added by the owner's decision of
  2026-12-04. They extend the list; nothing on it changes.) Existing host programs and the
  REPL (`jomodb-cli`) keep working without modification. Two
  points about the header itself, stated plainly. First, its size
  constants change value — the owner's decision of 2026-12-03:
  `kMaxKeySize` and `kMaxValueSize` stay in the header as the
  compiled-in **default** key and value size limits, and both
  become 10 GB (10,737,418,240 bytes), replacing 1,024 and 1,978;
  the configuration keys `storage.max_key_bytes` and
  `storage.max_value_bytes` (section 4.4) override them at open
  time. The new values take effect when the size work is
  implemented. Second, apart from those two constants the header
  file is not edited in this round, so some of its doc comments
  still describe the pre-enhancement behaviour (the old locking
  and recovery design) in places. The declarations and the
  semantics they attach to are unchanged; the comments are
  known-stale wording. See OD-7.
- The data model: one namespace of unique byte-array keys mapped
  to byte-array values, stored in a B-link tree over 4 KiB pages
  behind a Clock buffer pool. The size limits on keys and values
  are part of what changes in this round; see the list below.
- The implementation constraints: C++23, standard library + STL only,
  readability over performance, thorough comments, no discouraged
  classical C++ features (no raw owning pointers, no C-style casts, no
  macros for logic, no exceptions for expected failures). The one
  platform boundary stays where decision D2 of `jomodb-design/` put it:
  POSIX file descriptors for file I/O and `fsync`, because ISO C++
  offers neither.

**Changed (the commission explicitly supersedes the old requirements
R8, R9, R15 and the corresponding non-goals of
`jomodb-design/00-overview-and-requirements.md`):**

- Concurrency control is MVCC combined with two-phase locking, with
  waiting lock requests and deadlock detection (was: SS2PL-NoWait).
- Write-write conflict resolution is first-committer-wins on top of
  the waiting locks (`01-mvcc-2pl.md` sections 2 and 6, OD-5): a
  write whose key's head version — or its deleter mark — was
  committed after the writer's snapshot aborts the writer with
  `Error::TxAborted` instead of superseding a version its snapshot
  never saw. `put` / `delete_` / `stream_put` / `commit` can
  therefore return `TxAborted` in ordinary contention, with no
  deadlock and no timeout; retrying the transaction under a fresh
  snapshot is the application's responsibility.
- Recovery is ARIES, with an active transaction table (ATT) and a dirty
  page table (DPT) built during analysis.
- The WAL is truncated: a checkpoint makes the log prefix before it
  unnecessary, and that prefix is reclaimed.
- Checkpoints run periodically in the background and write full page
  images (FPI) for pages first modified since the previous checkpoint.
- A meta page inside the DB file persists restart information, so
  startup reads only the retained log tail — never the whole log from
  offset 0.
- A free space map (FSM) tracks reusable space in pages.
- Vacuum reclaims dead MVCC versions and empty space, on a schedule.
- Key and value sizes are configuration-driven. Both are byte
  arrays; the maximum size of each is 10 GB by default and is set
  by `storage.max_key_bytes` / `storage.max_value_bytes`
  (section 4.4). A key or value too large for a leaf cell is held
  in overflow storage — chains of overflow pages referenced from
  the cell (`06-overflow-storage.md`). This supersedes the old
  fixed limits (keys at most 1,024 bytes; values guaranteed to
  1,978 bytes) by the owner's correction of 2026-12-03.
- Keys are arbitrary byte strings: the old design's UTF-8
  validation of keys is dropped (the same byte-array correction).
  Bytewise lexicographic comparison was already the ordering
  rule, so key ordering is unchanged; the empty key stays
  rejected.
- The library reads a configuration file at open time (a fully
  commented default ships with the repository) and can write a
  human-readable text log file, separate from the WAL, when one is
  configured.

The old `jomodb-design/` set remains the specification of everything
this round does not touch (page format basics, B-link tree algorithm,
buffer pool, REPL behaviour). Where the two sets disagree, this set
wins for the enhanced branch.

## 2. Component map

Dependencies point downward only, as before. New components are marked
with `*`.

```
  applications (host programs and the REPL, public API only)
  +---------------------------------------------------------------+
  | jomodb-cli (REPL)                                             |
  +---------------------------------------------------------------+
                             |
  public API                 v
  +---------------------------------------------------------------+
  | Db                     Tx                                     |
  +--------------------------+------------------------------------+
                             |
  core                       v
  +---------------------------------------------------------------+
  | DbInner — owns every component below, the open/shutdown       |
  | protocol, and the scheduler thread                            |
  +----+--------------+---------------+---------------+-----------+
       |              |               |               |
  transactions        v               v               v
  +---------------------------+  +-------------+  +---------------+
  | Transaction manager       |  | B-link tree |  | Scheduler *   |
  |  - Tx state, write sets   |  |             |  |  - checkpoint |
  | Version store * (MVCC)    |  +------+------+  |    task       |
  | Lock manager (2PL, waits) |         |         |  - vacuum task|
  | Deadlock detector *       |         |         |  - deadlock   |
  +---------------------------+         |         |    sweep task |
       |                                |         +---------------+
       |                 +--------------+--------------+
       |                 |                             |
  storage                v                             v
  +-----------------------------+          +----------------------+
  | Buffer pool (Clock)         |          | WAL / log manager    |
  | Free space map *            |          |  - append, flush     |
  | Meta page * (restart info)  |          |  - truncation        |
  +-----------------------------+          | Checkpoint writer *  |
       |                                   +----------+-----------+
       |                                              |
  files  v                                              v
  +---------------------------------------------------------------+
  | Disk manager — DB file and WAL segments via POSIX fds (D2)   |
  +---------------------------------------------------------------+

  cross-cutting (no dependencies on the components above)
  +---------------------------------------------------------------+
  | Config * (common/config)      Text logger * (common/text_log)  |
  +---------------------------------------------------------------+
```

Component responsibilities, briefly (details in the sibling documents):

- **DbInner** — the shared internal state behind the `Db` handle, as
  today. It additionally owns the scheduler thread and the `Config`
  the instance was opened with.
- **Transaction manager** — as today (Tx states, write sets, lock
  lists), extended so each transaction carries an MVCC snapshot
  timestamp and its created-version list (see `01-mvcc-2pl.md`).
- **Memory budget** — a counter owned by `DbInner` that charges
  each transaction for its staged write payloads and working
  state against `memory.transaction_limit_bytes`; payloads that
  do not fit are staged in a per-transaction spill file instead
  of in memory (`07-memory-limit-and-spill.md`).
- **Version store** — owns the MVCC version chains: which versions of
  a key exist, which transaction created each, and which are visible
  to a given snapshot. Physically a key's chain is its newest
  segment of version cells in one leaf, plus — once the segment
  outgrows its placement budget — spill batches in overflow
  storage holding the older versions (`01-mvcc-2pl.md`
  section 3.4); a small value sits in the leaf cell itself, while
  an oversized key or value is held in an overflow chain the cell
  references (`06-overflow-storage.md`); the version store is the
  logical layer that interprets them (`01-mvcc-2pl.md`).
- **Lock manager** — the striped per-key lock table of today, changed
  from no-wait to waiting: a conflicting request blocks on a
  condition variable until it is granted, times out, or its
  transaction is chosen as a deadlock victim (`01`, `02`).
- **Deadlock detector** — maintains the wait-for graph implied by the
  lock manager's wait queues and breaks cycles by aborting a victim
  (`02-deadlock-detection.md`).
- **B-link tree** — unchanged algorithm; it now reads and writes
  versioned entries — an entry's key or value may be an overflow
  reference rather than in-page bytes (`06-overflow-storage.md`) —
  and consults the FSM when choosing a leaf for an insert
  (`05-vacuum-and-fsm.md`).
- **Buffer pool** — unchanged Clock design. It reports dirty-page
  information to the checkpoint writer and the DPT.
- **Free space map** — an in-memory map of per-page free space,
  used to find leaves with room for an insert without descending
  into full pages (`05`). It is derived state, never stored in the
  DB file: each checkpoint snapshots it into the WAL as
  FsmSnapshot records, and at open it is rebuilt from the latest
  snapshot plus a reachability walk (`05` section 7).
- **Meta page** — a fixed page of the DB file holding the restart
  certificate: the LSN from which recovery must start, the next
  transaction ID, the checkpoint bookkeeping, and a checksum. Its
  format and update protocol are specified in
  `03-wal-checkpoint-meta.md`. This is what removes the
  whole-log scan at startup: analysis begins at the meta page's LSN,
  not at offset 0.
- **WAL / log manager** — as today in discipline (serialized
  appends, flush on commit and under the WAL rule), extended with
  the ARIES record set, FPI records, and truncation after a
  checkpoint (`03`). The WAL itself is now a sequence of segment
  files (section 2.2), and an LSN is a byte offset in the logical
  log stream those segments concatenate, not in any one file.
- **Checkpoint writer** — flushes the DPT snapshot's dirty pages
  (writing an FPI into the WAL first for pages not yet imaged since
  the last checkpoint), appends the EndCheckpoint record, updates
  the meta page, and only then truncates the log (`03`).
- **Recovery** — ARIES analysis/redo/undo as specified in `04`.
- **Scheduler** — the single background thread that runs the
  checkpoint, vacuum, and deadlock-sweep tasks (section 6 below).
- **Config** — parses the configuration file into a plain struct with
  default member initializers (section 4). The struct is the single
  source of defaults; the shipped file only overrides.
- **Text logger** — writes the human-readable text log (section 5)
  when one is configured. It is used by the scheduler tasks and
  recovery. It is never used for durability: nothing in it is read
  back.

### 2.1 Threading model

- Host threads calling the embedded API behave exactly as before.
- The library now owns **one** background thread per open `Db`: the
  scheduler thread. This supersedes the old design note that the
  library spawns no threads (`jomodb-design/10-open-decisions.md`
  D1/D9 assumed it); the commission's requirement that checkpoints
  and vacuum run "at appropriate intervals" cannot be met without
  either a library thread or a new public "tick" entry point, and
  the public API may not change. See open decision OD-4.
- All background work goes through the same latches, locks, and WAL
  paths as foreground work. Background tasks never touch pages or
  log records through a side channel.

### 2.2 File inventory

A database is a small file family, not the two files of the old
design. The DB file sits at `filepath`; its contents change (it now
also contains the meta pages). The WAL is a sequence
of fixed-size segment files named `filepath + ".wal.0000000001"`,
`filepath + ".wal.0000000002"`, …: an LSN is a byte offset in the
logical stream the segments concatenate in number order, and a
checkpoint deletes whole segments below the truncation bound
instead of the log growing forever, so a database commonly has
several WAL segment files at once; the mechanics are in `03`
section 5.2. Two further files may sit next to them, both
host-facing: the configuration file the library reads at open
(section 4.2), and the text log file (plus its rotations) the
library writes when one is configured (section 5). Nothing ever
reads the text log back. Finally, a transaction that spills
staged writes (`07-memory-limit-and-spill.md`) creates a
transient spill file named `filepath + ".spill." + <txid>` next
to them; it is unlinked at the transaction's terminal
transition, any leftover is deleted at the next open, and it is
never recovery input (`07` section 8).

## 3. Source layout

Sources are organised hierarchically by component, replacing the
flat `src/` layout. The public include tree does not change:
`include/jomodb/jomodb.hpp` remains the only public header.

```
include/
  jomodb/
    jomodb.hpp              the public API (unchanged)

src/
  core/                     DbInner and the public-API facade
    jomodb.cpp              Db / Tx method bodies (thin facade)
    db_inner.hpp/.cpp       shared internal state; open/shutdown
    tx.cpp                  Tx operation implementations
    tx_state.hpp            per-transaction internal state
  common/                   shared utilities; depend on nothing above
    config.hpp/.cpp         config file parser and Config struct
    text_log.hpp/.cpp       text log writer (levels, rotation)
    crc32c.hpp              CRC-32C (moved from src/)
  storage/                  files, pages, caching
    file.hpp/.cpp           RAII POSIX file wrapper (the D2 route)
    disk_manager.hpp/.cpp   positioned page I/O on both files
    page.hpp/.cpp           4 KiB page layout and codec
    buffer_pool.hpp/.cpp    Clock buffer pool
    meta_page.hpp/.cpp      meta page codec (format: doc 03)
    free_space_map.hpp/.cpp in-memory FSM, WAL-snapshotted (doc 05)
  tree/
    tree.hpp/.cpp           B-link tree over versioned entries
  wal/
    log_record.hpp/.cpp     WAL record codec (ARIES set, FPI, CLR)
    log_manager.hpp/.cpp    append/flush, LSN assignment, truncation
    checkpoint.hpp/.cpp     checkpoint protocol (doc 03)
  recovery/
    recovery.hpp/.cpp       ARIES analysis / redo / undo (doc 04)
  tx/                       concurrency control
    lock_manager.hpp/.cpp   striped key lock table with wait queues
    version_store.hpp/.cpp  MVCC version chains and visibility
    deadlock_detector.hpp/.cpp  wait-for graph and victim choice
  scheduler/
    scheduler.hpp/.cpp      background task scheduler (section 6)
    vacuum.hpp/.cpp         version GC and page vacuum (doc 05)
  cli/                      jomodb-cli executable (behaviour unchanged)
    main.cpp                REPL

tests/                      unchanged layout; include paths updated
bench/                      unchanged
```

Rules that keep the layout meaningful:

- A directory may include headers from its own directory and from
  directories below it in the component map (section 2), never from
  a directory above it. `common/` includes nothing project-specific.
- Internal headers are included by path relative to `src/`
  (e.g. `#include "storage/page.hpp"`); CMake keeps `src/` on the
  include path for the library and the tests, as it does today.
- The CLI directory contains `main.cpp` and is the only directory
  that produces an executable. Everything else is the `jomodb`
  library target.
- The public-API facade (`core/jomodb.cpp`) uses the database
  through `DbInner`; opening the database with a parsed `Config`
  uses the same internal entry point the tests use (section 4.3).

## 4. Configuration file

### 4.1 Format

The format is deliberately the simplest thing that is pleasant to
read and trivial to parse with the standard library only:

- One setting per line: `key = value`.
- `#` starts a comment that runs to the end of the line. Blank lines
  are ignored. Whitespace around the key, the `=`, and the value is
  trimmed.
- Keys are dotted lowercase names (`checkpoint.interval_seconds`,
  `log.level`). There are no sections and no
  nesting; the dot is part of the name, which keeps the parser a
  single split on the first `=`.
- Values are one of:
  - a non-negative decimal integer (sizes are byte counts, durations
    are given in the unit the key name states — `_seconds`, `_ms`,
    `_bytes` — so no suffix parsing exists);
  - `true` or `false`;
  - a string: the rest of the line, trimmed, taken literally (no
    quoting, no escapes — paths with spaces are accepted as-is).
- A duplicate key, an unknown key, a malformed line, or a value of
  the wrong shape is a **startup error**: the message names the file
  and line (`jomodb.db.conf:14: unknown key 'chekpoint.interval_seconds'`),
  and the open fails. Silently ignoring a mistyped key would
  leave the operator believing a setting took effect when it did
  not. (Warn-and-continue is the alternative; see OD-2.)

### 4.2 The shipped default file

The repository ships **`jomodb.conf`** in the repository root. Every
key from section 4.4 is present, set to its default value, and
explained by a comment, so using the file as-is changes nothing.
That includes the `storage.max_key_bytes` and
`storage.max_value_bytes` entries, present at their 10 GB
defaults. It
is the reference copy: to configure a database, copy it next to the
database file under the name described below and edit the copy.

The library reads its configuration at `Db::open` time, in this
order:

1. an explicit configuration file path given through the internal
   open entry point (section 4.3), if the host passes one;
2. the file `<db file path>.conf` next to the database file (for a
   database at `data/jomodb.db`, the file `data/jomodb.db.conf`),
   if it exists;
3. otherwise, the compiled-in defaults (which are the same values
   the shipped file sets).

The configuration belongs to the database, not to the process's
working directory: two databases opened by one host program are
configured independently, and moving a database file together with
its `.conf` moves its configuration with it. Which source was used
is recorded in the text log when one is configured (section 5.3).

### 4.3 How configuration reaches the library

`jomodb::internal::Config` (in `src/common/config.hpp`) is a plain
struct whose members carry the defaults of section 4.4 as default
member initializers — the same shape as the public `Options`
struct. Parsing a file produces a `Config` by starting from the
defaults and overriding the keys the file sets.

- `Db::open` / `Db::open_with_options` discover and read the
  configuration file as in section 4.2 and open with the result.
  The public API does not grow a config parameter. On this path,
  `Options::frame_count` keeps its existing meaning and takes
  precedence over the file's `frame_count` key, exactly as today;
  every other key (checkpoint and vacuum intervals, lock timeouts,
  scheduler parameters, the storage size limits) reaches the
  components that consume it.
- `DbInner`'s internal open entry point (the one the tests already
  use to reach internals) accepts a full `Config`, or an explicit
  configuration file path, for hosts and tests that need direct
  control instead of discovery.
- The REPL opens through the public API, so it picks up a
  `<db file path>.conf` when one exists; when none exists it
  behaves exactly as before.

### 4.4 Key list

Defaults are chosen to be safe for a development database on a
laptop, not tuned for throughput (readability and safety first).

| Key | Type | Default | Consumed by | Meaning |
|---|---|---|---|
| `frame_count` | int | `1024` | buffer pool | Buffer pool frames (4 MiB). Mirrors `Options::frame_count`; on the public open path, `Options` takes precedence (section 4.3). |
| `storage.max_key_bytes` | int | `10737418240` (10 GB) | transaction layer, tree | Maximum size of a key, in bytes. The header's `kMaxKeySize` is the compiled-in default this key overrides at open (section 1). A key too large for a leaf cell is held in overflow storage (`06-overflow-storage.md`). |
| `storage.max_value_bytes` | int | `10737418240` (10 GB) | transaction layer, tree | Maximum size of a value, in bytes. The header's `kMaxValueSize` is the compiled-in default this key overrides at open (section 1). A value too large for a leaf cell is held in overflow storage (`06-overflow-storage.md`). |
| `checkpoint.interval_seconds` | int | `300` | scheduler | Time trigger for checkpoints: at most one checkpoint per interval in steady state. `0` disables the time trigger. |
| `checkpoint.wal_threshold_bytes` | int | `67108864` (64 MiB) | scheduler | Workload trigger: run a checkpoint once this many WAL bytes have been appended since the last completed checkpoint. `0` disables the workload trigger. |
| `wal.segment_size_bytes` | int | `16777216` (16 MiB) | log manager | Size of one WAL segment file (`03` section 5.2). Creation-time only: an existing database keeps the segment size recorded in its meta page, and this key is then ignored. |
| `vacuum.interval_seconds` | int | `600` | scheduler | Time trigger for vacuum. `0` disables the time trigger. |
| `vacuum.dead_percent_threshold` | int | `20` | scheduler | Workload trigger: run vacuum when the estimated dead-version share of versioned entries reaches this percent. `0` disables the workload trigger. |
| `vacuum.delete_threshold` | int | `10000` | scheduler | Workload trigger: run vacuum once this many committed deletes have accumulated since the last vacuum round (`05` section 6). `0` disables this trigger. |
| `vacuum.max_pages` | int | `64` | vacuum | Work quantum: maximum number of pages one vacuum round rewrites (`05` section 6). |
| `vacuum.max_ms` | int | `25` | vacuum | Work quantum: maximum duration of one vacuum round, in milliseconds (`05` section 6). |
| `scheduler.backoff_max_seconds` | int | `3600` | scheduler | Cap for the idle/failure backoff of section 6.3. |
| `deadlock.detection_interval_ms` | int | `100` | scheduler | Period of the deadlock-sweep task. Semantics in `02-deadlock-detection.md`. |
| `tx.lock_wait_timeout_ms` | int | `5000` | lock manager | Maximum time a lock request waits before its transaction is aborted with a timeout. `0` means wait indefinitely (deadlock detection still applies). Semantics in `01`/`02`. |
| `memory.transaction_limit_bytes` | int | `268435456` (256 MiB) | transaction manager | Soft limit on the total memory charged to all live transactions' staged writes and working state. Oversized staged payloads spill to a per-transaction spill file instead of failing (`07-memory-limit-and-spill.md`). `0` disables the limit. |
| `log.file` | string | *(empty)* | text logger | Path of the text log. Empty (the default) disables the text log entirely. Relative paths are relative to the working directory. |
| `log.level` | string | `info` | text logger | Minimum level written: `error`, `warn`, `info`, or `debug`. |
| `log.max_file_bytes` | int | `16777216` (16 MiB) | text logger | Rotate the text log before it grows past this size. |
| `log.max_files` | int | `5` | text logger | Number of rotated generations kept (`log.file.1` … `log.file.4` plus the live file). |
| `log.stderr` | bool | `false` | text logger | Also mirror every written line to stderr (development convenience). |

Keys owned by other documents (`deadlock.*`, `tx.*`, the vacuum
thresholds) are listed here so the file has one complete registry;
their semantics are defined in the documents named in the table.

## 5. Text log file

The text log is a human-readable operations log. It is **not** the
WAL: it plays no part in durability or recovery, and nothing reads
it back. It exists so a person operating the database (or debugging
the scheduler) can see what happened, in order, without tooling. It
is an optional diagnostic: it is disabled by default and enabled
through the `log.*` configuration keys (section 4.4).

### 5.1 Format

One event per line, fields separated by single spaces:

```
2026-12-03T08:33:43.123 INFO  [db] opened jomodb.db (config=jomodb.db.conf)
2026-12-03T08:38:43.204 INFO  [checkpoint] start (trigger=interval)
2026-12-03T08:38:43.311 INFO  [checkpoint] done pages_written=41 fpi=7 wal_truncated_to=8388608 duration_ms=107
2026-12-03T08:41:02.517 WARN  [deadlock] victim tx=118 aborted (cycle_length=3)
2026-12-03T08:43:43.190 INFO  [vacuum] done versions_reclaimed=132 pages_touched=9 duration_ms=12
```

- Timestamp: local time, ISO 8601 shape with millisecond precision
  (`YYYY-MM-DDTHH:MM:SS.mmm`). No timezone suffix; the file is read
  on the machine that wrote it.
- Level: one of `ERROR`, `WARN`, `INFO`, `DEBUG`, padded to five
  characters. Lines below the configured `log.level` are not
  written.
- Component tag in brackets: `db`, `recovery`, `checkpoint`,
  `vacuum`, `wal`, `deadlock`, `scheduler`.
- Message: free text, written for a human. Measurements are
  appended as `key=value` pairs so the lines stay greppable.
- Keys and values written through the API are never logged at
  `INFO` or above (a `put` may carry arbitrary bytes);
  operation-level detail is `DEBUG` only, and even there values
  are logged by length, never by content.

### 5.2 Writing and rotation

- The logger is one object holding the file, a mutex, and the
  current size. Every line is composed in memory, then written with
  a single write under the mutex, so lines from concurrent threads
  never interleave. Each line is flushed as it is written; the
  expected volume (lifecycle events, periodic task summaries,
  errors) is low enough that per-line flushing costs nothing that
  matters, and a crash never loses the most recent lines.
- Rotation is size-based. Before writing a line, if the current
  file is non-empty and `current_size + line_size >
  log.max_file_bytes`, the logger rotates: the oldest generation
  (`log.file.<max_files-1>`) is deleted, each generation is renamed
  one step up, the live file becomes `log.file.1`, and a fresh live
  file is started. Rotation happens under the same mutex; a failed
  rotation is reported on stderr and logging continues to the
  existing file (logging must never take the database down).
- At startup the logger appends to an existing live file rather
  than truncating it, and adopts its current size for rotation
  accounting, so restarts do not defeat the size cap.
- The logger object exists in every `DbInner`, but with the
  default configuration (`log.file` empty) its file sink is
  disabled and the library produces no log output at all — as
  today. Setting `log.file` in the configuration enables it.
  (See OD-6.)

### 5.3 What is logged

- Database open (with the effective configuration source) and
  shutdown.
- Recovery summary at open: the meta page's restart LSN, how many
  log bytes analysis covered, redo/undo counts (detail in `04`).
- Each checkpoint and vacuum run: trigger, start, and a one-line
  summary with counts and duration, as in the examples above.
- Each deadlock detection that aborts a victim, at `WARN`.
- Scheduler backoff events (a task failing repeatedly) at `WARN`,
  once per backoff step, not once per attempt.

## 6. Background scheduler framework

One framework runs all periodic background work: the checkpoint
task, the vacuum task, and the deadlock sweep. Tasks differ in what
they do, not in how they are scheduled.

### 6.1 Structure

- The scheduler is owned by `DbInner` and runs on one dedicated
  thread, started at the end of a successful open (after recovery
  completes) and stopped at the beginning of `Db::shutdown()`.
- A task is registered with: a name, a time interval from the
  configuration, a *trigger* predicate, and a *run* function. The
  scheduler loop is generic; the three built-in tasks are ordinary
  registrations:
  - **checkpoint** — trigger: section 6.2; run: the checkpoint
    protocol of `03-wal-checkpoint-meta.md`.
  - **vacuum** — trigger: section 6.2; run: the vacuum of
    `05-vacuum-and-fsm.md`.
  - **deadlock sweep** — trigger: its interval elapsed; run: one
    wait-for graph cycle check (`02-deadlock-detection.md`).
- Tasks run one at a time, on the scheduler thread, in due order.
  Serialization is a deliberate readability choice: a checkpoint and
  a vacuum never interleave, and no task needs to defend against
  another task. Foreground transactions are not blocked by this;
  they contend with a running task only through the ordinary
  latch/lock/WAL mechanisms.
- When vacuum and checkpoint are both due, vacuum runs first and
  the checkpoint second (the same rule is stated in
  `05-vacuum-and-fsm.md` section 6): the checkpoint then persists
  vacuum's compacted pages and snapshots the post-vacuum state,
  instead of writing garbage to disk and immediately rewriting it
  clean.
- For tests, the scheduler exposes an internal
  `run_task_now(name)` that requests an immediate run and waits for
  it, so tests never sleep on real intervals.

### 6.2 Trigger algorithm

A task becomes *due* when either of its triggers fires:

- **Time trigger.** `now >= last_completed + interval`, with the
  interval from the configuration (`0` disables the time trigger).
  `last_completed` is the end of the task's last run, so a long run
  is never followed by an immediate catch-up run: missed runs
  coalesce into one.
- **Workload trigger.** A cheap counter maintained by foreground
  components crosses its threshold:
  - checkpoint: WAL bytes appended since the last completed
    checkpoint (a counter the log manager already maintains as its
    append offset) `>= checkpoint.wal_threshold_bytes`;
  - vacuum: the version store's estimate of dead versions as a
    share of all versions `>= vacuum.dead_percent_threshold`;
  - the deadlock sweep has no workload trigger.

The scheduler thread sleeps on a condition variable until the
earliest time-trigger deadline among registered tasks, or until it
is notified. Foreground code notifies the scheduler when a workload
counter crosses its threshold (the log manager checks on append,
the version store on version creation — both are a single integer
compare on a path that already holds the relevant mutex, and notify
only on the crossing, not on every operation). On every wakeup the
scheduler re-evaluates all triggers, runs each due task once, and
recomputes the next deadline. Spurious wakeups are therefore
harmless by construction.

### 6.3 Backoff

- **Idle backoff.** If a run completes having found nothing to do
  (a checkpoint with no dirty pages and no truncatable log, a
  vacuum with nothing reclaimable), the task's effective interval
  doubles for the next cycle, up to a cap of eight times the
  configured interval and at most `scheduler.backoff_max_seconds`.
  A run that did work resets the effective interval to the
  configured one. This keeps an idle database from waking up to do
  nothing every few minutes forever, without any special cases.
- **Failure backoff.** If a run fails (an I/O error, for example),
  the failure is logged at `ERROR`, the effective interval doubles
  under the same caps, and the task is retried later. A failing
  background task never aborts the database and never spins. One
  exception: if the failure is the WAL's sticky I/O error (the
  existing poison rule — once a WAL write fails, the `Db` reports
  `Error::Io` from `begin()` until reopened), the scheduler stops
  attempting WAL-dependent tasks, logs this once at `ERROR`, and
  idles until shutdown; retrying a poisoned log cannot succeed.

### 6.4 Shutdown behaviour

- `Db::shutdown()` first sets the scheduler's stop flag and
  notifies it, then joins the thread, and only then runs its own
  final checkpoint as part of the existing shutdown protocol. No
  new task run starts after the stop flag is set.
- A task that is mid-run when the stop flag is set finishes
  cleanly: both long tasks are written as page-at-a-time loops
  that check the stop flag between pages. Vacuum may abandon its
  run at any page boundary (its work is incremental and resumable
  by the next run). A checkpoint may abandon its run before the
  checkpoint record is appended — the FPI and page writes it
  already did are ordinary WAL-protected writes and are harmless —
  but once the checkpoint record is appended it completes the meta
  page update and truncation, which are short and bounded. The
  join therefore waits for at most a bounded, small amount of
  work, and the thread is never killed or detached.
- The destructor's best-effort internal close (the existing D17
  fallback when the last handle is destroyed without `shutdown()`)
  stops and joins the scheduler the same way before closing the
  files.

## 7. Open decisions

Interpretations chosen above where the commission leaves room.
Each entry states the choice made in this document and the
alternative, so the owner can overrule without re-reading the
whole set.

- **OD-1: Configuration format.** *Chosen:* flat `key = value`
  lines with dotted key names, `#` comments, no sections, no
  quoting. *Alternative:* an INI dialect with `[section]` headers,
  or a JSON subset. Both need a larger parser for no gain at this
  size; JSON additionally has no comment syntax, which the shipped
  default file relies on heavily.
- **OD-2: Unknown or malformed configuration.** *Chosen:* startup
  error naming file and line; the open fails. *Alternative:* log a
  warning and continue with defaults for the offending lines.
  Friendlier during hand-editing, but a typo then silently changes
  durability-relevant behaviour (checkpoint intervals, lock
  timeouts).
- **OD-3: Configuration file discovery.** *Chosen:* an explicit
  path through the internal open entry point, else
  `<db file path>.conf` next to the database file if present, else
  compiled-in defaults (section 4.2). *Alternatives:* a fixed
  `./jomodb.conf` in the process's working directory — rejected,
  because the working directory belongs to the host process, not
  to the database, and two databases in one process would collide
  on one file; or a mandatory file (the open refuses without one)
  — rejected, because a database with no configuration needs must
  open with no setup, as today.
- **OD-4: The library owns a background thread.** *Chosen:* one
  scheduler thread per open `Db`, started by the library itself
  (section 2.1). This supersedes the old "the library spawns no
  threads" stance. *Alternative:* no library thread; background
  work runs only when the host calls an internal maintenance
  entry point. But the public API may not change, so hosts using
  only the public API would get no checkpoints, no truncation,
  and unbounded WAL growth, which contradicts the commission's
  framing of these as database features. Flagged explicitly
  because it reverses a recorded design position.
- **OD-5: Tasks are serialized on one scheduler thread.**
  *Chosen:* checkpoint, vacuum, and the deadlock sweep never run
  concurrently with each other. *Alternative:* one thread per task.
  Concurrency between a checkpoint and a vacuum buys throughput
  the commission explicitly deprioritised, at the cost of
  cross-task invariants neither task's document should have to
  state.
- **OD-6: Text log enablement.** *Chosen:* disabled by default
  (`log.file` empty); the library stays silent unless the
  configuration names a log file. *Alternative:* always write
  `jomodb.log` next to the DB file. Rejected: an embedded library
  creating files its host never asked for is a surprise, and a
  fixed name would collide between two databases in one
  directory.
- **OD-7: Comment-only edits to the public header.** *Chosen for
  now:* apart from the two size constants (whose new values are
  already decided; section 1), `include/jomodb/jomodb.hpp` is not
  edited in this round, so some of its doc comments describe the
  pre-enhancement locking and recovery behaviour (section 1).
  *Alternative:*
  permit comment-only edits to the header — no declaration,
  signature, or semantics changes — to bring those comments back
  in line with the enhanced design. Nothing in the design depends
  on the choice; it is the owner's call whether "the public header
  is unchanged" means the file or the contract.
