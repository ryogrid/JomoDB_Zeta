# TODO-ENHANCE — mvcc-and-super-enhance

Enhancement round on branch `mvcc-and-super-enhance` (base: master
b408a39a; the branch was re-cut from master on 2026-12-03 at Ryo's
instruction — its first incarnation pointed at the openrouter-lene line).

## Ground rules (from the commission)

- The public embedded API (`include/jomodb/jomodb.hpp`) stays unchanged,
  except the size-limit constants (see the next rule).
- Keys and values are byte arrays. The maximum size of each is
  10 GB by default and changeable through the config file (owner's
  correction, 2026-12-03). This supersedes the old in-page limits
  (key 1,024 B; value 1,978 B guaranteed) and the OD-1 decision:
  overflow storage for oversized keys and values is now required.
- The library's memory use by transactions is capped by a soft limit
  over the SUM of all transactions' working memory, changeable
  through the config file (owner, 2026-12-03; default chosen by
  Muse: 256 MiB). Exceeding the limit spills transaction data to
  disk instead of failing the transaction.
- Concurrency control becomes MVCC combined with 2PL, with deadlock
  detection. The WAL/recovery becomes ARIES (with an active transaction
  table). The log is truncated; checkpoints write full page images (FPI);
  a meta page persists restart information so startup never rescans the
  whole log; a free space map is maintained; vacuum and checkpoints run
  on a background schedule.
- Embedded only (decided 2026-12-03): no server mode and no Redis wire
  protocol. The library still reads a config file with shipped defaults
  and can write a human-readable text log file (separate from the WAL).
- Readability over performance. Thorough, clear comments. C++23,
  standard library + STL only in principle; no discouraged classical C++
  features. Source files are organised in a hierarchical directory layout.
- Design documents (English Markdown) live in `design-mvcc/`.
- Every design batch and every implementation batch gets an independent
  agent review before commit. Commit + push at each small task boundary.

## Phase D — design (`design-mvcc/`)

- [x] D1 `design-mvcc/00-overview.md` — architecture, source layout,
      config file, text log, background scheduler framework
- [x] D2 `design-mvcc/01-mvcc-2pl.md` — version storage, visibility,
      2PL integration, write/write and read/write conflict rules
- [x] D3 `design-mvcc/02-deadlock-detection.md` — wait-for graph,
      detection cycle, victim selection, interaction with lock timeouts
- [x] D4 `design-mvcc/03-wal-checkpoint-meta.md` — WAL record set, FPI,
      checkpoint protocol, log truncation rule, meta page format and the
      fast-restart path
- [x] D5 `design-mvcc/04-aries-recovery.md` — analysis (ATT/DPT), redo,
      undo with CLR, restart cases incl. crash during recovery
- [x] D6 `design-mvcc/05-vacuum-and-fsm.md` — free space map structure
      and persistence, vacuum algorithm and scheduling
- [ ] D7 (dropped 2026-12-03) server/RESP design — removed at Ryo's
      instruction; the system stays an embedded library
- [x] D8 Design review by an independent agent; findings applied

## Phase D2 — design revision for configurable sizes (2026-12-03)

- [x] D2-1 `design-mvcc/06-overflow-storage.md` — overflow storage for
      oversized keys and values (index representation of huge keys,
      overflow chains, WAL/FPI/vacuum interaction)
- [x] D2-2 Revise 00 (limits framing; config keys for max key/value
      size) and 01 (cell format and capacity sections; OD-1 superseded)
- [x] D2-3 Revise 03 (WAL records for overflow pages; logging of very
      large values) and 05 (vacuum/FSM for overflow chains)
- [x] D2-4 `design-mvcc/07-memory-limit-and-spill.md` — transaction
      memory accounting (sum over all transactions), the soft limit,
      and the spill-out mechanism; config key added to 00's registry
- [x] D2-5 Review of the revision; findings applied
- [x] Config implementation gains the size keys and the memory-limit
      key (Phase 0 follow-up)

## Phase 0 — groundwork

- [x] Reorganise `src/` into hierarchical directories per D1, keeping the
      build green (ctest 20/20) at every step
- [x] Config file loader with the shipped default config
- [x] Text logger (levels, rotation policy per D1)

## Phase 1 — WAL and recovery (ARIES)

- [x] WAL record set per D4 (incl. FPI and checkpoint records)
- [x] Meta page: format, update points, double-write/torn-write safety
- [x] Checkpoint implementation with FPI; log truncation after checkpoint
- [x] ARIES recovery per D5: analysis building ATT/DPT from the meta
      page + the retained log tail only; redo; undo with CLR
- [x] Restart tests: graceful, crash, crash during recovery, torn meta

## Phase 2 — MVCC + 2PL + deadlock detection

- [x] Version storage and visibility per D2
- [x] Transaction memory accounting + spill-out per D2-4
- [x] Lock manager rework: 2PL over versioned entries per D2
- [x] Deadlock detector per D3 (background + on-wait checks)
- [x] Concurrency tests: snapshot reads, write conflicts, deadlock cycles

## Phase 3 — FSM, vacuum, scheduler

- [x] Free space map per D6 (in-memory + persisted)
- [x] Vacuum per D6 (version garbage collection bounded by oldest
      active snapshot)
- [x] Background scheduler running checkpoint and vacuum per D1/D6

## Phase 4 — finish

- [x] README.md updated (concise; new features, config)
- [x] Full gates: ctest all green on Linux; new suites for Phases 1–3
- [x] Final independent review of the whole branch diff

## Streaming API (design-mvcc/08, commissioned 2026-12-04)

- [x] Design doc `design-mvcc/08-streaming-api.md`, independently
      reviewed and revised; cross-references in 00/01/06/07
- [x] Public API: `Tx::stream_put` / `stream_get` /
      `stream_scan_range`, `PutStream` / `GetStream` /
      `ScanStream`, one open stream per transaction
- [x] Streamed overflow chains: flags bit 1, cumulative
      total-length fields, one-page publication lag, no new
      WAL record type; `free_chain` / vacuum `enumerate_chain`
      page-count bound for bit-1 chains
- [x] Chain-resident staged entries; `finish()` deferral
      behind an unapplied staged entry; commit-path
      installation in operation order
- [x] Scan streams: locator + re-descent cursor, frozen
      at-open overlay, operation ticket held for the stream's
      life, in-range write refusal
- [x] Test suite `tests/stream_test.cpp` covering 08 section
      8 items 1–17; full ctest green in Debug and ASan/UBSan
      builds
