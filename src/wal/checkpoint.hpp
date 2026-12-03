#pragma once

// The checkpoint writer (design-mvcc/03 section 4, component map
// in 00-overview.md section 2): runs the checkpoint protocol —
// Begin record, ATT/DPT snapshot, snapshot-page flush, End
// record, meta publish, log truncation — in its two forms:
//
//   kFuzzy — the runtime checkpoint: transactions keep running
//     throughout; the snapshots describe the state at the Begin
//     record and recovery re-examines everything after it
//     against them (04 section 4.1), so nothing needs to stop.
//   kSharp — the degenerate case for quiesced call sites
//     (creation, recovery end, shutdown): flush everything first,
//     so the snapshots the protocol then takes are empty and the
//     redo point is the EndCheckpoint's own LSN.
//
// Step 4 carries the free space map (05-vacuum-and-fsm.md
// section 7): before the End record, the writer appends the
// FSM's entry array as chunked FsmSnapshot records (03 section
// 2.6) and the meta page publish names the chunk set's first
// LSN, so an open can reload the map instead of rebuilding it
// from scratch — the reachability correction runs either way
// and bounds the damage a stale or torn snapshot can do to a
// wasted walk.
//
// The caller serialises checkpoints of one instance against
// each other (DbInner's checkpoint mutex): the protocol's steps
// assume one run at a time.

#include <cstddef>
#include <expected>
#include <string_view>

#include "jomodb/jomodb.hpp"
#include "storage/page.hpp"

namespace jomodb {

struct DbInner;

enum class CheckpointMode { kSharp, kFuzzy };

// What one checkpoint run established — returned for the
// text log line and for tests that pin the truncation behaviour.
struct CheckpointOutcome {
    Lsn begin_lsn = 0;        // the BeginCheckpoint record
    Lsn end_lsn = 0;          // the EndCheckpoint record
    Lsn redo_start_lsn = 0;   // the redo point it certifies
    Lsn log_start_lsn = 0;    // the log start after truncation
    Lsn fsm_snapshot_lsn = 0;  // first FsmSnapshot chunk (0: none)
    std::size_t att_entries = 0;  // transactions in the snapshot
    std::size_t dpt_pages = 0;    // dirty pages in the snapshot
    // A fuzzy run abandoned under 00 section 6.4: the
    // scheduler's stop flag was seen before the End record was
    // appended, so the run stopped cleanly — no End record, no
    // meta publish, no truncation; the durable Begin stands
    // alone, which analysis already tolerates. Only begin_lsn
    // is meaningful in an abandoned outcome. Sharp runs never
    // abandon (creation / recovery end / shutdown must
    // complete).
    bool abandoned = false;
};

// Runs one checkpoint of `mode` over `inner`, following 03
// section 4.1 step by step. `trigger` names why it ran
// ("manual", "interval", "wal_threshold", "sharp") and is only
// used for the text log's start line. On an I/O error the
// checkpoint aborts at the failing step: the sticky-error
// policy applies to WAL failures as everywhere, a DB-file
// failure leaves the previous meta page and the untruncated log
// in place, and no partial work endangers recovery — at worst
// the next checkpoint retries from step 1.
std::expected<CheckpointOutcome, ErrorState> run_checkpoint(
    DbInner& inner, CheckpointMode mode, std::string_view trigger);

}  // namespace jomodb
