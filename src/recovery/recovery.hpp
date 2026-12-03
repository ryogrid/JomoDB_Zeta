#pragma once

// ARIES recovery (design-mvcc/04-aries-recovery.md), run inside
// Db::open before the Db is returned:
//
//   analysis — one forward scan of the retained log, starting
//     from the newest usable EndCheckpoint (the one the meta page
//     names, or the newest the scan finds), building the active
//     transaction table (ATT) and the dirty page table (DPT) and
//     finding the end of the valid prefix (the torn tail after it
//     is ignored; new appends resume there). Pure: it reads
//     through a LogReader and changes nothing, so the test suites
//     can drive it directly.
//   redo — repeats history from the DPT's minimum recLSN,
//     applying every Update/CLR/PageImage the pageLSN test
//     admits, repairing torn pages from PageImages (03 section
//     3.2). A torn page with no usable PageImage is
//     Error::Corrupt.
//   undo — reconstructs each loser record's key-level effect
//     by replaying its page's records (built over an undo-aware
//     range reaching back to the losers' first records, below
//     redo's start) from the oldest anchor — the pre-redo disk
//     image or a PageImage — then walks the losers' record
//     chains in globally descending undoNextLSN order, applying
//     the reconstructed before-images through the tree and
//     appending the CLRs those tree operations produce (see
//     recovery.cpp), then Abort (when the transaction has
//     none) and End for each loser, and the missing End for
//     each transaction that was Committing.
//   finally a recovery-end checkpoint (DbInner::take_checkpoint)
//     makes the recovered state the new restart point.
//
// A crash during recovery is harmless: undo's CLRs make every
// partial undo resumable by the next open's identical pass
// (04 section 7).

#include <cstdint>
#include <map>
#include <optional>
#include <utility>

#include "jomodb/jomodb.hpp"
#include "wal/log_manager.hpp"
#include "wal/log_record.hpp"
#include "storage/meta_page.hpp"
#include "storage/page.hpp"

namespace jomodb {

struct DbInner;

// One ATT entry as analysis leaves it (04 section 3).
struct TxAttState {
    AttStatus status = AttStatus::kRunning;
    Lsn first_lsn = 0;      // first record of the transaction
    Lsn last_lsn = 0;       // most recent record of the transaction
    // The next record undo must process: for a Running transaction
    // its last record; for an Aborting one, the undoNextLSN the
    // last CLR (or the Abort record's prevLSN) dictates.
    Lsn undo_next_lsn = 0;
};

// The result of the analysis pass.
struct LogAnalysis {
    // Offset just past the last valid record of the scanned
    // range; new appends resume here, overwriting the torn tail.
    Lsn valid_log_end = 0;
    // Where the analysis scan (last) began: the
    // beginCheckpointLSN of the EndCheckpoint the pass started
    // from — or of the newer one it restarted from, per the
    // restart rule of 04 section 4.2 — or the retained log's
    // first LSN when there was none (04 section 2). The restart
    // tests observe this to pin the fast-restart property: with
    // a checkpoint present it is never the log start of a long
    // log.
    Lsn scan_start_lsn = 0;
    // Redo's starting LSN: the minimum recLSN over the DPT, or
    // the newest EndCheckpoint's own LSN when the DPT is empty.
    Lsn redo_start_lsn = 0;
    // The newest EndCheckpoint adopted during the pass (its own
    // LSN), or 0 when the retained log holds none.
    Lsn last_checkpoint_end_lsn = 0;
    TxId max_tx_id = 0;
    // The clean-shutdown fast path (03 section 6.3, 04 section
    // 8): the meta page's flag was set, the log stream still ends
    // exactly where shutdown left it, and the EndCheckpoint it
    // names has empty ATT and DPT snapshots — recovery is skipped
    // entirely and only the seeding facts are reported.
    bool fast_path = false;
    std::map<TxId, TxAttState> att;
    std::map<PageId, Lsn> dpt;  // page -> recLSN
};

// The analysis pass of 04 section 2–3. `meta` is the restart
// state the open loaded (the selected meta copy, or the ladder's
// reconstruction). Returns Error::Corrupt when the meta page and
// the retained log contradict each other (the checkpoint the
// meta page names has been truncated away, or the valid prefix
// ends before reaching it).
std::expected<LogAnalysis, ErrorState> analyze_log(const LogReader& reader,
                                                   const MetaPage& meta);

// The both-meta-copies-invalid ladder of 03 section 6.5: scan the
// retained segments for the newest EndCheckpoint in the valid
// prefix. On success returns its LSN and the decoded record; the
// caller reconstructs the restart state from it. std::nullopt
// when the retained log holds no EndCheckpoint at all — the
// ladder then has nothing to stand on and the open fails with
// Error::Corrupt.
std::expected<std::optional<std::pair<Lsn, LogRecord>>, ErrorState>
find_last_end_checkpoint(const LogReader& reader);

// What one run_recovery pass did, reported to the caller for
// the text-log recovery summary of 00 section 5.3.
struct RecoveryResult {
    // Records redo actually applied: a record counts when the
    // pageLSN test admitted it and its image/spans were
    // installed (records the test skipped — already reflected
    // in the page — do not count).
    std::uint64_t redo_count = 0;
    // Loser transactions whose undo the pass completed (the
    // ATT entries analysis left in Running or Aborting).
    std::uint64_t undo_count = 0;
};

// Redo + undo + the recovery-end checkpoint, against a
// constructed DbInner whose log manager starts at
// analysis.valid_log_end. Not called on the fast path.
std::expected<RecoveryResult, ErrorState> run_recovery(
    DbInner& inner, const LogReader& reader, const LogAnalysis& analysis);

}  // namespace jomodb
