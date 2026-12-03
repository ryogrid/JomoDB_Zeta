// The checkpoint protocol of design-mvcc/03 section 4.1,
// implemented once for both its forms (see checkpoint.hpp).
// The steps below are numbered as the design numbers them.

#include "wal/checkpoint.hpp"

#include <algorithm>
#include <chrono>
#include <string>
#include <utility>
#include <vector>

#include "core/db_inner.hpp"
#include "storage/free_space_map.hpp"
#include "storage/meta_page.hpp"

namespace jomodb {
namespace {

template <typename T, typename U>
std::expected<T, ErrorState> fail_like(const std::expected<U, ErrorState>& r) {
    return std::unexpected(r.error());
}

}  // namespace

std::expected<CheckpointOutcome, ErrorState> run_checkpoint(
    DbInner& inner, CheckpointMode mode, std::string_view trigger) {
    const auto started = std::chrono::steady_clock::now();
    inner.text_log().info(
        "checkpoint", "start (trigger=" + std::string(trigger) + ")");
    // Every failure exit reports to the text log once, at ERROR,
    // and returns the error: which steps are safe to leave
    // half-done is argued per step below and in 03 section 4.1.
    auto fail = [&](const ErrorState& error)
        -> std::expected<CheckpointOutcome, ErrorState> {
        inner.text_log().error(
            "checkpoint",
            "failed (trigger=" + std::string(trigger) +
                ") error=" + to_string(error.error));
        return std::unexpected(error);
    };

    if (mode == CheckpointMode::kSharp) {
        // The degenerate case: with no transaction active and no
        // appends in flight (the callers' precondition), flushing
        // everything first makes the snapshots taken below
        // truthfully empty. The protocol then runs unchanged —
        // if the precondition were ever violated, the snapshots
        // would simply describe reality and the checkpoint would
        // still be a correct fuzzy one.
        auto flushed = inner.pool.flush_all();
        if (!flushed) return fail(flushed.error());
        auto synced = inner.disk.sync_db();
        if (!synced) return fail(synced.error());
    }

    // Step 1 — Begin. Append the BeginCheckpoint record and flush
    // the WAL through it; its LSN B is the point the snapshot
    // describes and the point analysis will restart from.
    LogRecord begin;
    begin.type = LogRecordType::kBeginCheckpoint;
    const std::size_t begin_size = encode_log_record(begin).size();
    auto begin_lsn = inner.append_log_record(begin);
    if (!begin_lsn) return fail(begin_lsn.error());
    const Lsn B = begin_lsn.value();
    auto begin_flushed = inner.log.flush_up_to(B + begin_size);
    if (!begin_flushed) return fail(begin_flushed.error());

    // The abandonment rule of 00 section 6.4, for the FUZZY form
    // only: between steps, a set scheduler stop flag ends the
    // run cleanly — the FPI and page writes already done are
    // ordinary WAL-protected writes, and a Begin with no End is
    // a shape analysis already tolerates (a crash between the
    // two records leaves exactly that). Once the End record is
    // appended the run no longer polls: meta publish and
    // truncation follow, short and bounded, as section 6.4
    // prescribes. Sharp runs (creation, recovery end, shutdown)
    // never poll — shutdown's own checkpoint runs AFTER the
    // stop flag is set and must complete.
    const bool may_abandon = mode == CheckpointMode::kFuzzy;
    auto stop_poll = [&]() {
        return may_abandon && inner.scheduler().stop_requested();
    };
    auto abandon = [&]() -> std::expected<CheckpointOutcome, ErrorState> {
        inner.text_log().info(
            "checkpoint",
            "abandoned (scheduler stop requested before the End "
            "record; trigger=" +
                std::string(trigger) + ")");
        CheckpointOutcome outcome;
        outcome.begin_lsn = B;
        outcome.abandoned = true;
        return outcome;
    };
    if (stop_poll()) return abandon();

    // Step 2 — Snapshot the ATT and the DPT, just after the
    // Begin record. The ATT copy is taken under the append mutex
    // DbInner maintains it with, so it is consistent with the
    // log prefix at B (see DbInner::append_log_record); the DPT
    // copy under the buffer pool's mutex. Transactions and dirty
    // pages that arrive after this moment are not in the
    // snapshot and do not need to be: analysis re-examines every
    // record from B forward against it.
    const std::vector<AttEntry> att = inner.att_snapshot();
    const std::vector<std::pair<PageId, Lsn>> dpt_pairs =
        inner.pool.snapshot_dirty_pages();
    const PageId root_at_snapshot = inner.root_page_id();
    const std::uint64_t page_count_at_snapshot = inner.page_count();
    if (stop_poll()) return abandon();

    // Step 3 — Flush exactly the snapshot's dirty pages, then
    // fsync the DB file. A page first dirtied after the snapshot
    // is neither flushed here nor in the snapshot; its first
    // record sits above B, so analysis accounts for it from the
    // scan. A snapshot page whose write-back races this flush
    // (an eviction in flight) keeps its snapshot recLSN in the
    // EndCheckpoint, so redo replays its records from there
    // regardless — the truncation bound computed below is what
    // keeps that safe. Commits are not blocked by any of this:
    // page write-back honours the WAL rule per page, as always,
    // and the only WAL flush the protocol waits on is step 4's.
    std::vector<PageId> dpt_page_ids;
    dpt_page_ids.reserve(dpt_pairs.size());
    for (const auto& [page_id, rec_lsn] : dpt_pairs) {
        dpt_page_ids.push_back(page_id);
    }
    auto pages_flushed = inner.pool.flush_pages(dpt_page_ids);
    if (!pages_flushed) return fail(pages_flushed.error());
    auto db_synced = inner.disk.sync_db();
    if (!db_synced) return fail(db_synced.error());
    if (stop_poll()) return abandon();

    // Step 4, first half — the FsmSnapshot chunks (03 section
    // 2.6, 05 section 7): the FSM's entry array, split into
    // chunks over contiguous PageID ranges from the first tree
    // page, each appended as its own record immediately before
    // the End record it belongs to. The first chunk's LSN names
    // the set; step 5 publishes it in the meta page. The array
    // is read now, at emission time: under a fuzzy checkpoint
    // the FSM moves like the ATT does, and the open-time
    // correction makes any staleness harmless — the snapshot
    // is an optimisation, never a correctness input.
    // Truncation accounting: the chunks are appended after this
    // checkpoint's Begin record B, and the bound computed below
    // never exceeds B, so the set always survives its own
    // checkpoint's truncation. A later checkpoint truncates past
    // the set only after its own meta publish — fsynced before
    // any unlink — has named a newer snapshot; and even a stale
    // name degrades to the rebuild, never to wrong data.
    //
    // Skew note: the entry array is read HERE, at step 4, while
    // the End record below carries step 2's root and page
    // count. A page allocated between the two steps can
    // therefore appear in the snapshot beyond the End record's
    // page count (and a page freed in between can be missing).
    // This is benign by construction: the meta publish names
    // the chunk set beside the End record's own facts, the
    // loader accepts a set covering at most the meta page's
    // page count (03 section 2.6), and the open-time rebuild
    // re-derives every entry from the reachable pages either
    // way — the snapshot only ever saves the rebuild work, it
    // never overrides it.
    const std::vector<FsmEntry> fsm_entries = inner.fsm().entries();
    const std::vector<FsmChunkData> fsm_chunks = split_fsm_snapshot(
        fsm_entries, kFirstTreePageId,
        fsm_snapshot_entries_per_chunk(inner.log.segment_size()));
    Lsn fsm_snapshot_lsn = 0;
    for (std::size_t i = 0; i < fsm_chunks.size(); ++i) {
        if (stop_poll()) return abandon();
        LogRecord chunk;
        chunk.type = LogRecordType::kFsmSnapshot;
        chunk.chunk_index = static_cast<std::uint32_t>(i);
        chunk.chunk_count =
            static_cast<std::uint32_t>(fsm_chunks.size());
        chunk.final_chunk = i + 1 == fsm_chunks.size();
        chunk.fsm_first_page_id = fsm_chunks[i].first_page_id;
        chunk.fsm_entries.reserve(fsm_chunks[i].entries.size());
        for (const FsmEntry& entry : fsm_chunks[i].entries) {
            chunk.fsm_entries.push_back(FsmSnapshotEntry{
                entry.free_bytes, entry.garbage_bytes,
                static_cast<std::uint8_t>(entry.kind),
                static_cast<std::uint8_t>(entry.state)});
        }
        auto chunk_lsn = inner.append_log_record(chunk);
        if (!chunk_lsn) return fail(chunk_lsn.error());
        if (i == 0) fsm_snapshot_lsn = chunk_lsn.value();
    }

    // Step 4, second half — End. The EndCheckpoint carries the
    // snapshot and the redo point — the minimum recLSN over the
    // DPT, or, for an empty DPT, the EndCheckpoint's own LSN,
    // which append_end_checkpoint fills in atomically with the
    // append. The WAL flush through the End record is the one
    // point where the checkpoint waits on the log: the
    // checkpoint is not complete until the certificate is
    // durable — and that same flush is what makes the FsmSnapshot
    // chunks above durable with it.
    LogRecord end;
    end.type = LogRecordType::kEndCheckpoint;
    end.begin_checkpoint_lsn = B;
    end.root_page_id = root_at_snapshot;
    end.page_count = page_count_at_snapshot;
    end.att = att;
    end.dpt.reserve(dpt_pairs.size());
    Lsn redo_start = 0;
    for (const auto& [page_id, rec_lsn] : dpt_pairs) {
        end.dpt.push_back(DptEntry{page_id, rec_lsn});
        redo_start = redo_start == 0 ? rec_lsn
                                     : std::min(redo_start, rec_lsn);
    }
    end.redo_start_lsn = redo_start;  // 0 when the DPT is empty
    const std::size_t end_size = encode_log_record(end).size();
    // The last abandonment point (00 section 6.4): once the End
    // record is appended, the run completes — meta publish and
    // truncation are short and bounded — so nothing below this
    // line polls the stop flag.
    if (stop_poll()) return abandon();
    auto end_lsn = inner.append_end_checkpoint(end);
    if (!end_lsn) return fail(end_lsn.error());
    const Lsn E = end_lsn.value();
    if (end.dpt.empty()) redo_start = E;
    auto end_flushed = inner.log.flush_up_to(E + end_size);
    if (!end_flushed) return fail(end_flushed.error());

    // The checkpoint is complete: E is a durable certificate.
    // Advance the FPI reference point (03 section 3.1) before
    // publishing, exactly as the previous sharp implementation
    // did.
    inner.note_checkpoint_end(E);

    // The truncation bound of 03 section 5.1, from THIS
    // checkpoint's snapshot: redo needs nothing below the redo
    // point, undo of a snapshot transaction walks back to its
    // first record, and analysis restarts at B itself.
    Lsn bound = std::min(redo_start, B);
    for (const AttEntry& entry : att) {
        bound = std::min(bound, entry.first_lsn);
    }

    // Step 5 — Publish the meta page with the new log start the
    // truncation is about to produce (computed, not guessed:
    // LogManager::log_start_for_bound). The publish's fsync is
    // what licenses step 6's unlinks. A failure here aborts the
    // checkpoint before any truncation; the EndCheckpoint above
    // still stands for recovery (03 section 4.1).
    const Lsn log_start_candidate = inner.log.log_start_for_bound(bound);
    auto published = inner.publish_checkpoint_meta(
        E, redo_start, log_start_candidate, fsm_snapshot_lsn);
    if (!published) return fail(published.error());

    // Step 6 — Truncate below the bound, and sync the directory
    // (inside truncate_below) so the unlinks themselves are
    // durable. A crash mid-step is one of the cases 03 section
    // 5.3 enumerates: the durable meta page already names the
    // new log start, and segments below it that survive are
    // simply never read.
    auto new_log_start = inner.log.truncate_below(bound);
    if (!new_log_start) return fail(new_log_start.error());

    CheckpointOutcome outcome;
    outcome.begin_lsn = B;
    outcome.end_lsn = E;
    outcome.redo_start_lsn = redo_start;
    outcome.log_start_lsn = new_log_start.value();
    outcome.fsm_snapshot_lsn = fsm_snapshot_lsn;
    outcome.att_entries = att.size();
    outcome.dpt_pages = dpt_pairs.size();
    const auto duration_ms =
        std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now() - started)
            .count();
    inner.text_log().info(
        "checkpoint",
        "done att_entries=" + std::to_string(outcome.att_entries) +
            " dpt_pages=" + std::to_string(outcome.dpt_pages) +
            " fsm_snapshot_lsn=" + std::to_string(fsm_snapshot_lsn) +
            " redo_start_lsn=" + std::to_string(redo_start) +
            " wal_truncated_to=" + std::to_string(outcome.log_start_lsn) +
            " duration_ms=" + std::to_string(duration_ms));
    return outcome;
}

}  // namespace jomodb
