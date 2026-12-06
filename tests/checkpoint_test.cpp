// Checkpoint tests for the enhanced design (design-mvcc/03
// sections 4 and 5, 00 sections 4 and 5.3):
//
//   - the fuzzy checkpoint component runs while transactions
//     run (driven by the scheduler's WAL threshold trigger and
//     by synchronous run_task_now calls, 00 section 6), and a
//     crash afterwards recovers exactly the committed model,
//     with analysis starting at the checkpoint's Begin record;
//   - log truncation actually unlinks whole segments below the
//     bound, and the meta page's log start advances to match;
//   - a long in-flight transaction pins truncation at its first
//     LSN: the segment holding its first record survives every
//     checkpoint until the transaction ends;
//   - the FPI reference point (03 section 3.1): a runtime
//     checkpoint advances last_checkpoint_end_lsn, so a page
//     whose stamp predates the runtime checkpoint — but postdates
//     the previous one — earns a fresh PageImage on its next
//     modification, while a page modified after the last
//     completed checkpoint earns none until the next checkpoint
//     completes;
//   - configuration wiring: the segment size from a config file
//     is recorded in a new database's meta page, a mismatched
//     size on reopen is an error, sibling `.conf` discovery
//     works, the text log carries the open / checkpoint /
//     shutdown lines, and the REPL's --config option loads.
//
// Plain main() + checks, in the style of the other suites.

#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <functional>
#include <map>
#include <optional>
#include <string>
#include <system_error>
#include <thread>
#include <vector>

#include <fcntl.h>
#include <unistd.h>

#include "common/config.hpp"
#include "core/db_inner.hpp"
#include "storage/file.hpp"
#include "jomodb/jomodb.hpp"
#include "storage/meta_page.hpp"
#include "storage/page.hpp"
#include "wal/log_manager.hpp"
#include "wal/log_record.hpp"
#include "recovery/recovery.hpp"
#include "test_cleanup.hpp"

namespace {

int failures = 0;

#define CHECK(cond)                                                     \
    do {                                                                \
        if (!(cond)) {                                                  \
            std::fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__,          \
                         __LINE__, #cond);                              \
            ++failures;                                                 \
        }                                                               \
    } while (0)

using namespace jomodb;

std::string scratch_path(const char* name) {
    return "/tmp/jomodb-checkpoint-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    jomodb_test::remove_db_files(base);
    ::unlink((base + ".conf").c_str());
    ::unlink((base + ".test.conf").c_str());
    ::unlink((base + ".log").c_str());
}

std::span<const std::byte> bytes_of(std::string_view s) {
    return std::as_bytes(std::span<const char>(s.data(), s.size()));
}

std::string string_of(const std::vector<std::byte>& v) {
    return {reinterpret_cast<const char*>(v.data()), v.size()};
}

void commit_kv(Db& db, const std::string& key, const std::string& val) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return;
    CHECK(tx.value().put(key, bytes_of(val)).has_value());
    CHECK(tx.value().commit().has_value());
}

std::optional<std::string> committed_get(Db& db, const std::string& key) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return std::nullopt;
    auto value = tx.value().get(key);
    std::optional<std::string> out;
    if (value) {
        out = string_of(value.value());
    } else {
        CHECK(value.error().error == Error::NotFound);
    }
    CHECK(tx.value().commit().has_value());
    return out;
}

std::map<std::string, std::string> scan_all(Db& db) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    std::map<std::string, std::string> out;
    if (!tx) return out;
    auto entries = tx.value().scan_range("", "");
    CHECK(entries.has_value());
    if (entries) {
        for (const auto& e : entries.value()) {
            out[e.key] = string_of(e.value);
        }
    }
    CHECK(tx.value().commit().has_value());
    return out;
}

void write_text_file(const std::string& path, const std::string& text) {
    auto file = File::open(path, O_RDWR | O_CREAT | O_TRUNC);
    CHECK(file.has_value());
    if (!file) return;
    CHECK(file.value()
              .write_at(0, std::as_bytes(std::span<const char>(
                               text.data(), text.size())))
              .has_value());
    file.value().close();
}

std::string read_text_file(const std::string& path) {
    auto file = File::open(path, O_RDONLY);
    if (!file) return {};
    auto size = file.value().size();
    if (!size) return {};
    std::vector<std::byte> bytes(size.value());
    if (!bytes.empty()) {
        if (!file.value().read_at(0, bytes).has_value()) return {};
    }
    file.value().close();
    return {reinterpret_cast<const char*>(bytes.data()), bytes.size()};
}

bool exists(const std::string& path) {
    return ::access(path.c_str(), F_OK) == 0;
}

// Since the scheduler round (00 section 6), checkpoints run
// on the scheduler thread, driven by its interval /
// WAL-threshold triggers — no commit runs one synchronously
// any more. Scenarios that used to rely on a checkpoint inside
// every commit now WAIT for the scheduler's checkpoints
// instead: every completed checkpoint writes exactly one
// "[checkpoint] done" line to the text log (after its End
// record is durable and the meta page published), so counting
// those lines in the log file is a precise, race-free
// completion signal.
int count_occurrences(const std::string& text,
                      const std::string& needle) {
    int count = 0;
    std::size_t pos = 0;
    while ((pos = text.find(needle, pos)) != std::string::npos) {
        ++count;
        pos += needle.size();
    }
    return count;
}

int checkpoints_done(const std::string& log_path) {
    return count_occurrences(read_text_file(log_path),
                             "[checkpoint] done");
}

// Polls until at least `at_least` checkpoints have completed
// (their done lines are in the text log) or the deadline
// passes; returns the final count.
int wait_checkpoints_done(const std::string& log_path, int at_least,
                          int timeout_ms = 30000) {
    const auto deadline = std::chrono::steady_clock::now() +
                          std::chrono::milliseconds(timeout_ms);
    int count = checkpoints_done(log_path);
    while (count < at_least &&
           std::chrono::steady_clock::now() < deadline) {
        std::this_thread::sleep_for(std::chrono::milliseconds(10));
        count = checkpoints_done(log_path);
    }
    return count;
}

// Waits until a checkpoint completes after a fresh trigger:
// the caller's `nudge` appends at least one record (arming the
// threshold trigger), and the helper watches the done count,
// repeating the nudge until a completion lands after one. A
// plain snapshot-and-wait is NOT sufficient: the completion it
// waits for may already have happened before the snapshot —
// consuming every append so far into its base — after which
// nothing appends and no further checkpoint is ever triggered.
// A completion observed after a nudge, in contrast, is
// guaranteed fresh: it either began after the nudge's appends
// or was in flight across them and consumed them into its
// snapshots.
bool wait_next_checkpoint(const std::string& log_path,
                          const std::function<void()>& nudge) {
    const int before = checkpoints_done(log_path);
    for (int attempt = 0; attempt < 50; ++attempt) {
        nudge();
        const auto deadline = std::chrono::steady_clock::now() +
                              std::chrono::milliseconds(3000);
        while (std::chrono::steady_clock::now() < deadline) {
            if (checkpoints_done(log_path) > before) return true;
            std::this_thread::sleep_for(std::chrono::milliseconds(10));
        }
    }
    return false;
}

// Waits until the done count has been stable for `quiet_ms`:
// no checkpoint is then in flight (a run in flight completes
// within a fraction of that window at these loads, writing its
// done line and resetting the clock) and none will start (no
// appends are being made, so the threshold trigger stays
// quiet). File copies taken after this wait are consistent
// snapshots: the meta page in the copy names exactly the last
// checkpoint whose records the copied log holds.
int wait_checkpoints_quiet(const std::string& log_path, int quiet_ms) {
    int last = checkpoints_done(log_path);
    auto last_change = std::chrono::steady_clock::now();
    const auto overall =
        last_change + std::chrono::milliseconds(30000);
    while (std::chrono::steady_clock::now() < overall) {
        std::this_thread::sleep_for(std::chrono::milliseconds(50));
        const int count = checkpoints_done(log_path);
        if (count != last) {
            last = count;
            last_change = std::chrono::steady_clock::now();
        } else if (std::chrono::steady_clock::now() - last_change >=
                   std::chrono::milliseconds(quiet_ms)) {
            return last;
        }
    }
    return last;
}

std::string segment_path(const std::string& base, int index) {
    char suffix[32];
    std::snprintf(suffix, sizeof suffix, ".wal.%010d", index);
    return base + suffix;
}

// The indices of the segment files that currently exist, in
// order. Truncation unlinks whole early segments, so the run
// does NOT necessarily start at 1 — enumerate the directory
// rather than probing upward from 1.
std::vector<int> segment_indices(const std::string& base) {
    std::vector<int> out;
    const std::filesystem::path db_path(base);
    const std::string prefix = db_path.filename().string() + ".wal.";
    const std::filesystem::path dir = db_path.parent_path().empty()
                                          ? std::filesystem::path(".")
                                          : db_path.parent_path();
    std::error_code ec;
    for (const auto& entry : std::filesystem::directory_iterator(dir, ec)) {
        const std::string name = entry.path().filename().string();
        if (name.size() == prefix.size() + 10 &&
            name.compare(0, prefix.size(), prefix) == 0) {
            out.push_back(std::stoi(name.substr(prefix.size())));
        }
    }
    std::sort(out.begin(), out.end());
    return out;
}

std::vector<std::string> segment_files(const std::string& base) {
    std::vector<std::string> out;
    for (const int index : segment_indices(base)) {
        out.push_back(segment_path(base, index));
    }
    return out;
}

void copy_db_files(const std::string& base, const std::string& copy) {
    write_text_file(copy, read_text_file(base));
    int i = 1;
    for (const std::string& segment : segment_files(base)) {
        write_text_file(segment_path(copy, i++), read_text_file(segment));
    }
}

// The meta selection an open would make (both copies read raw).
MetaSelection read_meta_selection(const std::string& db_path) {
    auto read_copy = [&](PageId id) {
        auto file = File::open(db_path, O_RDONLY);
        PageImage image{};
        if (file) {
            auto read = file.value().read_at(id * kPageSize, image);
            (void)read;
            file.value().close();
        }
        return image;
    };
    return select_meta_page(read_copy(kMetaCopyAPageId),
                            read_copy(kMetaCopyBPageId));
}

// Every record of the retained log, in LSN order.
std::vector<std::pair<Lsn, LogRecord>> scan_log(
    const std::string& base, std::uint64_t segment_size) {
    std::vector<std::pair<Lsn, LogRecord>> out;
    auto reader = LogReader::open(base, segment_size);
    CHECK(reader.has_value());
    if (!reader) return out;
    auto scanner = reader.value().scanner_from(reader.value().first_lsn());
    for (;;) {
        auto item = scanner.next();
        CHECK(item.has_value());
        if (!item || !item.value()) break;
        out.emplace_back(item.value()->lsn,
                         std::move(item.value()->decoded.record));
    }
    return out;
}

// ----------------------------------------------------------------
// The component's direct entry point on a quiesced instance:
// the outcome is coherent (empty snapshots, redo point = the
// EndCheckpoint itself) and the meta page is republished with
// the new checkpoint.
// ----------------------------------------------------------------
void direct_checkpoint_entry() {
    const std::string base = scratch_path("direct");
    cleanup(base);
    auto inner = DbInner::create(base, Options{.frame_count = 16});
    CHECK(inner.has_value());
    if (!inner) return;
    DbInner& db = *inner.value();
    const Lsn created_ckpt = db.meta_snapshot().last_checkpoint_lsn;
    CHECK(created_ckpt != 0);
    auto outcome = db.run_checkpoint();
    CHECK(outcome.has_value());
    if (outcome) {
        CHECK(outcome.value().begin_lsn > created_ckpt);
        CHECK(outcome.value().end_lsn > outcome.value().begin_lsn);
        CHECK(outcome.value().att_entries == 0);
        CHECK(outcome.value().dpt_pages == 0);
        CHECK(outcome.value().redo_start_lsn == outcome.value().end_lsn);
        CHECK(outcome.value().log_start_lsn == 0);
        CHECK(db.meta_snapshot().last_checkpoint_lsn ==
              outcome.value().end_lsn);
        CHECK(db.last_checkpoint_end_lsn() == outcome.value().end_lsn);
    }
    // A second run immediately after also completes.
    auto again = db.run_checkpoint();
    CHECK(again.has_value());
    CHECK(db.shutdown().has_value());
    cleanup(base);
}

// ----------------------------------------------------------------
// Fuzzy checkpoints under concurrent write load. The config's
// WAL threshold (1 byte) keeps the scheduler's checkpoint task
// firing while the writer threads transact, so checkpoints
// constantly snapshot ATT/DPT state under load. The committed
// model must survive a crash (files copied while the database
// is open), and analysis of the frozen copy must start at the
// named checkpoint's Begin record.
// ----------------------------------------------------------------
void fuzzy_checkpoint_under_load() {
    const std::string base = scratch_path("load");
    const std::string copy = scratch_path("load-copy");
    cleanup(base);
    cleanup(copy);
    const std::string conf = base + ".test.conf";
    const std::string log_path = base + ".log";
    write_text_file(conf,
                    "checkpoint.interval_seconds = 0\n"
                    "checkpoint.wal_threshold_bytes = 1\n"
                    "log.file = " +
                        log_path + "\n");

    constexpr int kThreads = 4;
    constexpr int kKeysPerThread = 20;
    constexpr int kRounds = 30;
    std::map<std::string, std::string> model;
    {
        auto db = Db::open_with_options(base, Options{.config_path = conf});
        CHECK(db.has_value());
        if (!db) return;
        std::vector<std::thread> threads;
        for (int t = 0; t < kThreads; ++t) {
            threads.emplace_back([&, t] {
                for (int r = 0; r < kRounds; ++r) {
                    char key[32];
                    std::snprintf(key, sizeof key, "t%dk%02d", t,
                                  r % kKeysPerThread);
                    commit_kv(db.value(), key,
                              "v" + std::to_string(r));
                }
            });
        }
        for (auto& thread : threads) thread.join();
        // Each key's final value is its thread's last round that
        // touched it (disjoint keys per thread, sequential
        // commits within a thread).
        for (int t = 0; t < kThreads; ++t) {
            for (int j = 0; j < kKeysPerThread; ++j) {
                const int last = j + kKeysPerThread < kRounds
                                     ? j + kKeysPerThread
                                     : j;
                char key[32];
                std::snprintf(key, sizeof key, "t%dk%02d", t, j);
                model[key] = "v" + std::to_string(last);
            }
        }
        CHECK(scan_all(db.value()) == model);
        // Wait until at least three runtime checkpoints have
        // completed on top of the creation one (four done lines
        // in all): the frozen copy then certainly holds several
        // runtime checkpoints, and — pages being dirtied
        // continuously throughout the load — at least one of
        // them snapshotted a non-empty DPT.
        CHECK(wait_checkpoints_done(log_path, 4) >= 4);
        // Let the scheduler go quiet before freezing the
        // files: a checkpoint completing mid-copy would leave
        // the copy's meta page naming an older checkpoint than
        // the newest one in the copied log, and the analysis
        // assertion below (which pins the two together) would
        // fail on the mismatch.
        wait_checkpoints_quiet(log_path, 2000);
        // Freeze the files mid-session (no shutdown): the copy
        // is the crash state.
        copy_db_files(base, copy);
        CHECK(db.value().shutdown().has_value());
    }

    // The frozen log holds runtime checkpoints whose DPT
    // snapshots are non-empty (pages were dirty at snapshot
    // time throughout the load).
    {
        const auto records = scan_log(copy, kLogSegmentSize);
        int end_checkpoints = 0;
        bool saw_nonempty_dpt = false;
        for (const auto& [lsn, record] : records) {
            if (record.type == LogRecordType::kEndCheckpoint) {
                ++end_checkpoints;
                if (!record.dpt.empty()) saw_nonempty_dpt = true;
            }
        }
        CHECK(end_checkpoints >= 3);
        CHECK(saw_nonempty_dpt);
    }

    // Analysis of the frozen copy starts at the named
    // checkpoint's Begin record, not at the log's start.
    {
        auto reader = LogReader::open(copy, kLogSegmentSize);
        CHECK(reader.has_value());
        if (!reader) return;
        const MetaPage meta = read_meta_selection(copy).meta;
        CHECK(meta.last_checkpoint_lsn != 0);
        auto named = read_record_at(reader.value(),
                                    meta.last_checkpoint_lsn);
        CHECK(named.has_value());
        if (!named) return;
        CHECK(named.value().type == LogRecordType::kEndCheckpoint);
        auto analysis = analyze_log(reader.value(), meta);
        CHECK(analysis.has_value());
        if (analysis) {
            CHECK(analysis.value().scan_start_lsn ==
                  named.value().begin_checkpoint_lsn);
            CHECK(analysis.value().scan_start_lsn > 0);
        }
    }

    // The crash copy recovers exactly the committed model.
    {
        auto db = Db::open(copy);
        CHECK(db.has_value());
        if (!db) return;
        CHECK(scan_all(db.value()) == model);
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
    cleanup(copy);
}

// ----------------------------------------------------------------
// Truncation unlinks segments. Small (16 KiB) segments and the
// scheduler's threshold trigger firing throughout: after a few
// hundred commits the log's early segments are gone, the meta
// page's log start has advanced to a segment boundary past
// them, and only a small tail of segments is retained.
// ----------------------------------------------------------------
void truncation_unlinks_segments() {
    const std::string base = scratch_path("truncate");
    cleanup(base);
    const std::string conf = base + ".test.conf";
    const std::string log_path = base + ".log";
    write_text_file(conf,
                    "wal.segment_size_bytes = 16384\n"
                    "checkpoint.interval_seconds = 0\n"
                    "checkpoint.wal_threshold_bytes = 1\n"
                    "log.file = " +
                        log_path + "\n");
    constexpr int kKeys = 16;
    constexpr int kCommits = 400;
    std::map<std::string, std::string> model;
    {
        auto db = Db::open_with_options(base, Options{.config_path = conf});
        CHECK(db.has_value());
        if (!db) return;
        const std::string value(48, 'x');
        for (int i = 0; i < kCommits; ++i) {
            char key[16];
            std::snprintf(key, sizeof key, "k%02d", i % kKeys);
            commit_kv(db.value(), key, value + std::to_string(i));
            model[key] = value + std::to_string(i);
        }
        CHECK(scan_all(db.value()) == model);
        // Runtime checkpoints definitely ran (the creation
        // checkpoint plus at least one threshold one) before
        // the shutdown checkpoint finalises the state.
        CHECK(wait_checkpoints_done(log_path, 2) >= 2);
        CHECK(db.value().shutdown().has_value());
    }
    // Segment 1 is gone, the retained run is short, and the meta
    // page's log start is the first retained segment's start.
    CHECK(!exists(segment_path(base, 1)));
    const std::vector<int> remaining = segment_indices(base);
    CHECK(!remaining.empty());
    CHECK(remaining.size() <= 4);
    const MetaPage meta = read_meta_selection(base).meta;
    CHECK(meta.log_start_lsn > 0);
    CHECK(meta.log_start_lsn % 16384 == 0);
    if (!remaining.empty()) {
        CHECK(static_cast<std::uint64_t>(remaining.front()) ==
              meta.log_start_lsn / 16384 + 1);
    }
    // The retained segments form a contiguous run starting at
    // the meta page's log start (the reader accepts them).
    {
        auto reader = LogReader::open(base, 16384);
        CHECK(reader.has_value());
        if (reader) CHECK(reader.value().first_lsn() == meta.log_start_lsn);
    }
    // Reopening (no config file: the defaults must not override
    // the recorded geometry) preserves the data.
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        CHECK(scan_all(db.value()) == model);
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

// ----------------------------------------------------------------
// An in-flight transaction pins truncation (03 section 5.1):
// while the long transaction is open, checkpoints keep running
// (the scheduler's threshold trigger; the test waits for their
// completion lines at the assertion points) but the segment
// holding its first record is never unlinked; once it commits
// and more log accumulates, the segment goes.
// ----------------------------------------------------------------
void inflight_tx_pins_truncation() {
    const std::string base = scratch_path("pin");
    cleanup(base);
    const std::string conf = base + ".test.conf";
    const std::string log_path = base + ".log";
    write_text_file(conf,
                    "wal.segment_size_bytes = 16384\n"
                    "checkpoint.interval_seconds = 0\n"
                    "checkpoint.wal_threshold_bytes = 1\n"
                    "log.file = " +
                        log_path + "\n");
    const std::string filler_value(48, 'f');
    auto db = Db::open_with_options(base, Options{.config_path = conf});
    CHECK(db.has_value());
    if (!db) return;
    auto filler = [&](int n) {
        for (int i = 0; i < n; ++i) {
            char key[16];
            std::snprintf(key, sizeof key, "f%02d", i % 16);
            commit_kv(db.value(), key, filler_value);
        }
    };
    // Grow the log until its tail reaches the fourth segment
    // (truncation keeps only a short retained window, so the
    // measure is the tail's index, not the file count).
    auto tail_index = [&] {
        const std::vector<int> indices = segment_indices(base);
        return indices.empty() ? 0 : indices.back();
    };
    for (int i = 0; tail_index() < 4 && i < 1000; ++i) filler(1);
    CHECK(tail_index() >= 4);
    // Advance to a fresh tail segment, so the long transaction's
    // first record deterministically lands in it.
    int fresh_index = 0;
    for (int i = 0; i < 1000; ++i) {
        const int before = tail_index();
        filler(1);
        if (tail_index() > before) {
            fresh_index = tail_index();
            break;
        }
    }
    CHECK(fresh_index > 0);
    const std::string pinned_segment = segment_path(base, fresh_index);
    CHECK(exists(pinned_segment));
    // The long transaction writes its first record into the
    // fresh segment, then stays open across many checkpoints.
    auto long_tx = db.value().begin();
    CHECK(long_tx.has_value());
    if (!long_tx) return;
    CHECK(long_tx.value()
              .put("pinned", bytes_of("pinned-value"))
              .has_value());
    const int done_before = checkpoints_done(log_path);
    filler(30);
    // A checkpoint definitely completed while the transaction
    // was in flight, and the segment still stands.
    CHECK(wait_checkpoints_done(log_path, done_before + 1) >
          done_before);
    CHECK(exists(pinned_segment));  // pinned by the ATT term
    // Commit it; with more log volume the pin is released and a
    // later checkpoint unlinks the segment. The waits are for
    // TWO fresh completions (each nudged by a filler commit):
    // checkpoints are serialised, so the second one necessarily
    // began after the first completed — after the commit — and
    // its snapshots no longer carry the pin (the first
    // completion could be a checkpoint that began before the
    // commit and still snapshots the ATT with it).
    CHECK(long_tx.value().commit().has_value());
    filler(60);
    CHECK(wait_next_checkpoint(log_path, [&] { filler(1); }));
    CHECK(wait_next_checkpoint(log_path, [&] { filler(1); }));
    CHECK(!exists(pinned_segment));
    CHECK(committed_get(db.value(), "pinned") == "pinned-value");
    CHECK(db.value().shutdown().has_value());
    cleanup(base);
}

// ----------------------------------------------------------------
// The FPI reference point (03 section 3.1). Database A takes a
// runtime checkpoint between its two commits (the test waits
// for the scheduler's threshold checkpoint to complete): a
// page stamped after the creation checkpoint but before the
// runtime one earns a fresh PageImage on its next modification
// — which can only happen if the runtime checkpoint advanced
// last_checkpoint_end_lsn past the page's stamp. Database B
// takes no runtime checkpoint: the same page, modified twice,
// earns exactly one PageImage (its stamp after the first
// modification is at/after the last completed checkpoint).
// ----------------------------------------------------------------
void fpi_reference_point() {
    // Database A.
    const std::string base_a = scratch_path("fpia");
    cleanup(base_a);
    const std::string conf = base_a + ".test.conf";
    const std::string log_path = base_a + ".log";
    write_text_file(conf,
                    "checkpoint.interval_seconds = 0\n"
                    "checkpoint.wal_threshold_bytes = 1\n"
                    "log.file = " +
                        log_path + "\n");
    {
        auto db = Db::open_with_options(base_a,
                                        Options{.config_path = conf});
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "a", "1");  // FPI + Update
        // A runtime checkpoint completes (threshold trigger):
        // creation's done line plus this one's.
        CHECK(wait_checkpoints_done(log_path, 2) >= 2);
        commit_kv(db.value(), "b", "2");  // FPI again iff it moved
        CHECK(db.value().shutdown().has_value());
    }
    {
        const auto records = scan_log(base_a, kLogSegmentSize);
        std::vector<Lsn> end_checkpoints;
        std::vector<Lsn> root_images;
        for (const auto& [lsn, record] : records) {
            if (record.type == LogRecordType::kEndCheckpoint) {
                end_checkpoints.push_back(lsn);
            }
            if (record.type == LogRecordType::kPageImage &&
                record.page_id == kFirstTreePageId) {
                root_images.push_back(lsn);
            }
        }
        // Creation, at least one runtime checkpoint, shutdown.
        CHECK(end_checkpoints.size() >= 3);
        CHECK(root_images.size() == 2);
        if (end_checkpoints.size() >= 2 && root_images.size() == 2) {
            // The second image sits after the first runtime
            // checkpoint: it fired because the reference advanced
            // past the page's stamp (which itself postdates the
            // creation checkpoint, end_checkpoints[0]). The
            // first runtime checkpoint — end_checkpoints[1] —
            // completed before the second commit began (the
            // test waited for its done line), so the ordering
            // holds.
            CHECK(root_images[1] > end_checkpoints[1]);
            CHECK(root_images[0] > end_checkpoints[0]);
        }
    }
    cleanup(base_a);

    // Database B.
    const std::string base_b = scratch_path("fpib");
    cleanup(base_b);
    {
        auto db = Db::open(base_b);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "a", "1");
        commit_kv(db.value(), "b", "2");
        CHECK(db.value().shutdown().has_value());
    }
    {
        const auto records = scan_log(base_b, kLogSegmentSize);
        int root_images = 0;
        for (const auto& [lsn, record] : records) {
            if (record.type == LogRecordType::kPageImage &&
                record.page_id == kFirstTreePageId) {
                ++root_images;
            }
        }
        CHECK(root_images == 1);
    }
    cleanup(base_b);
}

// ----------------------------------------------------------------
// Configuration wiring (00 section 4): a config file's segment
// size is recorded at creation; a mismatched size on reopen is
// an error while the matching size (or no file at all) opens
// fine; a sibling `<db>.conf` is discovered by the plain open
// path, and its text log shows the open, checkpoint, and
// shutdown lines of 00 section 5.3.
// ----------------------------------------------------------------
void config_wiring() {
    const std::string base = scratch_path("config");
    cleanup(base);
    const std::string conf_small = base + ".test.conf";
    write_text_file(conf_small, "wal.segment_size_bytes = 16384\n");
    {
        auto db = Db::open_with_options(
            base, Options{.config_path = conf_small});
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "k", "v");
        CHECK(db.value().shutdown().has_value());
    }
    CHECK(read_meta_selection(base).meta.log_segment_size == 16384);
    // Mismatched segment size in a supplied config: the open
    // fails rather than renumbering every LSN.
    const std::string conf_big = scratch_path("config-big.conf");
    write_text_file(conf_big, "wal.segment_size_bytes = 32768\n");
    {
        auto db = Db::open_with_options(
            base, Options{.config_path = conf_big});
        CHECK(!db.has_value());
        if (!db) CHECK(db.error().error == Error::Corrupt);
    }
    ::unlink(conf_big.c_str());
    // The matching size opens, and so does a plain open (the
    // compiled-in defaults do not override the recorded
    // geometry for an existing database, 00 section 4.4).
    {
        auto db = Db::open_with_options(
            base, Options{.config_path = conf_small});
        CHECK(db.has_value());
        if (db) CHECK(db.value().shutdown().has_value());
    }
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (db) {
            CHECK(committed_get(db.value(), "k") == "v");
            CHECK(db.value().shutdown().has_value());
        }
    }
    cleanup(base);

    // Sibling discovery + text log lines.
    const std::string base2 = scratch_path("configlog");
    cleanup(base2);
    const std::string log_path = base2 + ".log";
    write_text_file(base2 + ".conf",
                    "log.file = " + log_path + "\n"
                    "checkpoint.interval_seconds = 0\n"
                    "checkpoint.wal_threshold_bytes = 1\n");
    {
        auto db = Db::open(base2);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "k", "v");
        CHECK(db.value().shutdown().has_value());
    }
    const std::string log_text = read_text_file(log_path);
    CHECK(log_text.find("[db] opened " + base2) != std::string::npos);
    CHECK(log_text.find("(config=" + base2 + ".conf)") !=
          std::string::npos);
    CHECK(log_text.find("format_version=2") != std::string::npos);
    CHECK(log_text.find("[checkpoint] done") != std::string::npos);
    CHECK(log_text.find("wal_truncated_to=") != std::string::npos);
    CHECK(log_text.find("[db] shutdown complete") != std::string::npos);
    cleanup(base2);
}

// ----------------------------------------------------------------
// The REPL's --config option loads the named file (the open
// honours its segment size); without it the compiled-in default
// geometry is used, exactly as before.
// ----------------------------------------------------------------
std::string cli_path(const char* argv0) {
    const std::string sibling =
        (std::filesystem::path(argv0).parent_path() / "jomodb-cli")
            .string();
    return exists(sibling) ? sibling : "./jomodb-cli";
}

void cli_config_option(const char* argv0) {
    const std::string cli = cli_path(argv0);
    const std::string base = scratch_path("cli");
    cleanup(base);
    const std::string conf = base + ".test.conf";
    write_text_file(conf, "wal.segment_size_bytes = 16384\n");
    const std::string input = base + ".in";
    const std::string output = base + ".out";
    write_text_file(input, "quit\n");
    const std::string command = cli + " --config " + conf + " " + base +
                                " < " + input + " > " + output + " 2>&1";
    CHECK(std::system(command.c_str()) == 0);
    CHECK(read_text_file(output).find("(created)") != std::string::npos);
    CHECK(read_meta_selection(base).meta.log_segment_size == 16384);
    ::unlink(input.c_str());
    ::unlink(output.c_str());
    cleanup(base);
}

// ----------------------------------------------------------------
// Regression: a loser spanning two fuzzy checkpoints, with the
// same page re-dirtied between them. The second checkpoint's
// DPT snapshot names only the page's LATEST dirty epoch (its
// recLSN is the second write's epoch-opening record), so redo
// starts there — but undo's reconstruction must still see the
// loser's FIRST write, which sits below redo_start: the chain
// walk reaches it through the loser's prev-LSN chain, and the
// truncation bound's ATT first_lsn term keeps it in the log.
// After a crash restart BOTH writes are gone. (An earlier
// version built the reconstruction's per-page record lists over
// [redo_start, valid_end) only: the second write was then
// "undone" by restoring the loser's own first value as its
// before-image, leaving victim=v1 visible after recovery.)
// ----------------------------------------------------------------
void loser_spanning_two_checkpoints() {
    const std::string base = scratch_path("loser2ckpt");
    const std::string copy = scratch_path("loser2ckpt-copy");
    cleanup(base);
    cleanup(copy);
    const std::string conf = base + ".test.conf";
    const std::string log_path = base + ".log";
    write_text_file(conf,
                    "checkpoint.interval_seconds = 0\n"
                    "checkpoint.wal_threshold_bytes = 1\n"
                    "log.file = " +
                        log_path + "\n");
    {
        auto db = Db::open_with_options(base, Options{.config_path = conf});
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "sentinel", "keep");
        auto loser = db.value().begin();
        CHECK(loser.has_value());
        if (!loser) return;
        CHECK(loser.value().put("victim", bytes_of("v1")).has_value());
        // A filler commit, then fuzzy checkpoint 1 completes on
        // the scheduler thread (the wait nudges the log until a
        // completion lands after the nudge, so the completion
        // it observes is one that finished after victim=v1 was
        // written): its ATT snapshot carries the loser, and it
        // flushes the leaf page holding victim=v1.
        commit_kv(db.value(), "filler", "a");
        CHECK(wait_next_checkpoint(log_path, [&] {
            commit_kv(db.value(), "nudge", "x");
        }));
        // The same leaf page is re-dirtied in a new epoch: the
        // FPI trigger fires (the page's stamp predates checkpoint
        // 1's end), then the second write's Update.
        CHECK(loser.value().put("victim", bytes_of("v2")).has_value());
        // Fuzzy checkpoint 2: its DPT snapshot names only the new
        // epoch's recLSN for the page, so recovery's redo starts
        // above the loser's first write. The wait is for TWO
        // fresh completions after the filler: checkpoints are
        // serialised, so the second necessarily began after the
        // first completed — after v2 was written — and its
        // snapshot is the one the frozen copy's meta names.
        commit_kv(db.value(), "filler", "b");
        CHECK(wait_next_checkpoint(log_path, [&] {
            commit_kv(db.value(), "nudge", "x");
        }));
        CHECK(wait_next_checkpoint(log_path, [&] {
            commit_kv(db.value(), "nudge", "x");
        }));
        // Freeze the files once the scheduler is quiet (the
        // loser is still open): the copy is the crash state.
        wait_checkpoints_quiet(log_path, 2000);
        copy_db_files(base, copy);
        CHECK(db.value().shutdown().has_value());
    }
    {
        auto db = Db::open(copy);
        CHECK(db.has_value());
        if (!db) return;
        // Both of the loser's writes are undone — not just the
        // second one.
        CHECK(committed_get(db.value(), "victim") == std::nullopt);
        CHECK(committed_get(db.value(), "sentinel") ==
              std::optional<std::string>("keep"));
        CHECK(committed_get(db.value(), "filler") ==
              std::optional<std::string>("b"));
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
    cleanup(copy);
}

// ----------------------------------------------------------------
// The DPT seed rule of 03 section 3.2, end to end through the
// checkpoint protocol. A page that was written back and then
// re-dirtied by a span record within the same epoch is seeded
// in the EndCheckpoint's DPT at the epoch's PageImage position,
// not at the span — so redo reaches the PageImage a torn copy
// of the page would need, and redo_start (hence the truncation
// bound) follows the seed, retaining the PageImage's segment.
// A page dirtied once, never written back, keeps its original
// recLSN seed; and the epoch entry lapses at the completion
// that finds the page clean (this checkpoint's step 3 flushed
// it), so a later bare span seeds at itself. The sink's
// appends are driven directly at the interface the sinks
// themselves use — real records via append_log_record, then
// note_page_fpi / note_page_record on the pool.
// ----------------------------------------------------------------
void fpi_seed_rule() {
    const std::string base = scratch_path("fpiseed");
    cleanup(base);
    auto inner = DbInner::create(base, Options{.frame_count = 16});
    CHECK(inner.has_value());
    if (!inner) return;
    DbInner& db = *inner.value();
    const std::uint64_t segment_size =
        read_meta_selection(base).meta.log_segment_size;
    const PageId page = db.root_page_id();

    auto append_image = [&](PageId id, const PageImage& image) {
        LogRecord record;
        record.type = LogRecordType::kPageImage;
        record.page_id = id;
        record.page_image = image;
        auto appended = db.append_log_record(record);
        CHECK(appended.has_value());
        return appended.value_or(0);
    };
    auto append_span = [&](PageId id, std::uint16_t offset,
                           std::byte before, std::byte after) {
        LogRecord record;
        record.type = LogRecordType::kUpdate;
        record.page_id = id;
        LogSpan span;
        span.offset = offset;
        span.before = {before};
        span.after = {after};
        record.spans = {span};
        auto appended = db.append_log_record(record);
        CHECK(appended.has_value());
        return appended.value_or(0);
    };
    auto dpt_seed = [&](Lsn begin_lsn,
                        PageId id) -> std::optional<Lsn> {
        for (const auto& [lsn, record] : scan_log(base, segment_size)) {
            if (record.type == LogRecordType::kEndCheckpoint &&
                record.begin_checkpoint_lsn == begin_lsn) {
                for (const DptEntry& entry : record.dpt) {
                    if (entry.page_id == id) return entry.rec_lsn;
                }
            }
        }
        return std::nullopt;
    };

    // The root leaf's current image, for its PageImage record.
    PageImage image;
    {
        auto guard = db.pool.fetch(page, LatchMode::kWrite);
        CHECK(guard.has_value());
        if (!guard) return;
        const auto bytes = guard.value().bytes();
        std::copy(bytes.begin(), bytes.end(), image.begin());
    }
    // The episode opens with the PageImage at f (the page's
    // stamp, 0, predates the creation checkpoint's End, so
    // trigger 1 fires), and a span follows at u.
    const Lsn f = append_image(page, image);
    db.pool.note_page_fpi(page, f);
    db.pool.note_page_record(page, f);
    const Lsn u = append_span(page, 200, image[200],
                              image[200] ^ std::byte{0xFF});
    db.pool.note_page_record(page, u);
    // Write-back, in the checkpoint step-3 form: the frame goes
    // clean; the epoch entry must survive it.
    CHECK(db.pool.flush_pages({page}).has_value());
    // Re-dirty by a bare span at s — no new PageImage (the
    // page's stamp is at u, past the creation End): the
    // (alpha) shape.
    const Lsn s = append_span(page, 201, image[201],
                              image[201] ^ std::byte{0xFF});
    db.pool.note_page_record(page, s);
    CHECK(f < s);

    // Control page: allocated now, published whole (trigger
    // 2), one span, never written back before the checkpoint.
    auto allocated = db.allocate_page();
    CHECK(allocated.has_value());
    if (!allocated) return;
    const PageId control = allocated.value();
    PageImage control_image;
    {
        auto guard = db.pool.new_page(control, LatchMode::kWrite);
        CHECK(guard.has_value());
        if (!guard) return;
        TreePage::init(guard.value().bytes(), PageType::kLeaf, 0,
                       KeyDescriptor{});
        const auto bytes = guard.value().bytes();
        std::copy(bytes.begin(), bytes.end(), control_image.begin());
    }
    const Lsn fq = append_image(control, control_image);
    db.pool.note_page_fpi(control, fq);
    db.pool.note_page_record(control, fq);
    const Lsn uq = append_span(control, 200, control_image[200],
                               control_image[200] ^ std::byte{0xFF});
    db.pool.note_page_record(control, uq);

    auto outcome = db.run_checkpoint();
    CHECK(outcome.has_value());
    if (!outcome) return;
    CHECK(outcome.value().dpt_pages == 2);
    // The re-dirtied page is seeded at the PageImage's
    // position, not the span's; the control page keeps its
    // first record as its seed.
    CHECK(dpt_seed(outcome.value().begin_lsn, page) ==
          std::optional<Lsn>(f));
    CHECK(dpt_seed(outcome.value().begin_lsn, control) ==
          std::optional<Lsn>(fq));
    // redo_start follows the seeds, so the truncation bound
    // keeps the PageImage's segment: the record at f is still
    // in the retained log.
    CHECK(outcome.value().redo_start_lsn == std::min(f, fq));
    bool fpi_retained = false;
    for (const auto& [lsn, record] : scan_log(base, segment_size)) {
        if (lsn == f && record.type == LogRecordType::kPageImage) {
            fpi_retained = true;
        }
    }
    CHECK(fpi_retained);

    // The checkpoint flushed both pages in step 3, so both
    // were clean at its completion and their epoch entries
    // lapsed: a later bare span for the root page seeds at
    // itself in the next checkpoint.
    const Lsn s2 = append_span(page, 202, image[202],
                               image[202] ^ std::byte{0xFF});
    db.pool.note_page_record(page, s2);
    auto outcome2 = db.run_checkpoint();
    CHECK(outcome2.has_value());
    if (outcome2) {
        CHECK(dpt_seed(outcome2.value().begin_lsn, page) ==
              std::optional<Lsn>(s2));
    }
    CHECK(db.shutdown().has_value());
    cleanup(base);
}

}  // namespace

int main(int argc, char** argv) {
    (void)argc;
    direct_checkpoint_entry();
    fuzzy_checkpoint_under_load();
    loser_spanning_two_checkpoints();
    fpi_seed_rule();
    truncation_unlinks_segments();
    inflight_tx_pins_truncation();
    fpi_reference_point();
    config_wiring();
    cli_config_option(argv[0]);
    if (failures == 0) {
        std::printf("checkpoint_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "checkpoint_test: %d failure(s)\n", failures);
    return 1;
}
