// Graceful shutdown (Db::shutdown) and the shutdown checkpoint
// (design-mvcc/03 section 4), added during Phase 6 at the
// owner's request and migrated to the ARIES log with Phase 1.
// What is pinned here, at the public API level except where the
// WAL itself is the subject:
//
//   - shutdown aborts a still-active transaction: its writes are
//     absent after reopen, previously committed data is intact,
//     and its handle answers Error::DbClosed to everything.
//   - shutdown makes the DB file sufficient on its own: after a
//     successful shutdown, the test empties the WAL (an empty
//     segment 1 replaces the real one) and the reopened database
//     must still hold the full committed state — the meta page's
//     clean-shutdown certificate (03 section 6.3) is what the
//     reopen verifies. Emptying the WAL is a test-harness action
//     on a CLOSED database, not a system operation: the property
//     under test is exactly the guarantee 07 section 1 makes for
//     shutdown — the DB file, durable and complete, no longer
//     needs the log.
//   - begin() after shutdown fails with Error::DbClosed, and a
//     successful shutdown is idempotent (D17: shutdown is the
//     only public termination — it releases the files itself,
//     so the pre-D17 shutdown/close ordering matrix no longer
//     exists). The release itself is pinned by counting
//     /proc/self/fd around a shutdown whose handle stays alive
//     (shutdown_releases_file_descriptors, Linux only).
//   - a poisoned Db (sticky WAL I/O error) gets an honest
//     Error::Io from shutdown, never a claimed success.
//   - the checkpoint is really in the WAL after shutdown — a
//     Begin/EndCheckpoint pair closing the log, the EndCheckpoint
//     named by the meta page with the clean-shutdown flag set —
//     verified by walking the segment with the project's own
//     codec and analysis path, not by trusting the return value;
//     and work committed after a checkpoint survives a crash
//     state (file copies taken mid-session) with the checkpoint
//     mid-log.

#include <cstdio>
#include <csignal>
#include <cstring>
#include <filesystem>
#include <map>
#include <string>
#include <utility>
#include <vector>

#include <dirent.h>
#include <fcntl.h>
#include <sys/resource.h>
#include <unistd.h>

#include "storage/file.hpp"
#include "jomodb/jomodb.hpp"
#include "storage/meta_page.hpp"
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

#define CHECK_ERR(result, err)                                          \
    do {                                                                \
        const auto& r_ = (result);                                      \
        if (!(!r_.has_value() && r_.error().error == (err))) {                \
            std::fprintf(stderr, "FAIL %s:%d: %s -> %s, want %s\n",     \
                         __FILE__, __LINE__, #result,                   \
                         r_.has_value() ? "<value>"                     \
                                        : to_string(r_.error().error),        \
                         to_string(err));                               \
            ++failures;                                                 \
        }                                                               \
    } while (0)

using namespace jomodb;

std::string scratch_path(const char* name) {
    return "/tmp/jomodb-shutdown-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    jomodb_test::remove_db_files(base);
}

std::span<const std::byte> bytes_of(std::string_view s) {
    return std::as_bytes(std::span<const char>(s.data(), s.size()));
}

std::string string_of(const std::vector<std::byte>& v) {
    return {reinterpret_cast<const char*>(v.data()), v.size()};
}

Db open_fresh(const char* name) {
    const std::string base = scratch_path(name);
    cleanup(base);
    auto db = Db::open(base);
    CHECK(db.has_value());
    return std::move(db).value();
}

Db reopen(const char* name) {
    auto db = Db::open(scratch_path(name));
    CHECK(db.has_value());
    return std::move(db).value();
}

void commit_kv(Db& db, const std::string& key, const std::string& val) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return;
    CHECK(tx.value().put(key, bytes_of(val)).has_value());
    CHECK(tx.value().commit().has_value());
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

void write_whole_file(const std::string& path,
                      std::span<const std::byte> bytes) {
    auto file = File::open(path, O_RDWR | O_CREAT | O_TRUNC);
    CHECK(file.has_value());
    if (!file) return;
    if (!bytes.empty()) {
        CHECK(file.value().write_at(0, bytes).has_value());
    }
    file.value().close();
}

std::vector<std::byte> read_whole_file(const std::string& path) {
    auto file = File::open(path, O_RDONLY);
    CHECK(file.has_value());
    if (!file) return {};
    auto size = file.value().size();
    CHECK(size.has_value());
    std::vector<std::byte> bytes(size ? size.value() : 0);
    if (!bytes.empty()) {
        CHECK(file.value().read_at(0, bytes).has_value());
    }
    file.value().close();
    return bytes;
}

long wal_file_size(const std::string& base) {
    // These scenarios' logs fit in segment 1, whose file size is
    // the stream size.
    auto file = File::open(base + ".wal.0000000001", O_RDONLY);
    CHECK(file.has_value());
    if (!file) return -1;
    auto size = file.value().size();
    CHECK(size.has_value());
    file.value().close();
    return size ? static_cast<long>(size.value()) : -1;
}

// The segment files of `base`, in index order.
std::vector<std::string> segment_files(const std::string& base) {
    std::vector<std::string> out;
    for (int i = 1;; ++i) {
        char suffix[32];
        std::snprintf(suffix, sizeof suffix, ".wal.%010d", i);
        const std::string path = base + suffix;
        if (::access(path.c_str(), F_OK) != 0) break;
        out.push_back(path);
    }
    return out;
}

// Copies a whole database (DB file + every segment) to `copy`,
// byte for byte — the frozen crash state of the checkpoint
// scenario.
void copy_db_files(const std::string& base, const std::string& copy) {
    write_whole_file(copy, read_whole_file(base));
    int i = 1;
    for (const std::string& segment : segment_files(base)) {
        char suffix[32];
        std::snprintf(suffix, sizeof suffix, ".wal.%010d", i++);
        write_whole_file(copy + suffix, read_whole_file(segment));
    }
}

// Empties the WAL of a CLOSED database: every segment removed,
// an empty segment 1 left in its place so the file pair still
// exists for Db::open.
void empty_wal(const std::string& base) {
    for (const std::string& segment : segment_files(base)) {
        ::unlink(segment.c_str());
    }
    write_whole_file(base + ".wal.0000000001", {});
}

// The meta state an open would load (both copies read raw).
MetaPage read_meta(const std::string& db_path) {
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
                            read_copy(kMetaCopyBPageId))
        .meta;
}

// Walks a WAL image with the project's own codec; returns the
// (offset, record) pairs. A decode failure is a test failure.
std::vector<std::pair<std::uint64_t, DecodedRecord>> walk_wal_image(
    const std::vector<std::byte>& wal) {
    std::vector<std::pair<std::uint64_t, DecodedRecord>> records;
    std::uint64_t offset = 0;
    while (offset < wal.size()) {
        auto decoded = decode_log_record(
            std::span<const std::byte>(wal).subspan(offset));
        CHECK(decoded.has_value());
        if (!decoded) break;
        const std::uint32_t length = decoded.value().total_length;
        records.emplace_back(offset, std::move(decoded).value());
        offset += length;
    }
    CHECK(offset == wal.size());
    return records;
}

// ----------------------------------------------------------------
// Shutdown with a still-active transaction: the transaction is
// aborted, its writes never become visible, committed data is
// untouched, and no new transaction can begin.
// ----------------------------------------------------------------
void shutdown_aborts_active_tx() {
    Db db = open_fresh("abort");
    commit_kv(db, "k1", "v1");
    commit_kv(db, "keep", "safe");
    {
        auto tx = db.begin();
        CHECK(tx.has_value());
        if (!tx) return;
        CHECK(tx.value().put("k2", bytes_of("v2")).has_value());
        CHECK(tx.value().put("k1", bytes_of("changed")).has_value());
        CHECK(db.shutdown().has_value());
        // The aborted handle answers DbClosed to everything (the
        // closing state is checked before the transaction's own
        // phase), and destroying it at the end of this scope —
        // after shutdown — is safe.
        CHECK_ERR(tx.value().put("x", bytes_of("y")), Error::DbClosed);
        CHECK_ERR(tx.value().get("k1"), Error::DbClosed);
        CHECK_ERR(tx.value().commit(), Error::DbClosed);
        CHECK_ERR(tx.value().rollback(), Error::DbClosed);
    }
    CHECK_ERR(db.begin(), Error::DbClosed);

    Db db2 = reopen("abort");
    const std::map<std::string, std::string> want{{"k1", "v1"},
                                                  {"keep", "safe"}};
    CHECK(scan_all(db2) == want);
    CHECK(db2.shutdown().has_value());
    cleanup(scratch_path("abort"));
}

// ----------------------------------------------------------------
// After a successful shutdown the DB file stands alone: empty
// the WAL of the closed database and everything committed must
// still be there (see the file header for why this is the
// honest form of the check).
// ----------------------------------------------------------------
void shutdown_flushes_db_file() {
    const std::string base = scratch_path("flush");
    cleanup(base);
    std::map<std::string, std::string> model;
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "a", "1");
        commit_kv(db.value(), "b", "2");
        commit_kv(db.value(), "c", "3");
        commit_kv(db.value(), "a", "1b");
        auto tx = db.value().begin();
        CHECK(tx.has_value());
        if (!tx) return;
        CHECK(tx.value().delete_("b").has_value());
        CHECK(tx.value().commit().has_value());
        model = {{"a", "1b"}, {"c", "3"}};
        CHECK(db.value().shutdown().has_value());
    }
    empty_wal(base);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    CHECK(scan_all(db.value()) == model);
    // The database keeps working on the emptied log.
    commit_kv(db.value(), "d", "4");
    model["d"] = "4";
    CHECK(db.value().shutdown().has_value());
    auto db2 = Db::open(base);
    CHECK(db2.has_value());
    if (db2) {
        CHECK(scan_all(db2.value()) == model);
        CHECK(db2.value().shutdown().has_value());
    }
    cleanup(base);
}

// ----------------------------------------------------------------
// Shutdown is the only public termination (D17): a successful
// shutdown is idempotent, begin() afterwards is DbClosed, and
// shutdown releases the files itself — the same path reopens
// cleanly while the shut-down handle is still alive. (The
// pre-D17 matrix also pinned shutdown-after-close returning
// DbClosed; with no public close, that ordering no longer
// exists. That shutdown really closes the descriptors is not
// observable through reopening — reopening works either way
// on Linux — so it is pinned by descriptor counting in
// shutdown_releases_file_descriptors below.)
// ----------------------------------------------------------------
void shutdown_idempotent_and_releasing() {
    Db db = open_fresh("matrix");
    commit_kv(db, "k", "v");
    CHECK(db.shutdown().has_value());
    CHECK(db.shutdown().has_value());
    CHECK(db.shutdown().has_value());
    CHECK_ERR(db.begin(), Error::DbClosed);
    const std::map<std::string, std::string> want{{"k", "v"}};
    Db db2 = reopen("matrix");
    CHECK(scan_all(db2) == want);
    CHECK(db2.shutdown().has_value());
    cleanup(scratch_path("matrix"));
}

// ----------------------------------------------------------------
// D17's headline behavior, observed directly: a successful
// shutdown releases the database's file descriptors while the
// Db handle is still alive — nothing has been destroyed, so no
// destructor can be doing the work. Linux only: the count is
// read from /proc/self/fd. The directory stream used for the
// listing occupies one descriptor itself while counting, but
// it does so identically in every measurement, so the deltas
// are exact.
// ----------------------------------------------------------------
long count_open_fds() {
    DIR* dir = ::opendir("/proc/self/fd");
    if (dir == nullptr) return -1;
    long n = 0;
    while (const dirent* e = ::readdir(dir)) {
        if (e->d_name[0] != '.') ++n;
    }
    ::closedir(dir);
    return n;
}

void shutdown_releases_file_descriptors() {
#if defined(__linux__)
    const long before = count_open_fds();
    CHECK(before >= 0);
    Db db = open_fresh("fds");
    commit_kv(db, "k", "v");
    const long while_open = count_open_fds();
    CHECK(while_open > before);
    CHECK(db.shutdown().has_value());
    // `db` is still in scope and alive; only shutdown ran.
    const long after = count_open_fds();
    CHECK(after < while_open);
    CHECK(after == before);
    cleanup(scratch_path("fds"));
#endif
}

// ----------------------------------------------------------------
// Tx handles after shutdown: finished and still-active alike,
// every operation answers DbClosed, and the handles can be
// destroyed safely.
// ----------------------------------------------------------------
void tx_handles_after_shutdown() {
    Db db = open_fresh("handles");
    commit_kv(db, "k", "v");
    auto done = db.begin();
    CHECK(done.has_value());
    if (!done) return;
    CHECK(done.value().put("done-k", bytes_of("1")).has_value());
    CHECK(done.value().commit().has_value());
    auto reader = db.begin();
    CHECK(reader.has_value());
    if (!reader) return;
    CHECK(reader.value().get("k").has_value());
    CHECK(db.shutdown().has_value());
    CHECK_ERR(done.value().put("x", bytes_of("y")), Error::DbClosed);
    CHECK_ERR(done.value().commit(), Error::DbClosed);
    CHECK_ERR(reader.value().get("k"), Error::DbClosed);
    CHECK_ERR(reader.value().delete_("k"), Error::DbClosed);
    CHECK_ERR(reader.value().scan_range("", ""), Error::DbClosed);
    CHECK_ERR(reader.value().rollback(), Error::DbClosed);
    // `done` and `reader` are destroyed after shutdown when this
    // function returns; that must be safe.
    cleanup(scratch_path("handles"));
}

// ----------------------------------------------------------------
// The shutdown checkpoint is physically in the WAL: a
// Begin/EndCheckpoint pair closes the log (after the creation
// checkpoint pair at its head), the EndCheckpoint is the last
// record, and the meta page names it with the clean-shutdown
// flag set — verified by walking the segment with the project's
// own codec and running its analysis path, not by trusting the
// shutdown return value.
// ----------------------------------------------------------------
void checkpoint_record_in_wal() {
    const std::string base = scratch_path("ckpt");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "a", "1");
        commit_kv(db.value(), "b", "2");
        CHECK(db.value().shutdown().has_value());
    }
    const auto wal = read_whole_file(base + ".wal.0000000001");
    CHECK(!wal.empty());
    const auto records = walk_wal_image(wal);
    CHECK(records.size() >= 2);
    int end_checkpoints = 0;
    for (const auto& [offset, decoded] : records) {
        if (decoded.record.type == LogRecordType::kEndCheckpoint) {
            ++end_checkpoints;
        }
    }
    CHECK(end_checkpoints == 2);  // creation + shutdown
    const auto& [last_offset, last] = records.back();
    CHECK(last.record.type == LogRecordType::kEndCheckpoint);
    CHECK(last.record.tx_id == 0);
    CHECK(last.record.prev_lsn == 0);
    CHECK(last_offset + last.total_length == wal.size());
    // The records immediately before it are the checkpoint's
    // FsmSnapshot chunks (03 section 2.6: step 4 emits them
    // between the Begin and the End, and the meta page names
    // the first chunk's LSN — checked below), and before them
    // its BeginCheckpoint.
    std::size_t chunk_records = 0;
    std::size_t begin_index = records.size() - 2;
    while (records[begin_index].second.record.type ==
           LogRecordType::kFsmSnapshot) {
        ++chunk_records;
        --begin_index;
    }
    CHECK(chunk_records >= 1);
    const auto& [begin_offset, begin] = records[begin_index];
    CHECK(begin.record.type == LogRecordType::kBeginCheckpoint);
    CHECK(last.record.begin_checkpoint_lsn == begin_offset);
    CHECK(last.record.redo_start_lsn == last_offset);
    CHECK(last.record.att.empty());
    CHECK(last.record.dpt.empty());
    // The meta page names this EndCheckpoint and carries the
    // clean-shutdown certificate.
    const MetaPage meta = read_meta(base);
    CHECK(meta.last_checkpoint_lsn == last_offset);
    // ... and it names the snapshot chunk set: the first
    // chunk's offset, immediately after the Begin.
    CHECK(meta.fsm_snapshot_lsn == records[begin_index + 1].first);
    CHECK(meta.clean_shutdown);
    CHECK(meta.log_end_at_shutdown == wal.size());
    // The project's own analysis accepts the log unchanged and
    // takes the fast path: nothing to redo or undo.
    auto reader = LogReader::open(base, kLogSegmentSize);
    CHECK(reader.has_value());
    if (reader) {
        auto analysis = analyze_log(reader.value(), meta);
        CHECK(analysis.has_value());
        if (analysis) {
            CHECK(analysis.value().valid_log_end == wal.size());
            CHECK(analysis.value().att.empty());
            CHECK(analysis.value().last_checkpoint_end_lsn ==
                  last_offset);
            CHECK(analysis.value().fast_path);
        }
    }
    cleanup(base);
}

// ----------------------------------------------------------------
// Work committed after a checkpoint: the record sits mid-log
// and the committed-prefix model is undisturbed — a crash
// state frozen by copying both files mid-session recovers to
// the full committed state.
// ----------------------------------------------------------------
void checkpoint_then_more_work_survives_crash_state() {
    const std::string base = scratch_path("ckcrash");
    const std::string copy = scratch_path("ckcrash-copy");
    cleanup(base);
    cleanup(copy);
    std::map<std::string, std::string> model;
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "a", "1");
        model["a"] = "1";
        CHECK(db.value().shutdown().has_value());
    }
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "b", "2");
        model["b"] = "2";
        commit_kv(db.value(), "a", "1b");
        model["a"] = "1b";
        // Freeze the crash state: copies of both files while the
        // session is live. The copies are what a crash leaves —
        // WAL complete through the last commit, DB file possibly
        // behind. Closing the original afterwards does not touch
        // the copies.
        copy_db_files(base, copy);
        CHECK(db.value().shutdown().has_value());
    }
    // The shutdown checkpoint is mid-log in the copied WAL:
    // records follow it.
    const auto copy_wal = read_whole_file(copy + ".wal.0000000001");
    const auto records = walk_wal_image(copy_wal);
    CHECK(!records.empty());
    bool checkpoint_mid_log = false;
    for (const auto& [offset, decoded] : records) {
        if (decoded.record.type == LogRecordType::kEndCheckpoint &&
            offset + decoded.total_length <
                static_cast<std::uint64_t>(copy_wal.size())) {
            checkpoint_mid_log = true;
        }
    }
    CHECK(checkpoint_mid_log);
    auto db = Db::open(copy);
    CHECK(db.has_value());
    if (db) {
        CHECK(scan_all(db.value()) == model);
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
    cleanup(copy);
}

// ----------------------------------------------------------------
// A poisoned Db: the commit flush fails under an RLIMIT_FSIZE
// cap (the tx_test technique) and latches the log manager's
// sticky error. Shutdown must still run its protocol, attempt
// the flush, and report Error::Io — never claim success — and
// a retry reports it again.
// ----------------------------------------------------------------
void poisoned_db_shutdown_reports_error() {
    const std::string base = scratch_path("poison");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "base", "1");
        CHECK(db.value().shutdown().has_value());
    }
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    const long wal_bytes = wal_file_size(base);
    CHECK(wal_bytes > 0);
    {
        auto tx = db.value().begin();
        CHECK(tx.has_value());
        if (!tx) return;
        // Buffered WAL append only: no file write happens yet.
        CHECK(tx.value().put("phantom", bytes_of("evil")).has_value());
        struct rlimit saved {};
        CHECK(::getrlimit(RLIMIT_FSIZE, &saved) == 0);
        const auto old_handler = std::signal(SIGXFSZ, SIG_IGN);
        struct rlimit capped = saved;
        capped.rlim_cur = static_cast<rlim_t>(wal_bytes);
        CHECK(::setrlimit(RLIMIT_FSIZE, &capped) == 0);
        auto committed = tx.value().commit();
        CHECK(::setrlimit(RLIMIT_FSIZE, &saved) == 0);
        std::signal(SIGXFSZ, old_handler);
        CHECK_ERR(committed, Error::Io);
    }
    CHECK_ERR(db.value().shutdown(), Error::Io);
    CHECK_ERR(db.value().shutdown(), Error::Io);
    // No public escape hatch remains (D17): the failed shutdown
    // leaves the files open for a retry, and destroying the
    // handle at scope exit runs the internal close protocol
    // best-effort to release them.
    cleanup(base);
}

}  // namespace

int main() {
    shutdown_aborts_active_tx();
    shutdown_flushes_db_file();
    shutdown_idempotent_and_releasing();
    shutdown_releases_file_descriptors();
    tx_handles_after_shutdown();
    checkpoint_record_in_wal();
    checkpoint_then_more_work_survives_crash_state();
    poisoned_db_shutdown_reports_error();
    if (failures == 0) {
        std::printf("shutdown_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "shutdown_test: %d failure(s)\n", failures);
    return 1;
}
