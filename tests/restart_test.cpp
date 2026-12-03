// Restart tests for the ARIES design (design-mvcc/03 sections
// 3.2 and 6, 04 section 8): the Phase 1 acceptance scenarios of
// TODO-ENHANCE.md.
//
//   - graceful restart takes the fast path: analysis of a
//     cleanly shut-down database reports fast_path and a scan
//     start at the shutdown checkpoint, never LSN 0.
//   - recovery summary line (00 section 5.3): a clean reopen
//     reports analysis_bytes=0 (the fast path read only the
//     one checkpoint record, 04 section 8); a crash reopen
//     reports the seeded scan's coverage and its redo/undo
//     counts.
//   - seeded torn tail: garbage after the last valid record
//     ends the seeded scan there — the valid log end is the
//     last valid record, not the stream end.
//   - crash restart: a frozen mid-session state recovers its
//     committed prefix and drops its loser.
//   - crash during recovery: recovery is idempotent — the same
//     frozen state recovered twice, and recovery run over its
//     own output, all yield the same database.
//   - torn meta: one copy torn → the survivor serves; both torn
//     → the 03 section 6.5 ladder reconstructs the restart state
//     from the last EndCheckpoint and both copies are rewritten;
//     both torn with no EndCheckpoint left → Error::Corrupt.
//   - torn page: repaired from its PageImage when the log holds
//     one at/after the page's recLSN; without one, the open (for
//     the root) or the first access (for any other page) fails
//     with Error::Corrupt — the D8(b) rebuild of the old design
//     is gone, and with it any fabrication of state the log does
//     not certify.
//
// Plain main() + checks, in the style of the other suites.

#include <cstdio>
#include <cstring>
#include <fstream>
#include <map>
#include <optional>
#include <string>
#include <vector>

#include <fcntl.h>
#include <unistd.h>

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
    return "/tmp/jomodb-restart-test-" +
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

void copy_db_files(const std::string& base, const std::string& copy) {
    write_whole_file(copy, read_whole_file(base));
    int i = 1;
    for (const std::string& segment : segment_files(base)) {
        char suffix[32];
        std::snprintf(suffix, sizeof suffix, ".wal.%010d", i++);
        write_whole_file(copy + suffix, read_whole_file(segment));
    }
}

void flip_byte(const std::string& path, std::uint64_t offset) {
    auto file = File::open(path, O_RDWR);
    CHECK(file.has_value());
    if (!file) return;
    std::byte b{};
    CHECK(file.value().read_at(offset, std::span<std::byte>(&b, 1))
              .has_value());
    b = b ^ std::byte{0xFF};
    CHECK(file.value().write_at(offset, std::span<const std::byte>(&b, 1))
              .has_value());
    file.value().close();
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

// ----------------------------------------------------------------
// Graceful restart: after a clean shutdown, analysis takes the
// fast path and — the Phase 1 acceptance point — does not scan
// from LSN 0: the scan starts at the shutdown checkpoint's
// Begin record, which sits well past the log's start once real
// work precedes it.
// ----------------------------------------------------------------
void graceful_restart_fast_path() {
    const std::string base = scratch_path("graceful");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        for (int i = 0; i < 20; ++i) {
            char key[16];
            std::snprintf(key, sizeof(key), "key%02d", i);
            commit_kv(db.value(), key, "value");
        }
        CHECK(db.value().shutdown().has_value());
    }
    auto reader = LogReader::open(base, kLogSegmentSize);
    CHECK(reader.has_value());
    if (!reader) return;
    const MetaPage meta = read_meta_selection(base).meta;
    CHECK(meta.clean_shutdown);
    auto analysis = analyze_log(reader.value(), meta);
    CHECK(analysis.has_value());
    if (analysis) {
        CHECK(analysis.value().fast_path);
        CHECK(analysis.value().scan_start_lsn > 0);
        CHECK(analysis.value().att.empty());
        CHECK(analysis.value().valid_log_end == reader.value().stream_size());
    }
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (db) {
        CHECK(committed_get(db.value(), "key07") == "value");
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

// ----------------------------------------------------------------
// Crash restart: the frozen state holds a committed delete and
// an uncommitted insert; recovery applies the one and drops the
// other.
// ----------------------------------------------------------------
void crash_restart() {
    const std::string base = scratch_path("crash");
    const std::string copy = scratch_path("crash-copy");
    cleanup(base);
    cleanup(copy);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "stay", "1");
        commit_kv(db.value(), "gone", "x");
        auto del = db.value().begin();
        CHECK(del.has_value());
        if (!del) return;
        CHECK(del.value().delete_("gone").has_value());
        CHECK(del.value().commit().has_value());
        auto loser = db.value().begin();
        CHECK(loser.has_value());
        if (!loser) return;
        CHECK(loser.value().put("ghost", bytes_of("boo")).has_value());
        // A later commit flushes the loser's records into the
        // frozen log.
        commit_kv(db.value(), "stay", "2");
        copy_db_files(base, copy);
    }
    auto db = Db::open(copy);
    CHECK(db.has_value());
    if (!db) return;
    CHECK(committed_get(db.value(), "stay") == "2");
    CHECK(committed_get(db.value(), "gone") == std::nullopt);
    CHECK(committed_get(db.value(), "ghost") == std::nullopt);
    CHECK(db.value().shutdown().has_value());
    cleanup(base);
    cleanup(copy);
}

// ----------------------------------------------------------------
// Crash during recovery: recovery's own output is a valid input
// to recovery. The same frozen state recovered from two copies
// gives the same database, and opening the first recovery's
// output (which now contains CLRs and a recovery-end
// checkpoint) gives it again.
// ----------------------------------------------------------------
void crash_during_recovery_idempotent() {
    const std::string base = scratch_path("idem");
    const std::string copy1 = scratch_path("idem-1");
    const std::string copy2 = scratch_path("idem-2");
    cleanup(base);
    cleanup(copy1);
    cleanup(copy2);
    std::map<std::string, std::string> want;
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "a", "1");
        commit_kv(db.value(), "b", "2");
        auto loser = db.value().begin();
        CHECK(loser.has_value());
        if (!loser) return;
        CHECK(loser.value().put("a", bytes_of("evil")).has_value());
        CHECK(loser.value().put("c", bytes_of("evil")).has_value());
        commit_kv(db.value(), "b", "3");  // flush carries the loser
        want = {{"a", "1"}, {"b", "3"}};
        copy_db_files(base, copy1);
        copy_db_files(base, copy2);
    }
    std::map<std::string, std::string> first;
    {
        auto db = Db::open(copy1);
        CHECK(db.has_value());
        if (!db) return;
        first = scan_all(db.value());
        CHECK(first == want);
        // No shutdown: the handle's destruction closes the files
        // with the recovered state in them; the files as they now
        // stand are "recovery crashed after finishing" input.
        copy_db_files(copy1, copy2 + "-again");
    }
    {
        auto db = Db::open(copy2);
        CHECK(db.has_value());
        if (!db) return;
        CHECK(scan_all(db.value()) == want);
        CHECK(db.value().shutdown().has_value());
    }
    {
        auto db = Db::open(copy2 + "-again");
        CHECK(db.has_value());
        if (!db) return;
        CHECK(scan_all(db.value()) == want);
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
    cleanup(copy1);
    cleanup(copy2);
    cleanup(copy2 + "-again");
}

// ----------------------------------------------------------------
// Torn meta, one copy: the survivor serves; the database opens
// with its data intact.
// ----------------------------------------------------------------
void torn_meta_one_copy() {
    for (const PageId victim : {kMetaCopyAPageId, kMetaCopyBPageId}) {
        const std::string base = scratch_path("metaone");
        cleanup(base);
        {
            auto db = Db::open(base);
            CHECK(db.has_value());
            if (!db) return;
            commit_kv(db.value(), "k", "v");
            CHECK(db.value().shutdown().has_value());
        }
        flip_byte(base, victim * kPageSize + 100);
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (db) {
            CHECK(committed_get(db.value(), "k") == "v");
            CHECK(db.value().shutdown().has_value());
        }
        cleanup(base);
    }
}

// ----------------------------------------------------------------
// Torn meta, both copies: the ladder reconstructs the restart
// state from the last EndCheckpoint in the retained log, the
// database opens with its data intact, and afterwards both meta
// copies are valid again (the ladder rewrites both, 03 section
// 6.5).
// ----------------------------------------------------------------
void torn_meta_both_ladder() {
    const std::string base = scratch_path("metaboth");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "k", "v");
        commit_kv(db.value(), "k2", "v2");
        CHECK(db.value().shutdown().has_value());
    }
    flip_byte(base, 100);
    flip_byte(base, kPageSize + 100);
    CHECK(!read_meta_selection(base).any_valid());
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    CHECK(committed_get(db.value(), "k") == "v");
    CHECK(committed_get(db.value(), "k2") == "v2");
    CHECK(db.value().shutdown().has_value());
    const MetaSelection after = read_meta_selection(base);
    CHECK(after.a_valid && after.b_valid);
    cleanup(base);
}

// ----------------------------------------------------------------
// Torn meta, both copies, and the ladder's footing destroyed
// too (the retained log's last EndCheckpoint is corrupt): the
// open has nothing to stand on and fails with Corrupt.
// ----------------------------------------------------------------
void torn_meta_both_no_checkpoint() {
    const std::string base = scratch_path("metanone");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "k", "v");
        CHECK(db.value().shutdown().has_value());
    }
    flip_byte(base, 100);
    flip_byte(base, kPageSize + 100);
    // Destroy EVERY EndCheckpoint in the retained log (the
    // creation one and the shutdown one): with none left, the
    // ladder has nothing to stand on.
    {
        auto reader = LogReader::open(base, kLogSegmentSize);
        CHECK(reader.has_value());
        if (!reader) return;
        auto scanner = reader.value().scanner_from(0);
        std::vector<Lsn> ckpts;
        for (;;) {
            auto item = scanner.next();
            CHECK(item.has_value());
            if (!item || !item.value()) break;
            if (item.value()->decoded.record.type ==
                LogRecordType::kEndCheckpoint) {
                ckpts.push_back(item.value()->lsn);
            }
        }
        CHECK(ckpts.size() == 2);
        for (const Lsn lsn : ckpts) {
            flip_byte(base + ".wal.0000000001", lsn + 10);
        }
    }
    auto db = Db::open(base);
    CHECK(!db.has_value());
    if (!db) CHECK(db.error().error == Error::Corrupt);
    cleanup(base);
}

// ----------------------------------------------------------------
// Torn page WITH a PageImage: after a checkpoint, the root leaf
// is modified (the FPI trigger fires — its stamp predates the
// checkpoint — so a PageImage precedes the Update in the log).
// The frozen DB file's root is then torn; the open repairs it
// from the PageImage and the post-checkpoint value survives.
// ----------------------------------------------------------------
void torn_page_with_page_image() {
    const std::string base = scratch_path("tornfpi");
    const std::string copy = scratch_path("tornfpi-copy");
    cleanup(base);
    cleanup(copy);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "k", "before");
        CHECK(db.value().shutdown().has_value());
    }
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "k", "after");
        copy_db_files(base, copy);
    }
    // Sanity: the frozen log really holds a PageImage for the
    // root page (the FPI fired).
    {
        auto reader = LogReader::open(copy, kLogSegmentSize);
        CHECK(reader.has_value());
        if (!reader) return;
        auto scanner = reader.value().scanner_from(0);
        bool saw_image = false;
        for (;;) {
            auto item = scanner.next();
            CHECK(item.has_value());
            if (!item || !item.value()) break;
            const LogRecord& rec = item.value()->decoded.record;
            if (rec.type == LogRecordType::kPageImage &&
                rec.page_id == kFirstTreePageId) {
                saw_image = true;
            }
        }
        CHECK(saw_image);
    }
    // Tear the frozen root page (a byte in its cell area).
    flip_byte(copy, kFirstTreePageId * kPageSize + 100);
    auto db = Db::open(copy);
    CHECK(db.has_value());
    if (!db) return;
    CHECK(committed_get(db.value(), "k") == "after");
    CHECK(db.value().shutdown().has_value());
    cleanup(base);
    cleanup(copy);
}

// ----------------------------------------------------------------
// Torn page WITHOUT a PageImage: after a clean shutdown every
// page is durable and the log holds no image of the root (the
// fast path certifies it needs none). Tearing the root makes
// the open fail with Corrupt; tearing a non-root leaf lets the
// open succeed but the first access to that page fails with
// Corrupt — detected lazily, never papered over.
// ----------------------------------------------------------------
void torn_page_without_page_image() {
    // Root torn → the open itself fails.
    const std::string base2 = scratch_path("tornbare2");
    cleanup(base2);
    PageId root_id = 0;
    {
        auto db = Db::open(base2);
        CHECK(db.has_value());
        if (!db) return;
        // 100-byte values: a leaf holds only a few dozen cells,
        // so 200 keys force several splits (leaves at pages 2, 3,
        // ..., an internal root above them).
        const std::string big_value(100, 'v');
        for (int i = 0; i < 200; ++i) {
            char key[16];
            std::snprintf(key, sizeof(key), "key%03d", i);
            commit_kv(db.value(), key, big_value);
        }
        CHECK(db.value().shutdown().has_value());
        root_id = read_meta_selection(base2).meta.root_page_id;
    }
    flip_byte(base2, root_id * kPageSize + 100);
    auto bad_root = Db::open(base2);
    CHECK(!bad_root.has_value());
    if (!bad_root) CHECK(bad_root.error().error == Error::Corrupt);
    cleanup(base2);

    // Non-root leaf torn → open succeeds, access fails Corrupt.
    const std::string base3 = scratch_path("tornbare3");
    cleanup(base3);
    {
        auto db = Db::open(base3);
        CHECK(db.has_value());
        if (!db) return;
        // 100-byte values: a leaf holds only a few dozen cells,
        // so 200 keys force several splits (leaves at pages 2, 3,
        // ..., an internal root above them).
        const std::string big_value(100, 'v');
        for (int i = 0; i < 200; ++i) {
            char key[16];
            std::snprintf(key, sizeof(key), "key%03d", i);
            commit_kv(db.value(), key, big_value);
        }
        CHECK(db.value().shutdown().has_value());
    }
    // Page 3 is a leaf (the first split's sibling); it is not the
    // root (the root moved to a later page at the split).
    CHECK(read_meta_selection(base3).meta.root_page_id != 3);
    flip_byte(base3, 3 * kPageSize + 100);
    auto db = Db::open(base3);
    CHECK(db.has_value());
    if (!db) return;
    auto tx = db.value().begin();
    CHECK(tx.has_value());
    if (!tx) return;
    auto scanned = tx.value().scan_range("", "");
    CHECK(!scanned.has_value());
    if (!scanned) CHECK(scanned.error().error == Error::Corrupt);
    cleanup(base3);
}

void write_text_file(const std::string& path, const std::string& text) {
    std::ofstream out(path, std::ios::binary | std::ios::trunc);
    CHECK(out.good());
    out << text;
}

std::string read_text_file(const std::string& path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) return "";
    return {std::istreambuf_iterator<char>(in),
            std::istreambuf_iterator<char>()};
}

// The value of `key=` on the LAST text-log line carrying `tag`
// (e.g. the last "[recovery]" line), parsed as an integer.
std::optional<long> log_value(const std::string& text,
                              const std::string& tag,
                              const std::string& key) {
    const std::size_t line = text.rfind(tag);
    if (line == std::string::npos) return std::nullopt;
    const std::size_t at = text.find(key + "=", line);
    if (at == std::string::npos) return std::nullopt;
    return std::strtol(text.c_str() + at + key.size() + 1, nullptr, 10);
}

// ----------------------------------------------------------------
// Recovery summary line (00 section 5.3) and the fast path's
// read bound (04 section 8): after a clean shutdown over a
// large retained log, the reopening open emits ONE [recovery]
// line whose analysis_bytes is 0 — the fast path verified the
// meta-named EndCheckpoint by a direct positioned read plus
// the stream-size check and scanned no log body at all. After
// a crash, the same line reports the seeded scan's coverage
// and the redo/undo counts of the recovery that ran.
// ----------------------------------------------------------------
void recovery_summary_line() {
    // Clean shutdown → fast path.
    const std::string base = scratch_path("summary");
    cleanup(base);
    ::unlink((base + ".conf").c_str());
    ::unlink((base + ".log").c_str());
    const std::string log_path = base + ".log";
    write_text_file(base + ".conf",
                    "log.file = " + log_path + "\n"
                    "checkpoint.interval_seconds = 0\n"
                    "checkpoint.wal_threshold_bytes = 0\n"
                    "vacuum.interval_seconds = 0\n"
                    "vacuum.dead_percent_threshold = 0\n"
                    "vacuum.delete_threshold = 0\n");
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        for (int i = 0; i < 40; ++i) {
            char key[16];
            std::snprintf(key, sizeof(key), "key%02d", i);
            commit_kv(db.value(), key, "value");
        }
        CHECK(db.value().shutdown().has_value());
    }
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        CHECK(committed_get(db.value(), "key07") == "value");
        CHECK(db.value().shutdown().has_value());
    }
    {
        const std::string text = read_text_file(log_path);
        // Exactly one [recovery] line: the create emitted none,
        // the reopening open emitted its summary.
        std::size_t occurrences = 0;
        for (std::size_t pos = 0;
             (pos = text.find("[recovery]", pos)) != std::string::npos;
             pos += 10) {
            ++occurrences;
        }
        CHECK(occurrences == 1);
        auto restart = log_value(text, "[recovery]", "restart_lsn");
        auto bytes = log_value(text, "[recovery]", "analysis_bytes");
        auto redo = log_value(text, "[recovery]", "redo_count");
        auto undo = log_value(text, "[recovery]", "undo_count");
        CHECK(restart && *restart > 0);
        CHECK(bytes && *bytes == 0);  // the fast path scans nothing
        CHECK(redo && *redo == 0);
        CHECK(undo && *undo == 0);
    }
    cleanup(base);
    ::unlink((base + ".conf").c_str());
    ::unlink((base + ".log").c_str());

    // Crash → seeded recovery with a loser to undo.
    const std::string base2 = scratch_path("summarycrash");
    const std::string copy = scratch_path("summarycrash-copy");
    cleanup(base2);
    cleanup(copy);
    ::unlink((copy + ".conf").c_str());
    ::unlink((copy + ".log").c_str());
    const std::string copy_log = copy + ".log";
    write_text_file(copy + ".conf",
                    "log.file = " + copy_log + "\n"
                    "checkpoint.interval_seconds = 0\n"
                    "checkpoint.wal_threshold_bytes = 0\n"
                    "vacuum.interval_seconds = 0\n"
                    "vacuum.dead_percent_threshold = 0\n"
                    "vacuum.delete_threshold = 0\n");
    {
        auto db = Db::open(base2);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "stay", "1");
        auto loser = db.value().begin();
        CHECK(loser.has_value());
        if (!loser) return;
        CHECK(loser.value().put("ghost", bytes_of("boo")).has_value());
        // A later commit flushes the loser's records into the
        // frozen log.
        commit_kv(db.value(), "stay", "2");
        copy_db_files(base2, copy);
    }
    {
        auto db = Db::open(copy);
        CHECK(db.has_value());
        if (!db) return;
        CHECK(committed_get(db.value(), "stay") == "2");
        CHECK(committed_get(db.value(), "ghost") == std::nullopt);
        CHECK(db.value().shutdown().has_value());
    }
    {
        const std::string text = read_text_file(copy_log);
        auto restart = log_value(text, "[recovery]", "restart_lsn");
        auto bytes = log_value(text, "[recovery]", "analysis_bytes");
        auto redo = log_value(text, "[recovery]", "redo_count");
        auto undo = log_value(text, "[recovery]", "undo_count");
        CHECK(restart && *restart > 0);
        CHECK(bytes && *bytes > 0);   // the seeded scan covered the tail
        CHECK(redo && *redo > 0);     // history was repeated
        CHECK(undo && *undo == 1);    // exactly the one loser
    }
    cleanup(base2);
    cleanup(copy);
    ::unlink((copy + ".conf").c_str());
    ::unlink((copy + ".log").c_str());
}

// ----------------------------------------------------------------
// Seeded torn tail: garbage appended after the last valid
// record of a crashed session's log. The seeded scan (from the
// meta-named checkpoint's begin LSN) must stop at the garbage:
// analysis reports the valid end at the last valid record, and
// the reopened database holds exactly the committed prefix.
// ----------------------------------------------------------------
void seeded_torn_tail() {
    const std::string base = scratch_path("torntail");
    const std::string copy = scratch_path("torntail-copy");
    cleanup(base);
    cleanup(copy);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "a", "1");
        CHECK(db.value().shutdown().has_value());
    }
    std::uint64_t valid_end = 0;
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "tail", "kept");
        copy_db_files(base, copy);
        auto reader = LogReader::open(copy, kLogSegmentSize);
        CHECK(reader.has_value());
        if (reader) valid_end = reader.value().stream_size();
    }
    CHECK(segment_files(copy).size() == 1);
    // Append garbage past the last valid record.
    {
        const std::string segment = copy + ".wal.0000000001";
        std::vector<std::byte> bytes = read_whole_file(segment);
        CHECK(bytes.size() == valid_end);
        for (int i = 0; i < 37; ++i) {
            bytes.push_back(static_cast<std::byte>(0xA5 + i));
        }
        write_whole_file(segment, bytes);
    }
    {
        auto reader = LogReader::open(copy, kLogSegmentSize);
        CHECK(reader.has_value());
        if (!reader) return;
        const MetaPage meta = read_meta_selection(copy).meta;
        CHECK(!meta.clean_shutdown ||
              reader.value().stream_size() != meta.log_end_at_shutdown);
        auto analysis = analyze_log(reader.value(), meta);
        CHECK(analysis.has_value());
        if (analysis) {
            CHECK(!analysis.value().fast_path);
            CHECK(analysis.value().valid_log_end == valid_end);
        }
    }
    {
        auto db = Db::open(copy);
        CHECK(db.has_value());
        if (!db) return;
        CHECK(committed_get(db.value(), "a") == "1");
        CHECK(committed_get(db.value(), "tail") == "kept");
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
    cleanup(copy);
}

}  // namespace

int main() {
    graceful_restart_fast_path();
    recovery_summary_line();
    seeded_torn_tail();
    crash_restart();
    crash_during_recovery_idempotent();
    torn_meta_one_copy();
    torn_meta_both_ladder();
    torn_meta_both_no_checkpoint();
    torn_page_with_page_image();
    torn_page_without_page_image();
    if (failures == 0) {
        std::printf("restart_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "restart_test: %d failure(s)\n", failures);
    return 1;
}
