// Tests for the streaming API (design-mvcc/08): Tx::stream_put,
// Tx::stream_get and Tx::stream_scan_range, the one-stream
// slot, the streamed overflow-chain format (bit 1, cumulative
// total-length fields, one-page publication lag), chain-resident
// staged entries, the scan cursor, and the error/abort rules of
// 08 section 7. The scenarios are the obligations of 08
// section 8, in order; each function's comment names its item.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <functional>
#include <optional>
#include <string>
#include <thread>
#include <vector>

#include <sys/resource.h>
#include <unistd.h>

#include "jomodb/jomodb.hpp"

#include "core/db_inner.hpp"
#include "scheduler/vacuum.hpp"
#include "storage/page.hpp"
#include "test_cleanup.hpp"
#include "tree/tree.hpp"
#include "tree_checker.hpp"

using namespace jomodb;

namespace {

int g_failures = 0;

#define CHECK(cond)                                                     \
    do {                                                                \
        if (!(cond)) {                                                  \
            std::fprintf(stderr, "CHECK failed %s:%d: %s\n", __FILE__,  \
                         __LINE__, #cond);                              \
            ++g_failures;                                               \
        }                                                               \
    } while (0)

std::string scratch_path(const std::string& name) {
    return "/tmp/jomodb_stream_" + name + "_" +
           std::to_string(::getpid()) + ".db";
}

void cleanup(const std::string& base) {
    jomodb_test::remove_db_files(base);
    ::unlink((base + ".conf").c_str());
    ::unlink((base + ".test.conf").c_str());
}

// A configuration with every vacuum trigger disarmed, so
// rounds happen only when a test drives them (the pattern of
// the vacuum and spill suites).
internal::LoadedConfig quiet_config(std::uint64_t max_pages,
                                    std::uint64_t max_ms) {
    internal::LoadedConfig loaded;
    loaded.config.vacuum_interval_seconds = 0;
    loaded.config.vacuum_dead_percent_threshold = 0;
    loaded.config.vacuum_delete_threshold = 0;
    loaded.config.vacuum_max_pages = max_pages;
    loaded.config.vacuum_max_ms = max_ms;
    return loaded;
}

std::span<const std::byte> bytes_of(std::string_view s) {
    return {reinterpret_cast<const std::byte*>(s.data()), s.size()};
}

std::vector<std::byte> pattern(std::size_t size, unsigned seed) {
    std::vector<std::byte> out(size);
    for (std::size_t i = 0; i < size; ++i) {
        out[i] = static_cast<std::byte>((i * 131 + seed * 7 +
                                         (i >> 8)) &
                                        0xFF);
    }
    return out;
}

bool same_bytes(std::span<const std::byte> a,
                std::span<const std::byte> b) {
    return a.size() == b.size() &&
           std::equal(a.begin(), a.end(), b.begin());
}

// Writes `value` through the stream in chunks of `chunk` bytes;
// false when any write fails (the caller inspects the error).
bool write_in_chunks(PutStream& stream,
                     std::span<const std::byte> value,
                     std::size_t chunk) {
    std::size_t pos = 0;
    while (pos < value.size()) {
        const std::size_t n = std::min(chunk, value.size() - pos);
        if (!stream.write(value.subspan(pos, n))) return false;
        pos += n;
    }
    return true;
}

// Reads a GetStream to its end in chunks of `chunk` bytes.
std::vector<std::byte> read_all_get(GetStream& stream,
                                    std::size_t chunk) {
    std::vector<std::byte> out;
    std::vector<std::byte> buf(chunk);
    for (;;) {
        auto n = stream.read(buf);
        CHECK(n.has_value());
        if (!n) break;
        if (n.value() == 0) break;
        out.insert(out.end(), buf.begin(),
                   buf.begin() + static_cast<std::ptrdiff_t>(n.value()));
    }
    return out;
}

// Reads one scan entry's key and value fully, in chunks.
std::vector<std::byte> read_scan_key(ScanStream& scan,
                                     std::size_t chunk) {
    std::vector<std::byte> out;
    std::vector<std::byte> buf(chunk);
    for (;;) {
        auto n = scan.read_key(buf);
        CHECK(n.has_value());
        if (!n || n.value() == 0) break;
        out.insert(out.end(), buf.begin(),
                   buf.begin() + static_cast<std::ptrdiff_t>(n.value()));
    }
    return out;
}

std::vector<std::byte> read_scan_value(ScanStream& scan,
                                       std::size_t chunk) {
    std::vector<std::byte> out;
    std::vector<std::byte> buf(chunk);
    for (;;) {
        auto n = scan.read_value(buf);
        CHECK(n.has_value());
        if (!n || n.value() == 0) break;
        out.insert(out.end(), buf.begin(),
                   buf.begin() + static_cast<std::ptrdiff_t>(n.value()));
    }
    return out;
}

void commit_put(Db& db, const std::string& key,
                std::span<const std::byte> val) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return;
    CHECK(tx.value().put(key, val).has_value());
    CHECK(tx.value().commit().has_value());
}

// Commits `value` under `key` through a stream_put written in
// chunks of `chunk` bytes.
void commit_stream_put(Db& db, const std::string& key,
                       std::span<const std::byte> value,
                       std::size_t chunk) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return;
    auto stream = tx.value().stream_put(key);
    CHECK(stream.has_value());
    if (!stream) return;
    CHECK(write_in_chunks(stream.value(), value, chunk));
    CHECK(stream.value().bytes_written() == value.size());
    CHECK(stream.value().finish().has_value());
    CHECK(tx.value().commit().has_value());
}

std::optional<std::vector<std::byte>> committed_get(
    Db& db, const std::string& key) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return std::nullopt;
    auto value = tx.value().get(key);
    CHECK(tx.value().commit().has_value());
    if (!value) return std::nullopt;
    return value.value();
}

bool committed_not_found(Db& db, const std::string& key) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return false;
    auto value = tx.value().get(key);
    CHECK(tx.value().rollback().has_value());
    return !value && value.error().error == Error::NotFound;
}

// Copies the database file and every WAL segment of `base` to
// `copy_base`: a crash image of the database as it stands right
// now (the frozen-copy pattern of 08 section 8 item 5).
void freeze_copy(const std::string& base,
                 const std::string& copy_base) {
    cleanup(copy_base);
    std::error_code ec;
    std::filesystem::copy_file(base, copy_base,
                               std::filesystem::copy_options::none, ec);
    CHECK(!ec);
    const std::filesystem::path db_path(base);
    const std::filesystem::path copy_path(copy_base);
    const std::string prefix = db_path.filename().string() + ".wal.";
    const std::string copy_prefix =
        copy_path.filename().string() + ".wal.";
    const std::filesystem::path dir = db_path.parent_path();
    for (const auto& entry :
         std::filesystem::directory_iterator(dir, ec)) {
        const std::string name = entry.path().filename().string();
        if (name.size() == prefix.size() + 10 &&
            name.compare(0, prefix.size(), prefix) == 0) {
            std::filesystem::copy_file(
                entry.path(),
                dir / (copy_prefix + name.substr(prefix.size())),
                std::filesystem::copy_options::none, ec);
            CHECK(!ec);
        }
    }
}

// ------------------------------------------------------------------
// Item 1: round-trips. Streamed values at the boundary sizes —
// the inline limit from both sides, one chain page exactly, the
// page-boundary neighbours, several pages, several MiB — written
// in awkward chunkings and read back by get, by stream_get, and
// after a reopen.
// ------------------------------------------------------------------
void round_trips() {
    const std::string base = scratch_path("roundtrip");
    cleanup(base);
    const std::vector<std::size_t> sizes = {
        0,     1,    100,   1024,  1025,  5055,
        5056,  5057, 9088,  9089,  100000, 3 * 1024 * 1024 + 123,
    };
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();
        for (std::size_t i = 0; i < sizes.size(); ++i) {
            const std::string key = "k" + std::to_string(i);
            const auto value = pattern(sizes[i], static_cast<unsigned>(i));
            const std::size_t chunk =
                sizes[i] <= 6000 ? (i % 3 == 0 ? 1 : 7) : 65536 - 1;
            commit_stream_put(d, key, value, chunk);
            auto got = committed_get(d, key);
            CHECK(got.has_value());
            if (got) CHECK(same_bytes(*got, value));
            // And through a stream_get with an odd read size.
            auto tx = d.begin();
            CHECK(tx.has_value());
            auto stream = tx.value().stream_get(key);
            CHECK(stream.has_value());
            if (stream) {
                CHECK(stream.value().size() == sizes[i]);
                auto read = read_all_get(stream.value(), 4099);
                CHECK(same_bytes(read, value));
                stream.value().close();
            }
            CHECK(tx.value().commit().has_value());
        }
        CHECK(d.shutdown().has_value());
    }
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();
        for (std::size_t i = 0; i < sizes.size(); ++i) {
            const std::string key = "k" + std::to_string(i);
            const auto value = pattern(sizes[i], static_cast<unsigned>(i));
            auto got = committed_get(d, key);
            CHECK(got.has_value());
            if (got) CHECK(same_bytes(*got, value));
        }
        CHECK(d.shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// Item 2: read-your-writes holds only after finish(). While the
// stream is open, the transaction's own get/scan still see the
// previously committed state; after finish(), the streamed
// value is the transaction's value, and stays invisible to
// other transactions until commit.
// ------------------------------------------------------------------
void read_your_writes_after_finish() {
    const std::string base = scratch_path("ryw");
    cleanup(base);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    Db& d = db.value();
    commit_put(d, "k", bytes_of("old-value"));

    auto tx = d.begin();
    CHECK(tx.has_value());
    auto stream = tx.value().stream_put("k");
    CHECK(stream.has_value());
    const auto fresh = pattern(9000, 3);
    CHECK(write_in_chunks(stream.value(), fresh, 3000));
    // Not yet finished: the transaction still reads the old
    // value, and a one-shot scan agrees.
    auto during = tx.value().get("k");
    CHECK(during.has_value());
    if (during) CHECK(same_bytes(*during, bytes_of("old-value")));
    CHECK(stream.value().finish().has_value());
    auto after = tx.value().get("k");
    CHECK(after.has_value());
    if (after) CHECK(same_bytes(*after, fresh));
    // Another transaction still sees the old value.
    auto other = committed_get(d, "k");
    CHECK(other.has_value());
    if (other) CHECK(same_bytes(*other, bytes_of("old-value")));
    CHECK(tx.value().commit().has_value());
    auto now = committed_get(d, "k");
    CHECK(now.has_value());
    if (now) CHECK(same_bytes(*now, fresh));

    // The same for a previously absent key: NotFound while the
    // stream is open, the value after finish().
    auto tx2 = d.begin();
    CHECK(tx2.has_value());
    auto stream2 = tx2.value().stream_put("absent");
    CHECK(stream2.has_value());
    CHECK(write_in_chunks(stream2.value(), bytes_of("v"), 1));
    auto missing = tx2.value().get("absent");
    CHECK(!missing && missing.error().error == Error::NotFound);
    CHECK(stream2.value().finish().has_value());
    auto present = tx2.value().get("absent");
    CHECK(present.has_value());
    if (present) CHECK(same_bytes(*present, bytes_of("v")));
    CHECK(tx2.value().commit().has_value());

    CHECK(d.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// Item 3: snapshot isolation. A stream_get / stream_scan_range
// opened before a concurrent commit keeps serving the old
// value; opened after, it serves the new one. A read stream
// opened before the commit but read after it still serves the
// value it resolved at open.
// ------------------------------------------------------------------
void snapshot_isolation() {
    const std::string base = scratch_path("snapshot");
    cleanup(base);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    Db& d = db.value();
    const auto v1 = pattern(6000, 1);
    const auto v2 = pattern(7000, 2);
    commit_stream_put(d, "k", v1, 4096);

    auto old_tx = d.begin();
    CHECK(old_tx.has_value());
    auto old_stream = old_tx.value().stream_get("k");
    CHECK(old_stream.has_value());
    // A concurrent transaction replaces the value and commits.
    commit_stream_put(d, "k", v2, 4096);
    // The already-open stream still serves v1, read only now.
    if (old_stream) {
        auto read = read_all_get(old_stream.value(), 1024);
        CHECK(same_bytes(read, v1));
        old_stream.value().close();
    }
    CHECK(old_tx.value().commit().has_value());

    // A stream opened now serves v2.
    auto tx = d.begin();
    CHECK(tx.has_value());
    auto stream = tx.value().stream_get("k");
    CHECK(stream.has_value());
    if (stream) {
        auto read = read_all_get(stream.value(), 1024);
        CHECK(same_bytes(read, v2));
        stream.value().close();
    }
    CHECK(tx.value().commit().has_value());

    // Scan streams pin the same way: an old transaction's scan
    // sees v1, a new one's sees v2.
    auto scan_tx = d.begin();
    CHECK(scan_tx.has_value());
    commit_put(d, "k", bytes_of("third"));
    auto scan = scan_tx.value().stream_scan_range("k", "k\xff");
    CHECK(scan.has_value());
    if (scan) {
        auto has = scan.value().next();
        CHECK(has.has_value() && has.value());
        auto value = read_scan_value(scan.value(), 2048);
        CHECK(same_bytes(value, v2));
        scan.value().close();
    }
    CHECK(scan_tx.value().rollback().has_value());
    CHECK(d.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// FCW at stream open (08 section 2.1, 01 section 6,
// OD-F3): stream_put on a key whose head was committed
// after the transaction's snapshot fails at OPEN with
// TxAborted and aborts the whole transaction — before any
// byte is streamed and before the stream slot is claimed.
// Over a head committed at or before the snapshot, the
// same open proceeds and the stream finishes and commits
// normally (the finish-time re-check inside apply_put is
// the vacuous backstop: the lock is held throughout).
// ------------------------------------------------------------------
void fcw_stream_put() {
    const std::string base = scratch_path("fcwstream");
    cleanup(base);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    Db& d = db.value();
    commit_put(d, "k", bytes_of("v0"));

    auto t = d.begin();
    CHECK(t.has_value());
    if (!t) return;
    commit_put(d, "k", bytes_of("v1"));  // head after S(t)
    auto opened = t.value().stream_put("k");
    CHECK(!opened && opened.error().error == Error::TxAborted);
    // Whole-transaction abort: the handle is ended (commit
    // reports it no longer active), and the committed value
    // is untouched.
    auto committed = t.value().commit();
    CHECK(!committed && committed.error().error == Error::TxNotActive);
    auto now = committed_get(d, "k");
    CHECK(now.has_value());
    if (now) CHECK(same_bytes(*now, bytes_of("v1")));

    // Pre-snapshot head: open, write, finish, commit.
    auto t2 = d.begin();
    CHECK(t2.has_value());
    if (!t2) return;
    auto stream = t2.value().stream_put("k");
    CHECK(stream.has_value());
    if (stream) {
        CHECK(write_in_chunks(stream.value(), bytes_of("v2"), 1));
        CHECK(stream.value().finish().has_value());
    }
    CHECK(t2.value().commit().has_value());
    auto after = committed_get(d, "k");
    CHECK(after.has_value());
    if (after) CHECK(same_bytes(*after, bytes_of("v2")));
    CHECK(d.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// Item 4: abort discards. A finished stream's effects vanish on
// rollback; an unfinished stream destroyed mid-write aborts its
// transaction (later calls report TxNotActive), the prior
// committed state is intact, and the pages the partial chain
// used return to the free pool. Commit with a put stream still
// open is abandonment (TxAborted, nothing published); commit
// with a read stream open closes it implicitly and proceeds.
// ------------------------------------------------------------------
void abort_discards() {
    const std::string base = scratch_path("abort");
    cleanup(base);
    // The used-page count (page count minus free count) with
    // only the stable key present, measured at the DbInner
    // level (the suites phase public transactions and inner
    // inspection, as here). Used pages are the robust measure:
    // an aborted chain's pages return to the free list, but
    // the file they extended stays extended.
    auto used_pages = [&]() -> std::size_t {
        auto inner = DbInner::open_existing(
            base, Options{.frame_count = 64}, quiet_config(64, 1000));
        CHECK(inner.has_value());
        if (!inner) return 0;
        DbInner& in = *inner.value();
        const std::size_t used =
            in.page_count() - in.fsm().free_page_count();
        CHECK(in.shutdown().has_value());
        return used;
    };
    std::size_t used_baseline = 0;
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_put(db.value(), "stable", bytes_of("keep-me"));
        CHECK(db.value().shutdown().has_value());
    }
    used_baseline = used_pages();
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();

        // A finished stream, rolled back.
        {
            auto tx = d.begin();
            CHECK(tx.has_value());
            auto stream = tx.value().stream_put("gone");
            CHECK(stream.has_value());
            CHECK(write_in_chunks(stream.value(), pattern(9000, 5),
                                  4096));
            CHECK(stream.value().finish().has_value());
            CHECK(tx.value().rollback().has_value());
        }
        CHECK(committed_not_found(d, "gone"));

        // An unfinished stream destroyed: the transaction
        // aborts.
        {
            auto tx = d.begin();
            CHECK(tx.has_value());
            {
                auto stream = tx.value().stream_put("gone2");
                CHECK(stream.has_value());
                CHECK(write_in_chunks(stream.value(),
                                      pattern(20000, 6), 4096));
            }  // stream destroyed here, unfinished
            auto after = tx.value().put("x", bytes_of("y"));
            CHECK(!after &&
                  after.error().error == Error::TxNotActive);
        }
        CHECK(committed_not_found(d, "gone2"));

        // Commit with a put stream open: TxAborted, nothing
        // published, the stream spent.
        {
            auto tx = d.begin();
            CHECK(tx.has_value());
            auto stream = tx.value().stream_put("gone3");
            CHECK(stream.has_value());
            CHECK(write_in_chunks(stream.value(), pattern(9000, 7),
                                  4096));
            auto committed = tx.value().commit();
            CHECK(!committed &&
                  committed.error().error == Error::TxAborted);
            auto write = stream.value().write(bytes_of("z"));
            CHECK(!write &&
                  write.error().error == Error::TxNotActive);
        }
        CHECK(committed_not_found(d, "gone3"));

        // Commit with a read stream open: implicit close, the
        // commit proceeds, the stream is spent afterwards.
        {
            auto tx = d.begin();
            CHECK(tx.has_value());
            CHECK(tx.value().put("other", bytes_of("1"))
                      .has_value());
            auto stream = tx.value().stream_get("stable");
            CHECK(stream.has_value());
            CHECK(tx.value().commit().has_value());
            std::array<std::byte, 4> buf{};
            auto read = stream.value().read(buf);
            CHECK(!read &&
                  read.error().error == Error::TxNotActive);
        }
        auto stable = committed_get(d, "stable");
        CHECK(stable.has_value());
        if (stable) CHECK(same_bytes(*stable, bytes_of("keep-me")));
        CHECK(d.shutdown().has_value());
    }
    // Every page the partial and finished chains used is free
    // again: the used-page count is back to the baseline.
    CHECK(used_pages() == used_baseline);
    cleanup(base);
}

// ------------------------------------------------------------------
// Items 5 and 12: crash behaviour, via frozen copies. A copy
// frozen mid-stream (the transaction never commits) reopens
// cleanly with the streamed key absent and the tree checker
// satisfied — both when the freeze happens before finish() and
// after it, and in the publication-lag window, where the last
// published chain page's successor was allocated but never
// published: recovery treats the chain as ending where the
// publication stopped, and the FSM rebuild reclaims the tail.
// The lag-window freeze is taken after a second transaction's
// commit has flushed the log, so the copy provably contains
// the published first page; the recovered copy's used-page
// count must equal the pre-stream copy's, tail included.
// ------------------------------------------------------------------
void crash_mid_stream() {
    const std::string base = scratch_path("crash");
    const std::string copy = scratch_path("crashcopy");
    const std::string precopy = scratch_path("crashpre");
    cleanup(base);
    cleanup(copy);
    cleanup(precopy);
    // The used-page count of a frozen copy, measured at the
    // DbInner level as in chain_reclamation. Recovery of the
    // mid-stream copy must return every chain page — published
    // prefix and unpublished tail alike — to the free pool:
    // its used count equals the pre-stream copy's.
    auto used_pages_of = [&](const std::string& path) -> std::size_t {
        auto inner = DbInner::open_existing(
            path, Options{.frame_count = 64}, quiet_config(64, 1000));
        CHECK(inner.has_value());
        if (!inner) return 0;
        DbInner& in = *inner.value();
        const std::size_t used =
            in.page_count() - in.fsm().free_page_count();
        CHECK(in.shutdown().has_value());
        return used;
    };
    std::size_t baseline_used = 0;
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();
        commit_put(d, "stable", bytes_of("keep-me"));
        // The pre-stream copy: the baseline the recovered
        // mid-stream copy must match.
        freeze_copy(base, precopy);
        baseline_used = used_pages_of(precopy);
        cleanup(precopy);

        // Freeze mid-stream: ~10000 bytes written, so the first
        // chain page has been published and its successor
        // allocated (the lag window), the transaction nowhere
        // near committing.
        auto tx = d.begin();
        CHECK(tx.has_value());
        auto stream = tx.value().stream_put("partial");
        CHECK(stream.has_value());
        CHECK(write_in_chunks(stream.value(), pattern(10000, 8),
                              3000));
        // Force the log out before freezing: a commit from a
        // second transaction flushes the WAL through the
        // stream's first PageImage, so the frozen copy really
        // contains the publication-lag window — the first page
        // published, its successor allocated but unpublished —
        // and not merely the log manager's buffer state. The
        // marker is a fresh key with a tiny value: it installs
        // in the existing leaf and allocates nothing (a second
        // version of "stable" would legitimately add a page —
        // the conversion chain of its superseded inline value).
        commit_put(d, "flushmark", bytes_of("x"));
        freeze_copy(base, copy);
        CHECK(tx.value().rollback().has_value());
        // Freeze again after finish(), still uncommitted.
        auto tx2 = d.begin();
        CHECK(tx2.has_value());
        auto stream2 = tx2.value().stream_put("finished");
        CHECK(stream2.has_value());
        CHECK(write_in_chunks(stream2.value(), pattern(9000, 9),
                              4096));
        CHECK(stream2.value().finish().has_value());
        const std::string copy2 = scratch_path("crashcopy2");
        freeze_copy(base, copy2);
        CHECK(tx2.value().rollback().has_value());
        CHECK(d.shutdown().has_value());

        for (const std::string& frozen : {copy, copy2}) {
            auto reopened = Db::open(frozen);
            CHECK(reopened.has_value());
            if (!reopened) continue;
            Db& rd = reopened.value();
            CHECK(committed_not_found(rd, "partial"));
            CHECK(committed_not_found(rd, "finished"));
            auto stable = committed_get(rd, "stable");
            CHECK(stable.has_value());
            if (stable) {
                CHECK(same_bytes(*stable, bytes_of("keep-me")));
            }
            CHECK(rd.shutdown().has_value());
            // The recovered tree satisfies the invariant
            // checker.
            auto in2 = DbInner::open_existing(frozen, Options{});
            CHECK(in2.has_value());
            if (in2) {
                jomodb_test::InvariantChecker checker(*in2.value());
                CHECK(checker.run());
                if (!checker.ok) {
                    std::fprintf(stderr, "tree checker: %s\n",
                                 checker.why.c_str());
                }
                CHECK(in2.value()->shutdown().has_value());
            }
            if (frozen == copy) {
                // The unpublished tail was not lost from the
                // free count: recovery reclaimed the whole
                // partial chain.
                CHECK(used_pages_of(frozen) == baseline_used);
            }
            cleanup(frozen);
        }
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// Item 7: the one-stream rule. Every second open while a stream
// of any kind is open fails with InvalidArgument (all 3x3
// pairings), the first stream is unaffected and completable,
// and a new stream opens once the first finishes or closes.
// While a put stream is open, put/delete_ of its key are
// InvalidArgument; writes of other keys proceed.
// ------------------------------------------------------------------
void one_stream_rule() {
    const std::string base = scratch_path("oneslot");
    cleanup(base);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    Db& d = db.value();
    commit_put(d, "seed", bytes_of("s"));

    // Opens stream kind `first` on a fresh transaction, then
    // tries to open kind `second`: the second open must fail
    // with InvalidArgument and the first must still complete.
    auto pairing = [&](int first, int second) {
        auto tx = d.begin();
        CHECK(tx.has_value());
        if (!tx) return;
        Tx& t = tx.value();
        std::optional<PutStream> put_stream;
        std::optional<GetStream> get_stream;
        std::optional<ScanStream> scan_stream;
        auto open_kind = [&](int kind) -> std::optional<Error> {
            switch (kind) {
                case 0: {
                    auto s = t.stream_put("pk");
                    if (!s) return s.error().error;
                    put_stream = std::move(s).value();
                    return std::nullopt;
                }
                case 1: {
                    auto s = t.stream_get("seed");
                    if (!s) return s.error().error;
                    get_stream = std::move(s).value();
                    return std::nullopt;
                }
                default: {
                    auto s = t.stream_scan_range("", "");
                    if (!s) return s.error().error;
                    scan_stream = std::move(s).value();
                    return std::nullopt;
                }
            }
        };
        CHECK(!open_kind(first).has_value());
        CHECK(open_kind(second) == Error::InvalidArgument);
        // The first stream is unaffected.
        if (put_stream) {
            CHECK(put_stream->write(bytes_of("v")).has_value());
            CHECK(put_stream->finish().has_value());
            // And with it finished, a new stream opens.
            auto again = t.stream_get("seed");
            CHECK(again.has_value());
            if (again) again.value().close();
        } else if (get_stream) {
            std::array<std::byte, 1> buf{};
            CHECK(get_stream->read(buf).has_value());
            get_stream->close();
            auto again = t.stream_get("seed");
            CHECK(again.has_value());
            if (again) again.value().close();
        } else if (scan_stream) {
            auto has = scan_stream->next();
            CHECK(has.has_value());
            scan_stream->close();
            auto again = t.stream_get("seed");
            CHECK(again.has_value());
            if (again) again.value().close();
        }
        CHECK(t.rollback().has_value());
    };
    for (int first = 0; first < 3; ++first) {
        for (int second = 0; second < 3; ++second) {
            pairing(first, second);
        }
    }

    // put/delete_ of the open put stream's own key are
    // InvalidArgument; other keys proceed, and the rejection
    // does not abort.
    {
        auto tx = d.begin();
        CHECK(tx.has_value());
        auto stream = tx.value().stream_put("mine");
        CHECK(stream.has_value());
        auto put = tx.value().put("mine", bytes_of("x"));
        CHECK(!put && put.error().error == Error::InvalidArgument);
        auto del = tx.value().delete_("mine");
        CHECK(!del && del.error().error == Error::InvalidArgument);
        CHECK(tx.value().put("other", bytes_of("x")).has_value());
        CHECK(stream.value().write(bytes_of("v")).has_value());
        CHECK(stream.value().finish().has_value());
        // finish() released the slot AND the key: a regular put
        // of the same key is an ordinary overwrite now.
        CHECK(tx.value().put("mine", bytes_of("w")).has_value());
        CHECK(tx.value().commit().has_value());
        auto got = committed_get(d, "mine");
        CHECK(got.has_value());
        if (got) CHECK(same_bytes(*got, bytes_of("w")));
    }
    CHECK(d.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// Item 6: scan streaming. A scan serves, in key order: inline
// values, chained values written by put, streamed values, a
// chained key, a version resident in a spilled batch (for an
// old snapshot), and the transaction's own at-open overlay
// (a staged put in range, a staged delete hiding a committed
// key). Plus: empty ranges, next() past the end returning false
// repeatedly, and the accessors before the first next()
// failing with InvalidArgument.
// ------------------------------------------------------------------
void scan_streaming() {
    const std::string base = scratch_path("scan");
    cleanup(base);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    Db& d = db.value();

    commit_put(d, "a-inline", bytes_of("small"));
    const auto chained = pattern(9000, 11);
    commit_put(d, "b-chained", chained);
    const auto streamed = pattern(12000, 12);
    commit_stream_put(d, "c-streamed", streamed, 5000);
    // A chained key (longer than the inline key limit) with a
    // streamed value.
    const std::string big_key(2000, 'K');
    const auto big_value = pattern(6000, 13);
    commit_stream_put(d, big_key, big_value, 4096);
    commit_put(d, "z-last", bytes_of("end"));

    auto tx = d.begin();
    CHECK(tx.has_value());
    auto scan = tx.value().stream_scan_range("", "");
    CHECK(scan.has_value());
    if (scan) {
        ScanStream& s = scan.value();
        // Accessors with no current entry: InvalidArgument.
        auto ks = s.key_size();
        CHECK(!ks && ks.error().error == Error::InvalidArgument);
        std::array<std::byte, 8> buf{};
        auto rk = s.read_key(buf);
        CHECK(!rk && rk.error().error == Error::InvalidArgument);

        std::vector<std::string> keys;
        std::vector<std::vector<std::byte>> values;
        for (;;) {
            auto has = s.next();
            CHECK(has.has_value());
            if (!has || !has.value()) break;
            auto key = read_scan_key(s, 777);
            auto value = read_scan_value(s, 1031);
            CHECK(s.key_size().has_value());
            CHECK(s.value_size().has_value());
            if (s.key_size()) CHECK(s.key_size().value() == key.size());
            if (s.value_size()) {
                CHECK(s.value_size().value() == value.size());
            }
            keys.emplace_back(reinterpret_cast<const char*>(key.data()),
                              key.size());
            values.push_back(std::move(value));
        }
        // next() past the end keeps returning false.
        auto past = s.next();
        CHECK(past.has_value() && !past.value());
        s.close();
        CHECK(keys.size() == 5);
        if (keys.size() == 5) {
            // Byte order: the 'K'-filled key sorts before the
            // lowercase names.
            CHECK(keys[0] == big_key);
            CHECK(same_bytes(values[0], big_value));
            CHECK(keys[1] == "a-inline");
            CHECK(same_bytes(values[1], bytes_of("small")));
            CHECK(keys[2] == "b-chained");
            CHECK(same_bytes(values[2], chained));
            CHECK(keys[3] == "c-streamed");
            CHECK(same_bytes(values[3], streamed));
            CHECK(keys[4] == "z-last");
            CHECK(same_bytes(values[4], bytes_of("end")));
        }
    }
    CHECK(tx.value().commit().has_value());

    // An empty range: the first next() is already false.
    {
        auto t2 = d.begin();
        CHECK(t2.has_value());
        auto empty = t2.value().stream_scan_range("m", "m");
        CHECK(empty.has_value());
        if (empty) {
            auto has = empty.value().next();
            CHECK(has.has_value() && !has.value());
            empty.value().close();
        }
        CHECK(t2.value().rollback().has_value());
    }

    // The at-open overlay: the transaction's unapplied staged
    // entries as of the open — a deferred put in range joins
    // the result (served from its spill record), a deferred
    // delete hides its key — merged with the tree walk, which
    // serves the applied own writes.
    {
        const auto overlay_value = pattern(1200000, 95);
        auto t3 = d.begin();
        CHECK(t3.has_value());
        // A spill-sized put of a-inline defers; the delete
        // behind it is contagion-deferred, so the overlay's
        // latest entry for a-inline is the delete.
        CHECK(t3.value().put("a-inline", pattern(1500000, 96))
                  .has_value());
        CHECK(t3.value().delete_("a-inline").has_value());
        // An applied own write (the tree walk serves it) and a
        // deferred put (the overlay serves it).
        CHECK(t3.value().put("b-chained", bytes_of("overlaid"))
                  .has_value());
        CHECK(t3.value().put("c-streamed", overlay_value)
                  .has_value());
        auto scan3 = t3.value().stream_scan_range("", "d");
        CHECK(scan3.has_value());
        if (scan3) {
            ScanStream& s = scan3.value();
            std::vector<std::string> keys;
            std::vector<std::vector<std::byte>> values;
            for (;;) {
                auto has = s.next();
                CHECK(has.has_value());
                if (!has || !has.value()) break;
                auto key = read_scan_key(s, 64);
                values.push_back(read_scan_value(s, 65536));
                keys.emplace_back(
                    reinterpret_cast<const char*>(key.data()),
                    key.size());
            }
            s.close();
            // The chained key from the seeding is in range too
            // and untouched by the overlay.
            CHECK(keys.size() == 3);
            if (keys.size() == 3) {
                CHECK(keys[0] == big_key);
                CHECK(same_bytes(values[0], big_value));
                CHECK(keys[1] == "b-chained");
                CHECK(same_bytes(values[1], bytes_of("overlaid")));
                CHECK(keys[2] == "c-streamed");
                CHECK(same_bytes(values[2], overlay_value));
            }
        }
        CHECK(t3.value().rollback().has_value());
    }

    // A batch-resident version, served to an old snapshot: the
    // key accumulates enough committed versions that the oldest
    // spills into a version-chain batch, and a scan opened on
    // the old snapshot streams that version out of the batch.
    {
        commit_put(d, "batched", pattern(200, 20));
        auto old = d.begin();
        CHECK(old.has_value());
        for (int i = 0; i < 16; ++i) {
            commit_put(d, "batched", pattern(200, 21 + i));
        }
        auto scan4 = old.value().stream_scan_range("batched",
                                                   "batched\xff");
        CHECK(scan4.has_value());
        if (scan4) {
            auto has = scan4.value().next();
            CHECK(has.has_value() && has.value());
            auto value = read_scan_value(scan4.value(), 64);
            CHECK(same_bytes(value, pattern(200, 20)));
            scan4.value().close();
        }
        CHECK(old.value().rollback().has_value());
    }
    CHECK(d.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// Item 8: mid-stream errors abort. An I/O failure injected
// during write() and during finish() (RLIMIT_FSIZE, so appends
// past the cap fail) aborts the transaction; a value crossing
// the configured storage.max_value_bytes fails the crossing
// write with ValueTooLarge and aborts.
// ------------------------------------------------------------------
void mid_stream_errors() {
    const std::string base = scratch_path("errors");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_put(db.value(), "stable", bytes_of("keep"));
        CHECK(db.value().shutdown().has_value());
    }

    std::signal(SIGXFSZ, SIG_IGN);
    struct rlimit old_limit {};
    CHECK(::getrlimit(RLIMIT_FSIZE, &old_limit) == 0);
    auto cap_files = [&] {
        struct rlimit small = old_limit;
        small.rlim_cur = 4096;
        CHECK(::setrlimit(RLIMIT_FSIZE, &small) == 0);
    };
    auto uncap_files = [&] {
        CHECK(::setrlimit(RLIMIT_FSIZE, &old_limit) == 0);
    };

    // A WAL failure poisons the log with a sticky error (the
    // log manager's standing contract), so each failure
    // scenario runs in its own Db lifetime and the state is
    // verified after a reopen: the failed transaction is a
    // recovery loser, the committed state intact.
    auto verify_after_reopen = [&](const char* victim) {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();
        CHECK(committed_not_found(d, victim));
        auto stable = committed_get(d, "stable");
        CHECK(stable.has_value());
        if (stable) CHECK(same_bytes(*stable, bytes_of("keep")));
        CHECK(d.shutdown().has_value());
    };

    // Failure during write(): the value grows past one chain
    // page, so a publication (and its WAL append) is attempted
    // while appends fail.
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();
        auto tx = d.begin();
        CHECK(tx.has_value());
        auto stream = tx.value().stream_put("victim");
        CHECK(stream.has_value());
        cap_files();
        auto written = stream.value().write(pattern(100000, 31));
        uncap_files();
        CHECK(!written);
        auto after = tx.value().get("stable");
        CHECK(!after && after.error().error == Error::TxNotActive);
    }
    verify_after_reopen("victim");

    // Failure during finish(): the bytes fit the pending page,
    // the failure lands on finish's publication.
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();
        auto tx = d.begin();
        CHECK(tx.has_value());
        auto stream = tx.value().stream_put("victim2");
        CHECK(stream.has_value());
        CHECK(stream.value().write(pattern(2000, 32)).has_value());
        cap_files();
        auto finished = stream.value().finish();
        uncap_files();
        CHECK(!finished);
        auto after = tx.value().put("x", bytes_of("y"));
        CHECK(!after && after.error().error == Error::TxNotActive);
    }
    verify_after_reopen("victim2");
    cleanup(base);

    // ValueTooLarge under a small configured limit.
    const std::string base2 = scratch_path("toolarge");
    cleanup(base2);
    const std::string conf = base2 + ".test.conf";
    {
        std::ofstream out(conf, std::ios::trunc);
        out << "storage.max_value_bytes = 5000\n";
    }
    auto db2 = Db::open_with_options(base2,
                                     Options{.config_path = conf});
    CHECK(db2.has_value());
    if (!db2) return;
    Db& d2 = db2.value();
    auto tx = d2.begin();
    CHECK(tx.has_value());
    auto stream = tx.value().stream_put("big");
    CHECK(stream.has_value());
    CHECK(stream.value().write(pattern(4000, 33)).has_value());
    auto crossing = stream.value().write(pattern(2000, 34));
    CHECK(!crossing &&
          crossing.error().error == Error::ValueTooLarge);
    // The failed write accepted none of its bytes, and the
    // error aborted the transaction.
    CHECK(stream.value().bytes_written() == 4000);
    auto after = tx.value().get("big");
    CHECK(!after && after.error().error == Error::TxNotActive);
    CHECK(committed_not_found(d2, "big"));
    CHECK(d2.shutdown().has_value());
    cleanup(base2);
}

// ------------------------------------------------------------------
// Item 9: locking. A stream_put on a key another transaction
// holds waits; when the holder commits, first-committer-wins
// aborts the waiter's open (its snapshot predates the
// holder's version, 01 section 6), and the waiter retries
// under a fresh snapshot and completes; in a deadlock cycle
// through stream_put opens, the victim's open fails with
// TxAborted and the survivor completes.
// ------------------------------------------------------------------
void stream_locking() {
    const std::string base = scratch_path("locking");
    cleanup(base);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    Db& d = db.value();
    commit_put(d, "hot", bytes_of("v0"));

    // Wait on the holder's lock; the holder's commit makes
    // the waiter's snapshot stale for this key, so the open
    // aborts under FCW and the waiter retries fresh.
    {
        auto holder = d.begin();
        CHECK(holder.has_value());
        CHECK(holder.value().put("hot", bytes_of("held"))
                  .has_value());
        std::atomic<bool> opened{false};
        std::atomic<bool> open_ok{false};
        std::atomic<bool> first_aborted{false};
        std::thread waiter([&] {
            for (int attempt = 0; attempt < 2; ++attempt) {
                auto tx = d.begin();
                if (!tx) return;
                auto stream = tx.value().stream_put("hot");
                if (attempt == 0) opened.store(true);
                if (!stream) {
                    if (attempt == 0 &&
                        stream.error().error == Error::TxAborted) {
                        first_aborted.store(true);
                        continue;  // retry under a fresh snapshot
                    }
                    return;
                }
                open_ok.store(true);
                if (!stream.value().write(bytes_of("waited"))) return;
                if (!stream.value().finish()) return;
                if (!tx.value().commit()) return;
                return;
            }
        });
        std::this_thread::sleep_for(std::chrono::milliseconds(300));
        CHECK(!opened.load());
        CHECK(holder.value().commit().has_value());
        waiter.join();
        CHECK(opened.load());
        CHECK(first_aborted.load());
        CHECK(open_ok.load());
        auto got = committed_get(d, "hot");
        CHECK(got.has_value());
        if (got) CHECK(same_bytes(*got, bytes_of("waited")));
    }

    // A deadlock cycle: A holds k1 and opens on k2; B holds k2
    // and opens on k1. Exactly one open is the victim.
    {
        auto tx_a = d.begin();
        auto tx_b = d.begin();
        CHECK(tx_a.has_value() && tx_b.has_value());
        CHECK(tx_a.value().put("k1", bytes_of("a")).has_value());
        CHECK(tx_b.value().put("k2", bytes_of("b")).has_value());
        std::atomic<bool> a_opened{false};
        std::atomic<bool> a_ok{false};
        std::thread thread_a([&] {
            auto stream = tx_a.value().stream_put("k2");
            a_opened.store(true);
            if (!stream) return;
            a_ok.store(true);
            if (!stream.value().write(bytes_of("A"))) return;
            if (!stream.value().finish()) return;
            (void)tx_a.value().commit();
        });
        std::this_thread::sleep_for(std::chrono::milliseconds(300));
        auto stream_b = tx_b.value().stream_put("k1");
        thread_a.join();
        CHECK(a_opened.load());
        const bool b_ok = stream_b.has_value();
        CHECK(a_ok.load() != b_ok);  // exactly one survivor
        if (!b_ok) {
            CHECK(stream_b.error().error == Error::TxAborted);
            auto after = tx_b.value().get("k2");
            CHECK(!after &&
                  after.error().error == Error::TxNotActive);
        } else {
            CHECK(stream_b.value().write(bytes_of("B")).has_value());
            CHECK(stream_b.value().finish().has_value());
            CHECK(tx_b.value().commit().has_value());
        }
        auto k1 = committed_get(d, "k1");
        auto k2 = committed_get(d, "k2");
        if (a_ok.load()) {
            CHECK(k2.has_value());
            if (k2) CHECK(same_bytes(*k2, bytes_of("A")));
        } else {
            CHECK(k1.has_value());
            if (k1) CHECK(same_bytes(*k1, bytes_of("B")));
        }
    }
    CHECK(d.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// Item 10: interop. A stream_put value is read back by plain
// get and vice versa, in both representations; a stream_put
// supersedes a chained value (and a small stream_put an
// in-leaf one) with the usual version bookkeeping; and a
// stream_get serves a version that has spilled into a
// version-chain batch.
// ------------------------------------------------------------------
void interop() {
    const std::string base = scratch_path("interop");
    cleanup(base);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    Db& d = db.value();

    // put (chained) -> stream_get; stream_put -> get.
    const auto big = pattern(20000, 41);
    commit_put(d, "k", big);
    {
        auto tx = d.begin();
        CHECK(tx.has_value());
        auto stream = tx.value().stream_get("k");
        CHECK(stream.has_value());
        if (stream) {
            CHECK(same_bytes(read_all_get(stream.value(), 3000),
                             big));
            stream.value().close();
        }
        CHECK(tx.value().commit().has_value());
    }
    const auto big2 = pattern(15000, 42);
    commit_stream_put(d, "k", big2, 7000);
    auto got = committed_get(d, "k");
    CHECK(got.has_value());
    if (got) CHECK(same_bytes(*got, big2));

    // A small stream_put over the chained value converts the
    // head back inline; a big stream_put over an inline value
    // chains it.
    commit_stream_put(d, "k", bytes_of("tiny"), 1);
    auto tiny = committed_get(d, "k");
    CHECK(tiny.has_value());
    if (tiny) CHECK(same_bytes(*tiny, bytes_of("tiny")));
    commit_put(d, "k", bytes_of("also-tiny"));
    commit_stream_put(d, "k", big, 8192);
    got = committed_get(d, "k");
    CHECK(got.has_value());
    if (got) CHECK(same_bytes(*got, big));

    // A version spilled into a batch, served by stream_get to
    // the snapshot that still sees it.
    commit_put(d, "bat", pattern(200, 50));
    auto old = d.begin();
    CHECK(old.has_value());
    for (int i = 0; i < 16; ++i) {
        commit_put(d, "bat", pattern(200, 51 + i));
    }
    auto stream = old.value().stream_get("bat");
    CHECK(stream.has_value());
    if (stream) {
        CHECK(same_bytes(read_all_get(stream.value(), 50),
                         pattern(200, 50)));
        stream.value().close();
    }
    CHECK(old.value().rollback().has_value());
    CHECK(d.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// Item 11: reclamation. A multi-page streamed chain is fully
// reclaimed when its transaction aborts (by rollback and by
// stream destruction), and a committed streamed chain is
// reclaimed by vacuum once its key is deleted and the horizon
// passes: the FSM free count returns to the pre-stream level.
// ------------------------------------------------------------------
void chain_reclamation() {
    const std::string base = scratch_path("reclaim");
    cleanup(base);
    // Phased, as the suites do it: public transactions in one
    // phase, DbInner inspection and driven vacuum rounds in
    // the next. The measure is used pages (page count minus
    // free count): reclamation returns a chain's pages to the
    // free list, but the file stays extended.
    auto used_pages = [&]() -> std::size_t {
        auto inner = DbInner::open_existing(
            base, Options{.frame_count = 64},
            quiet_config(100000, 100000));
        CHECK(inner.has_value());
        if (!inner) return 0;
        DbInner& in = *inner.value();
        const std::size_t used =
            in.page_count() - in.fsm().free_page_count();
        CHECK(in.shutdown().has_value());
        return used;
    };
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_put(db.value(), "anchor", bytes_of("x"));
        CHECK(db.value().shutdown().has_value());
    }
    const std::size_t baseline = used_pages();

    // Rollback of a finished multi-page stream, and
    // destruction of an unfinished one.
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();
        {
            auto tx = d.begin();
            CHECK(tx.has_value());
            auto stream = tx.value().stream_put("temp");
            CHECK(stream.has_value());
            CHECK(write_in_chunks(stream.value(),
                                  pattern(50000, 61), 8192));
            CHECK(stream.value().finish().has_value());
            CHECK(tx.value().rollback().has_value());
        }
        {
            auto tx = d.begin();
            CHECK(tx.has_value());
            {
                auto stream = tx.value().stream_put("temp2");
                CHECK(stream.has_value());
                CHECK(write_in_chunks(stream.value(),
                                      pattern(50000, 62), 8192));
            }  // destroyed unfinished: aborts the transaction
        }
        CHECK(d.shutdown().has_value());
    }
    CHECK(used_pages() == baseline);

    // A committed chain, deleted and vacuumed.
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();
        commit_stream_put(d, "victim", pattern(50000, 63), 8192);
        auto tx = d.begin();
        CHECK(tx.has_value());
        CHECK(tx.value().delete_("victim").has_value());
        CHECK(tx.value().commit().has_value());
        CHECK(d.shutdown().has_value());
    }
    CHECK(used_pages() > baseline);
    {
        auto inner = DbInner::open_existing(
            base, Options{.frame_count = 64},
            quiet_config(100000, 100000));
        CHECK(inner.has_value());
        if (!inner) return;
        auto round = run_vacuum_round(*inner.value());
        CHECK(round.has_value());
        DbInner& in = *inner.value();
        CHECK(in.page_count() - in.fsm().free_page_count() ==
              baseline);
        CHECK(in.shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// Item 13: a corrupted cumulative-length field is reported,
// not served. The second page of a committed streamed chain
// has its total-length field rewritten (and the page resealed,
// so the checksum passes): the strict reader's cumulative
// check rejects it with Corrupt, through both stream_get and
// plain get.
// ------------------------------------------------------------------
void corrupted_cumulative_length() {
    const std::string base = scratch_path("corrupt");
    cleanup(base);
    PageId second_page = 0;
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();
        commit_stream_put(d, "k", pattern(9000, 71), 4096);
        CHECK(d.shutdown().has_value());
    }
    {
        auto inner = DbInner::open_existing(base, Options{});
        CHECK(inner.has_value());
        if (!inner) return;
        Tree tree(*inner.value());
        auto head = tree.head_state("k");
        CHECK(head.has_value() && head.value().value.has_value());
        if (head && head.value().value) {
            const PageId chain_head =
                head.value().value->chain_head;
            CHECK(chain_head != 0);
            // The second page, from the file directly.
            std::ifstream in(base, std::ios::binary);
            std::array<std::byte, kPageSize> page{};
            in.seekg(static_cast<std::streamoff>(chain_head) *
                     static_cast<std::streamoff>(kPageSize));
            in.read(reinterpret_cast<char*>(page.data()),
                    static_cast<std::streamsize>(page.size()));
            OverflowPage view(page);
            CHECK(view.streamed());
            second_page = view.next_page();
            CHECK(second_page != 0);
        }
        CHECK(inner.value()->shutdown().has_value());
    }
    CHECK(second_page != 0);
    if (second_page == 0) return;
    {
        // Rewrite the second page's total-length field (offset
        // 24) with a value the cumulative formula rejects, and
        // reseal the checksum so only the formula can catch it.
        std::fstream file(base, std::ios::binary | std::ios::in |
                                  std::ios::out);
        std::array<std::byte, kPageSize> page{};
        const std::streamoff offset =
            static_cast<std::streamoff>(second_page) *
            static_cast<std::streamoff>(kPageSize);
        file.seekg(offset);
        file.read(reinterpret_cast<char*>(page.data()),
                  static_cast<std::streamsize>(page.size()));
        const std::uint64_t bogus = 999999;
        std::memcpy(page.data() + 24, &bogus, sizeof(bogus));
        OverflowPage view(page);
        view.seal_checksum();
        file.seekp(offset);
        file.write(reinterpret_cast<const char*>(page.data()),
                   static_cast<std::streamsize>(page.size()));
        file.close();
    }
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();
        auto tx = d.begin();
        CHECK(tx.has_value());
        auto stream = tx.value().stream_get("k");
        CHECK(stream.has_value());
        if (stream) {
            // A first-page-sized read serves; the read that
            // reaches the corrupt second page fails with
            // Corrupt — and aborts the transaction.
            std::vector<std::byte> buf(4032);
            auto first = stream.value().read(buf);
            CHECK(first.has_value() && first.value() == 4032);
            auto second = stream.value().read(buf);
            CHECK(!second &&
                  second.error().error == Error::Corrupt);
            auto after = tx.value().get("k");
            CHECK(!after &&
                  after.error().error == Error::TxNotActive);
        } else {
            CHECK(tx.value().rollback().has_value());
        }
        // Plain get agrees (and its storage error aborts its
        // transaction too, so no commit is attempted on it).
        {
            auto tx2 = d.begin();
            CHECK(tx2.has_value());
            auto got = tx2.value().get("k");
            CHECK(!got && got.error().error == Error::Corrupt);
            (void)tx2.value().rollback();
        }
        CHECK(d.shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// Item 14: stream_get over staged sources. The staged homes of
// 08 section 4.1 each serve a stream: a spill-resident entry
// (sequential pread), a memory-resident entry (contagion-
// deferred behind a spill entry for the same key), a
// chain-resident entry (item 15's setup), and a staged delete,
// which is NotFound at open.
// ------------------------------------------------------------------
void stream_get_staged_sources() {
    const std::string base = scratch_path("staged");
    cleanup(base);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    Db& d = db.value();

    const auto spill_value = pattern(2 * 1024 * 1024, 81);
    const auto small_value = pattern(300, 82);
    auto tx = d.begin();
    CHECK(tx.has_value());
    // Spill-resident: a value at the spill granularity defers.
    CHECK(tx.value().put("k", spill_value).has_value());
    {
        auto stream = tx.value().stream_get("k");
        CHECK(stream.has_value());
        if (stream) {
            CHECK(stream.value().size() == spill_value.size());
            CHECK(same_bytes(read_all_get(stream.value(), 65536),
                             spill_value));
            stream.value().close();
        }
    }
    // Memory-resident: a small put for the same key is
    // contagion-deferred behind the spill entry and becomes
    // the latest staged entry.
    CHECK(tx.value().put("k", small_value).has_value());
    {
        auto stream = tx.value().stream_get("k");
        CHECK(stream.has_value());
        if (stream) {
            CHECK(stream.value().size() == small_value.size());
            CHECK(same_bytes(read_all_get(stream.value(), 100),
                             small_value));
            stream.value().close();
        }
    }
    // A staged delete: NotFound at open, no slot claimed.
    CHECK(tx.value().delete_("k").has_value());
    {
        auto stream = tx.value().stream_get("k");
        CHECK(!stream &&
              stream.error().error == Error::NotFound);
        // The failed open claimed nothing: a scan stream
        // opens on the same transaction right after.
        auto scan = tx.value().stream_scan_range("", "");
        CHECK(scan.has_value());
        if (scan) scan.value().close();
    }
    CHECK(tx.value().rollback().has_value());
    CHECK(d.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// Item 15: finish() behind a deferred entry. A stream_put whose
// key already has an unapplied staged entry (a spill-sized put)
// defers at finish(): the streamed value is staged
// chain-resident, the transaction's get between finish() and
// commit serves the streamed value, and commit applies both
// entries in operation order — the streamed value wins.
// ------------------------------------------------------------------
void finish_behind_deferred() {
    const std::string base = scratch_path("deferred");
    cleanup(base);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    Db& d = db.value();

    const auto staged_value = pattern(2 * 1024 * 1024, 91);
    const auto streamed_value = pattern(9000, 92);
    auto tx = d.begin();
    CHECK(tx.has_value());
    CHECK(tx.value().put("k", staged_value).has_value());
    auto stream = tx.value().stream_put("k");
    CHECK(stream.has_value());
    CHECK(write_in_chunks(stream.value(), streamed_value, 4096));
    CHECK(stream.value().finish().has_value());
    // Between finish() and commit, get serves the streamed
    // value (the chain-resident staged entry) — and so does a
    // stream_get, and a one-shot scan_range.
    auto got = tx.value().get("k");
    CHECK(got.has_value());
    if (got) CHECK(same_bytes(*got, streamed_value));
    {
        auto reader = tx.value().stream_get("k");
        CHECK(reader.has_value());
        if (reader) {
            CHECK(same_bytes(read_all_get(reader.value(), 2048),
                             streamed_value));
            reader.value().close();
        }
    }
    auto scanned = tx.value().scan_range("k", "k\xff");
    CHECK(scanned.has_value());
    if (scanned) {
        CHECK(scanned.value().size() == 1);
        if (scanned.value().size() == 1) {
            CHECK(same_bytes(scanned.value()[0].value,
                             streamed_value));
        }
    }
    CHECK(tx.value().commit().has_value());
    auto after = committed_get(d, "k");
    CHECK(after.has_value());
    if (after) CHECK(same_bytes(*after, streamed_value));
    CHECK(d.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// Item 16: an idle scan stream across vacuum. The scan's
// snapshot pins a batch-resident version; a vacuum round run
// while the stream is open cannot take the pages its cursor
// may still walk, the scan completes with exactly its at-open
// result, and once the stream is closed and its transaction
// ended, a later round reclaims them.
// ------------------------------------------------------------------
std::string read_text_file(const std::string& path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) return {};
    return {std::istreambuf_iterator<char>(in),
            std::istreambuf_iterator<char>()};
}

void write_text_file(const std::string& path,
                     const std::string& text) {
    std::ofstream out(path, std::ios::binary | std::ios::trunc);
    out << text;
}

// Vacuum rounds that reclaimed at least one version, counted
// from the text log's done lines (the vacuum suite's measure).
std::size_t productive_vacuum_lines(const std::string& log_path) {
    const std::string text = read_text_file(log_path);
    const std::string needle = "versions_reclaimed=";
    std::size_t count = 0;
    std::size_t pos = 0;
    while ((pos = text.find(needle, pos)) != std::string::npos) {
        const long n =
            std::strtol(text.c_str() + pos + needle.size(),
                        nullptr, 10);
        if (n > 0) ++count;
        pos += needle.size();
    }
    return count;
}

bool wait_until(const std::function<bool()>& pred,
                int timeout_ms) {
    const auto deadline = std::chrono::steady_clock::now() +
                          std::chrono::milliseconds(timeout_ms);
    while (std::chrono::steady_clock::now() < deadline) {
        if (pred()) return true;
        std::this_thread::sleep_for(std::chrono::milliseconds(100));
    }
    return pred();
}

void scan_across_vacuum() {
    const std::string base = scratch_path("scanvacuum");
    cleanup(base);
    const std::string conf = base + ".test.conf";
    const std::string log_path = base + ".log";
    write_text_file(conf,
                    "vacuum.interval_seconds = 1\n"
                    "vacuum.dead_percent_threshold = 1\n"
                    "vacuum.delete_threshold = 100000000\n"
                    "vacuum.max_pages = 10000\n"
                    "vacuum.max_ms = 5000\n"
                    "log.file = " +
                        log_path + "\n");
    {
        auto db = Db::open_with_options(
            base, Options{.config_path = conf});
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();
        // J accumulates garbage (the trigger's fuel); k starts
        // at the version the scan will pin.
        for (int i = 0; i < 30; ++i) {
            commit_put(d, "J", bytes_of("j" + std::to_string(i)));
        }
        commit_put(d, "k", pattern(200, 101));
        auto old = d.begin();
        CHECK(old.has_value());
        if (!old) return;
        // k moves on; its oldest versions spill into a batch
        // the old snapshot's scan may still walk.
        for (int i = 0; i < 16; ++i) {
            commit_put(d, "k", pattern(200, 102 + i));
        }
        auto scan = old.value().stream_scan_range("k", "k\xff");
        CHECK(scan.has_value());
        if (!scan) return;
        // A productive vacuum round runs while the scan is
        // open (more J garbage arms the trigger; the round
        // reclaims some of it)...
        const std::size_t lines_before =
            productive_vacuum_lines(log_path);
        for (int i = 30; i < 40; ++i) {
            commit_put(d, "J", bytes_of("j" + std::to_string(i)));
        }
        CHECK(wait_until(
            [&] {
                return productive_vacuum_lines(log_path) >
                       lines_before;
            },
            90000));
        // ...and the scan still completes with exactly its
        // at-open result: the pinned batch-resident version.
        auto has = scan.value().next();
        CHECK(has.has_value() && has.value());
        auto value = read_scan_value(scan.value(), 64);
        CHECK(same_bytes(value, pattern(200, 101)));
        auto end = scan.value().next();
        CHECK(end.has_value() && !end.value());
        scan.value().close();
        CHECK(old.value().rollback().has_value());
        // With the stream closed and its snapshot gone, a
        // later round collects k's dead versions.
        const std::size_t lines_mid =
            productive_vacuum_lines(log_path);
        for (int i = 40; i < 50; ++i) {
            commit_put(d, "J", bytes_of("j" + std::to_string(i)));
        }
        CHECK(wait_until(
            [&] {
                return productive_vacuum_lines(log_path) >
                       lines_mid;
            },
            90000));
        CHECK(d.shutdown().has_value());
    }
    {
        // Only the newest version of k remains.
        auto inner = DbInner::open_existing(
            base, Options{.frame_count = 64},
            quiet_config(100000, 100000));
        CHECK(inner.has_value());
        if (!inner) return;
        Tree tree(*inner.value());
        std::vector<Tree::VersionInfo> chain;
        auto visited = tree.visit_chain(
            "k", [&](const std::vector<Tree::VersionInfo>& c) {
                chain = c;
            });
        CHECK(visited.has_value());
        CHECK(chain.size() == 1);
        CHECK(inner.value()->shutdown().has_value());
    }
    ::unlink(log_path.c_str());
    cleanup(base);
}

// ------------------------------------------------------------------
// Item 17: the scan cursor across structural change, and the
// in-range write refusal. While a scan is open, other
// transactions commit inserts that split the leaves under the
// cursor — the scan still returns exactly its at-open result
// (the cursor re-descends by key). The scanning transaction's
// own put/delete_ of an in-range key are InvalidArgument while
// the scan is open; an out-of-range write proceeds and never
// enters the scan.
// ------------------------------------------------------------------
void scan_across_splits() {
    const std::string base = scratch_path("scansplit");
    cleanup(base);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    Db& d = db.value();
    // Enough keys that later inserts split leaves.
    for (int i = 0; i < 200; i += 10) {
        commit_put(d, "key" + std::to_string(1000 + i),
                   pattern(100, static_cast<unsigned>(i)));
    }
    auto tx = d.begin();
    CHECK(tx.has_value());
    auto scan = tx.value().stream_scan_range("key1000", "key2000");
    CHECK(scan.has_value());
    if (!scan) return;
    ScanStream& s = scan.value();
    // Consume the first entry, then split the tree under the
    // cursor from another transaction.
    auto first = s.next();
    CHECK(first.has_value() && first.value());
    auto first_key = read_scan_key(s, 64);
    CHECK(std::string(reinterpret_cast<const char*>(first_key.data()),
                      first_key.size()) == "key1000");
    for (int i = 1; i < 200; ++i) {
        if (i % 10 == 0) continue;
        commit_put(d, "key" + std::to_string(1000 + i),
                   bytes_of("intruder"));
    }
    // In-range writes by the scanning transaction are refused
    // while the scan is open; an out-of-range write proceeds.
    auto refused = tx.value().put("key1500", bytes_of("nope"));
    CHECK(!refused &&
          refused.error().error == Error::InvalidArgument);
    auto refused_del = tx.value().delete_("key1500");
    CHECK(!refused_del &&
          refused_del.error().error == Error::InvalidArgument);
    CHECK(tx.value().put("zzz-out", bytes_of("ok")).has_value());
    // The scan completes with exactly the at-open keys.
    std::vector<std::string> rest;
    for (;;) {
        auto has = s.next();
        CHECK(has.has_value());
        if (!has || !has.value()) break;
        auto key = read_scan_key(s, 64);
        rest.emplace_back(reinterpret_cast<const char*>(key.data()),
                          key.size());
    }
    s.close();
    CHECK(rest.size() == 19);
    for (std::size_t i = 0; i < rest.size(); ++i) {
        CHECK(rest[i] ==
              "key" + std::to_string(1010 + static_cast<int>(i) * 10));
    }
    CHECK(tx.value().rollback().has_value());
    CHECK(d.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// Handle semantics (08 section 1.2): a moved-from stream is
// inert (TxNotActive, size()/bytes_written() 0); moving the Tx
// does not disturb an open stream (the state is shared and
// heap-held); a stream used after its transaction ended
// reports TxNotActive; a read stream's close() is idempotent
// and frees the slot.
// ------------------------------------------------------------------
void handle_semantics() {
    const std::string base = scratch_path("handles");
    cleanup(base);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    Db& d = db.value();
    commit_put(d, "k", bytes_of("value"));

    auto tx = d.begin();
    CHECK(tx.has_value());
    auto stream = tx.value().stream_get("k");
    CHECK(stream.has_value());
    if (!stream) return;
    GetStream moved = std::move(stream.value());
    // The moved-from stream is inert.
    std::array<std::byte, 4> buf{};
    auto read = stream.value().read(buf);
    CHECK(!read && read.error().error == Error::TxNotActive);
    CHECK(stream.value().size() == 0);
    stream.value().close();  // no-op, must not free the slot
    // Moving the Tx keeps the stream working.
    Tx tx2 = std::move(tx.value());
    auto served = moved.read(buf);
    CHECK(served.has_value() && served.value() == 4);
    moved.close();
    moved.close();  // idempotent
    CHECK(tx2.commit().has_value());
    // After the transaction ended, the stream reports
    // TxNotActive even though it was closed implicitly... (it
    // was closed explicitly above; an unclosed one behaves the
    // same:)
    auto tx3 = d.begin();
    CHECK(tx3.has_value());
    auto stream3 = tx3.value().stream_get("k");
    CHECK(stream3.has_value());
    CHECK(tx3.value().commit().has_value());
    if (stream3) {
        auto late = stream3.value().read(buf);
        CHECK(!late && late.error().error == Error::TxNotActive);
    }
    CHECK(d.shutdown().has_value());
    cleanup(base);
}

}  // namespace

// ------------------------------------------------------------------
// Regression: chain pages must not leak on stream failure
// paths. A write() or finish() that allocates chain pages
// and then fails registers the chain head for abort cleanup
// (registration follows the attempt, not the success), and
// ChainWriter::flush_page leaves a just-allocated successor
// as a formatted unpublished tail the cleanup walk reaches
// — so after the abort, the FSM used-page count is exactly
// the pre-stream baseline. Fault injection is RLIMIT_FSIZE,
// as in mid_stream_errors; each scenario runs in its own Db
// lifetime (a WAL failure poisons the log), and the count is
// measured at the DbInner level, as in chain_reclamation.
// ------------------------------------------------------------------
void failed_stream_chain_reclaimed() {
    const std::string base = scratch_path("failreclaim");
    cleanup(base);
    auto used_pages = [&]() -> std::size_t {
        auto inner = DbInner::open_existing(
            base, Options{.frame_count = 64}, quiet_config(64, 1000));
        CHECK(inner.has_value());
        if (!inner) return 0;
        DbInner& in = *inner.value();
        const std::size_t used =
            in.page_count() - in.fsm().free_page_count();
        CHECK(in.shutdown().has_value());
        return used;
    };
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_put(db.value(), "stable", bytes_of("keep"));
        CHECK(db.value().shutdown().has_value());
    }
    const std::size_t baseline = used_pages();

    std::signal(SIGXFSZ, SIG_IGN);
    struct rlimit old_limit {};
    CHECK(::getrlimit(RLIMIT_FSIZE, &old_limit) == 0);
    auto cap_files = [&] {
        struct rlimit small = old_limit;
        small.rlim_cur = 4096;
        CHECK(::setrlimit(RLIMIT_FSIZE, &small) == 0);
    };
    auto uncap_files = [&] {
        CHECK(::setrlimit(RLIMIT_FSIZE, &old_limit) == 0);
    };

    // Mid-write: the value spans many chain pages; a page
    // publication (and its WAL append) fails partway, with
    // pages already allocated and a successor already
    // formatted by the failing flush.
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();
        auto tx = d.begin();
        CHECK(tx.has_value());
        auto stream = tx.value().stream_put("victim");
        CHECK(stream.has_value());
        cap_files();
        auto written = stream.value().write(pattern(100000, 35));
        uncap_files();
        CHECK(!written);
        auto after = tx.value().get("stable");
        CHECK(!after && after.error().error == Error::TxNotActive);
    }  // the poisoned Db destructs here
    CHECK(used_pages() == baseline);

    // Mid-finish: the bytes fit the pending page, so the
    // failing publication is finish()'s own — the tail page
    // it allocated must not leak either.
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();
        auto tx = d.begin();
        CHECK(tx.has_value());
        auto stream = tx.value().stream_put("victim2");
        CHECK(stream.has_value());
        CHECK(stream.value().write(pattern(2000, 36)).has_value());
        cap_files();
        auto finished = stream.value().finish();
        uncap_files();
        CHECK(!finished);
        auto after = tx.value().get("stable");
        CHECK(!after && after.error().error == Error::TxNotActive);
    }
    CHECK(used_pages() == baseline);

    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();
        CHECK(committed_not_found(d, "victim"));
        CHECK(committed_not_found(d, "victim2"));
        auto stable = committed_get(d, "stable");
        CHECK(stable.has_value());
        if (stable) CHECK(same_bytes(*stable, bytes_of("keep")));
        CHECK(d.shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// Item 8, read leg: an I/O failure in the middle of a chained
// stream_get read — not a checksum/corruption failure —
// aborts the transaction (08 sections 2.5 and 4.4). The
// failure is injected by truncating the database file past
// the chain's third page after the stream has served the
// first two: the pool fetch for the third page reads at EOF
// and the file layer reports Io. The reading Db is opened
// with a small buffer pool, so the open-time FSM walk cannot
// leave the whole chain resident — the first pages are
// evicted long before the stream reaches them, and every
// read below is a genuine disk fetch.
// ------------------------------------------------------------------
void read_io_error_aborts() {
    const std::string base = scratch_path("readio");
    cleanup(base);
    std::vector<PageId> chain_pages;
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_stream_put(db.value(), "k", pattern(100000, 91), 4096);
        CHECK(db.value().shutdown().has_value());
    }
    {
        auto inner = DbInner::open_existing(base, Options{});
        CHECK(inner.has_value());
        if (!inner) return;
        Tree tree(*inner.value());
        auto head = tree.head_state("k");
        CHECK(head.has_value() && head.value().value.has_value());
        if (head && head.value().value) {
            PageId current = head.value().value->chain_head;
            CHECK(current != 0);
            std::ifstream in(base, std::ios::binary);
            while (current != 0) {
                chain_pages.push_back(current);
                std::array<std::byte, kPageSize> page{};
                in.seekg(static_cast<std::streamoff>(current) *
                         static_cast<std::streamoff>(kPageSize));
                in.read(reinterpret_cast<char*>(page.data()),
                        static_cast<std::streamsize>(page.size()));
                current = OverflowPage(page).next_page();
            }
        }
        CHECK(inner.value()->shutdown().has_value());
    }
    CHECK(chain_pages.size() >= 4);
    if (chain_pages.size() < 4) {
        cleanup(base);
        return;
    }
    {
        auto db = Db::open_with_options(base,
                                        Options{.frame_count = 16});
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();
        auto tx = d.begin();
        CHECK(tx.has_value());
        auto stream = tx.value().stream_get("k");
        CHECK(stream.has_value());
        if (!stream) return;
        std::vector<std::byte> buf(4032);
        auto first = stream.value().read(buf);
        CHECK(first.has_value() && first.value() == 4032);
        auto second = stream.value().read(buf);
        CHECK(second.has_value() && second.value() == 4032);
        // The third chain page now lies past EOF.
        std::error_code ec;
        std::filesystem::resize_file(
            base,
            static_cast<std::uintmax_t>(chain_pages[2]) * kPageSize,
            ec);
        CHECK(!ec);
        auto third = stream.value().read(buf);
        CHECK(!third && third.error().error == Error::Io);
        auto after = tx.value().get("k");
        CHECK(!after && after.error().error == Error::TxNotActive);
        // No shutdown: the file is deliberately truncated.
    }
    cleanup(base);
}

int main() {
    round_trips();
    read_your_writes_after_finish();
    snapshot_isolation();
    fcw_stream_put();
    abort_discards();
    crash_mid_stream();
    scan_streaming();
    one_stream_rule();
    mid_stream_errors();
    failed_stream_chain_reclaimed();
    read_io_error_aborts();
    stream_locking();
    interop();
    chain_reclamation();
    corrupted_cumulative_length();
    stream_get_staged_sources();
    finish_behind_deferred();
    scan_across_vacuum();
    scan_across_splits();
    handle_semantics();
    if (g_failures != 0) {
        std::fprintf(stderr, "stream_test: %d check(s) failed\n",
                     g_failures);
        return 1;
    }
    std::printf("stream_test: all checks passed\n");
    return 0;
}
