// Version-chain spill tests (design-mvcc/01 section 3.4,
// 06 sections 2.1-2.3 and 5.1-5.4, 05 section 4 class 5):
//
//   - spill and snapshot reads: a hot key updated hundreds of
//     times spills its oldest versions into overflow batches;
//     a snapshot pinned before the spill still reads its
//     version out of a batch (Get and ScanRange alike), and
//     the newest read is unaffected;
//   - abort after spill: a transaction whose own later
//     operations spilled its earlier versions aborts — the
//     batch-resident versions are compensated by batch copy,
//     the data is invisible afterwards, including after a
//     restart, and the committed version beneath survives;
//   - vacuum whole-batch rounding: with a snapshot pinning a
//     version inside a batch, the batches older than the
//     pinned version's batch are released whole and the
//     retained batch is severed from them, while the pinned
//     batch is retained ENTIRE — its collectable records
//     included; once the snapshot ends, a later round
//     collects the rest;
//   - crash mid-spill: a frozen copy of a database whose WAL
//     holds spill traffic (committed batches, plus an
//     uncommitted transaction's spilled versions) reopens
//     consistently — recovery removes the loser's work
//     wherever it sits, the tree checker is clean;
//   - spill with splits: many keys updated round-robin (the
//     tree splits while every key spills) — a mid-run
//     snapshot's scan and the final scan both read every key
//     correctly across the spill boundary;
//   - FSM batch figures (05 section 2): after an evaluating
//     (zero-quantum) round, a batch's pages carry 4096 bytes
//     of garbage once every record in the batch is
//     collectable, and 0 while any record survives.
//
// Suites alternate Db (public, for transactions) and DbInner
// (internal, for chain/FSM inspection and manual rounds)
// scopes over the same file, as the other suites do; where a
// live snapshot must coexist with vacuum rounds, the rounds
// are scheduler-driven under a config file, following the
// vacuum suite's horizon-protection pattern.
//
// Plain main() + checks, in the style of the other suites.

#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <optional>
#include <string>
#include <thread>
#include <utility>
#include <vector>

#include <unistd.h>

#include "core/db_inner.hpp"
#include "jomodb/jomodb.hpp"
#include "scheduler/vacuum.hpp"
#include "storage/free_space_map.hpp"
#include "storage/page.hpp"
#include "tree/overflow_chain.hpp"
#include "tree/tree.hpp"
#include "test_cleanup.hpp"
#include "tree_checker.hpp"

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
    return "/tmp/jomodb-spill-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    jomodb_test::remove_db_files(base);
    ::unlink((base + ".conf").c_str());
    ::unlink((base + ".log").c_str());
    ::unlink((base + ".test.conf").c_str());
}

std::span<const std::byte> bytes_of(std::string_view s) {
    return {reinterpret_cast<const std::byte*>(s.data()), s.size()};
}

std::string as_string(std::span<const std::byte> bytes) {
    return {reinterpret_cast<const char*>(bytes.data()), bytes.size()};
}

// The distinct 8-byte value of update `i`.
std::string value_of(std::size_t i) {
    std::string v = "v" + std::to_string(i);
    v.resize(8, '.');
    return v;
}

// A configuration with every vacuum trigger disarmed, so
// rounds happen only when the test drives them.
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

void commit_put(Db& db, const std::string& key,
                std::span<const std::byte> val) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return;
    CHECK(tx.value().put(key, val).has_value());
    CHECK(tx.value().commit().has_value());
}

std::optional<std::vector<std::byte>> committed_get(Db& db,
                                                    const std::string& key) {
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

// Opens the file at the DbInner level for inspection and
// manual rounds (triggers disarmed).
std::shared_ptr<DbInner> open_inner(const std::string& base) {
    auto inner = DbInner::open_existing(base, Options{.frame_count = 64},
                                        quiet_config(100000, 100000));
    CHECK(inner.has_value());
    return std::move(inner).value();
}

// The in-leaf segment of `key`, newest first.
std::vector<Tree::VersionInfo> chain_of(DbInner& inner,
                                        const std::string& key) {
    Tree tree(inner);
    std::vector<Tree::VersionInfo> chain;
    auto visited = tree.visit_chain(
        key, [&](const std::vector<Tree::VersionInfo>& c) { chain = c; });
    CHECK(visited.has_value());
    return chain;
}

// Every spill batch of `key`, newest batch first, read
// through the chain links.
std::vector<BatchContents> batches_of(DbInner& inner,
                                      const std::string& key) {
    std::vector<BatchContents> out;
    const auto chain = chain_of(inner, key);
    if (chain.empty()) return out;
    OverflowChains chains(inner);
    PageId head = chain.back().version_chain_head;
    while (head != 0) {
        auto batch = chains.read_batch(head);
        CHECK(batch.has_value());
        if (!batch) break;
        out.push_back(std::move(batch).value());
        head = out.back().previous_batch_head;
        CHECK(out.size() < 10000);  // cycle guard
    }
    return out;
}

// A batch record's value, materialised: the stored bytes when
// the record holds its value inline, its value chain's
// content otherwise.
std::vector<std::byte> record_value(DbInner& inner,
                                    const VersionRecord& record) {
    if (record.value.chain_head == 0) return record.value.stored;
    OverflowChains chains(inner);
    auto bytes = chains.read_chain(record.value.chain_head,
                                   record.value.total_length,
                                   kChainKindValue);
    CHECK(bytes.has_value());
    if (!bytes) return {};
    return std::move(bytes).value();
}

void check_tree_clean(DbInner& inner) {
    jomodb_test::InvariantChecker checker(inner);
    const bool ok = checker.run();
    if (!ok) {
        std::fprintf(stderr, "tree checker: %s\n", checker.why.c_str());
    }
    CHECK(ok);
}

// Copies the DB file and every WAL segment (the frozen-crash
// pattern of the vacuum suite).
void copy_db_files(const std::string& base, const std::string& copy) {
    std::error_code ec;
    std::filesystem::copy_file(
        base, copy, std::filesystem::copy_options::overwrite_existing, ec);
    CHECK(!ec);
    const std::filesystem::path db_path(base);
    const std::string prefix = db_path.filename().string() + ".wal.";
    const std::filesystem::path dir = db_path.parent_path();
    std::vector<std::string> segments;
    for (const auto& entry : std::filesystem::directory_iterator(dir, ec)) {
        const std::string name = entry.path().filename().string();
        if (name.size() == prefix.size() + 10 &&
            name.compare(0, prefix.size(), prefix) == 0) {
            segments.push_back(entry.path().string());
        }
    }
    std::sort(segments.begin(), segments.end());
    int i = 1;
    for (const std::string& segment : segments) {
        char suffix[32];
        std::snprintf(suffix, sizeof suffix, ".wal.%010d", i++);
        std::filesystem::copy_file(
            segment, copy + suffix,
            std::filesystem::copy_options::overwrite_existing, ec);
        CHECK(!ec);
    }
}

void write_text_file(const std::string& path, const std::string& text) {
    std::ofstream out(path, std::ios::binary | std::ios::trunc);
    CHECK(out.good());
    out << text;
}

std::string read_text_file(const std::string& path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) return {};
    return {std::istreambuf_iterator<char>(in),
            std::istreambuf_iterator<char>()};
}

template <typename Pred>
bool wait_until(Pred pred, int timeout_ms) {
    const auto deadline = std::chrono::steady_clock::now() +
                          std::chrono::milliseconds(timeout_ms);
    while (std::chrono::steady_clock::now() < deadline) {
        if (pred()) return true;
        std::this_thread::sleep_for(std::chrono::milliseconds(100));
    }
    return pred();
}

std::size_t count_occurrences(const std::string& text,
                              const std::string& needle) {
    std::size_t count = 0;
    std::size_t pos = 0;
    while ((pos = text.find(needle, pos)) != std::string::npos) {
        ++count;
        pos += needle.size();
    }
    return count;
}

// Vacuum rounds that reclaimed at least one version, counted
// from the text log's done lines (the vacuum suite's helper).
std::size_t productive_vacuum_lines(const std::string& log_path) {
    const std::string text = read_text_file(log_path);
    const std::string needle = "versions_reclaimed=";
    std::size_t count = 0;
    std::size_t pos = 0;
    while ((pos = text.find(needle, pos)) != std::string::npos) {
        const long n =
            std::strtol(text.c_str() + pos + needle.size(), nullptr, 10);
        if (n > 0) ++count;
        pos += needle.size();
    }
    return count;
}

// ------------------------------------------------------------------
// Spill and snapshot reads
// ------------------------------------------------------------------
void spill_and_snapshot_reads() {
    const std::string base = scratch_path("reads");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        for (std::size_t i = 0; i < 100; ++i) {
            commit_put(db.value(), "hot", bytes_of(value_of(i)));
        }
        // Pin a snapshot at update 99's commit; its version
        // spills into a batch as the writes continue.
        auto pinned = db.value().begin();
        CHECK(pinned.has_value());
        if (!pinned) return;
        for (std::size_t i = 100; i < 300; ++i) {
            commit_put(db.value(), "hot", bytes_of(value_of(i)));
        }
        // The pinned snapshot reads its version out of a
        // batch — by Get and by ScanRange alike.
        auto got = pinned.value().get("hot");
        CHECK(got.has_value());
        if (got) CHECK(as_string(*got) == value_of(99));
        auto scanned = pinned.value().scan_range("h", "i");
        CHECK(scanned.has_value());
        if (scanned) {
            CHECK(scanned.value().size() == 1);
            if (scanned.value().size() == 1) {
                CHECK(scanned.value()[0].key == "hot");
                CHECK(as_string(scanned.value()[0].value) ==
                      value_of(99));
            }
        }
        CHECK(pinned.value().commit().has_value());
        auto latest = committed_get(db.value(), "hot");
        CHECK(latest && as_string(*latest) == value_of(299));
        CHECK(db.value().shutdown().has_value());
    }
    {
        // The spill really happened: a short in-leaf segment
        // with a batch link, and several batches behind it.
        auto inner = open_inner(base);
        DbInner& in = *inner;
        const auto chain = chain_of(in, "hot");
        CHECK(chain.size() < 100);
        CHECK(!chain.empty() && chain.back().version_chain_head != 0);
        CHECK(batches_of(in, "hot").size() >= 3);
        check_tree_clean(in);
        CHECK(in.shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// Abort after spill: batch-copy compensation
// ------------------------------------------------------------------
void abort_after_spill() {
    const std::string base = scratch_path("abort");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_put(db.value(), "k", bytes_of("base...."));
        auto tx = db.value().begin();
        CHECK(tx.has_value());
        if (!tx) return;
        // Thirty put/delete cycles: each cycle adds one of
        // the transaction's own versions, and the later
        // cycles' inserts spill the earlier ones into batches
        // (the group passes the 1,536-byte budget at ~23
        // versions).
        for (int i = 0; i < 30; ++i) {
            std::string v = "a" + std::to_string(i);
            v.resize(8, '.');
            CHECK(tx.value().put("k", bytes_of(v)).has_value());
            CHECK(tx.value().delete_("k").has_value());
        }
        // Sanity mid-flight: the transaction's own view is
        // the delete it just made.
        auto own = tx.value().get("k");
        CHECK(!own && own.error().error == Error::NotFound);
        CHECK(tx.value().rollback().has_value());
        // The committed version beneath is untouched.
        auto got = committed_get(db.value(), "k");
        CHECK(got && as_string(*got) == "base....");
        CHECK(db.value().shutdown().has_value());
    }
    {
        // The abort removed every one of its versions, in the
        // leaf and in the batches: the committed version is
        // the whole chain again, with no batch behind it.
        auto inner = open_inner(base);
        DbInner& in = *inner;
        const auto chain = chain_of(in, "k");
        CHECK(chain.size() == 1);
        CHECK(!chain.empty() && chain.back().version_chain_head == 0);
        check_tree_clean(in);
        CHECK(in.shutdown().has_value());
    }
    {
        // And after a restart the aborted work is still
        // invisible.
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        auto got = committed_get(db.value(), "k");
        CHECK(got && as_string(*got) == "base....");
        auto scan = db.value().begin();
        CHECK(scan.has_value());
        if (scan) {
            auto all = scan.value().scan_range("", "");
            CHECK(all.has_value());
            if (all) {
                CHECK(all.value().size() == 1);
                if (all.value().size() == 1) {
                    CHECK(as_string(all.value()[0].value) ==
                          "base....");
                }
            }
            CHECK(scan.value().commit().has_value());
        }
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// Recovery erases a batch-resident loser: a transaction whose
// commit fails in phase 1 (damaged spill file, the vacuum
// suite's construction) leaves its "k" version in the chain,
// published aborted and un-undone; later committed updates
// spill that record into a batch; the next open's recovery
// undo must remove it there — by batch copy (04 section 6.3)
// — not just versions that sit in the leaf.
// ------------------------------------------------------------------
void recovery_erases_batch_resident_loser() {
    const std::string base = scratch_path("batchloser");
    cleanup(base);
    const std::string conf = base + ".test.conf";
    write_text_file(conf,
                    "memory.transaction_limit_bytes = 1000000\n"
                    "vacuum.interval_seconds = 0\n"
                    "vacuum.dead_percent_threshold = 0\n"
                    "vacuum.delete_threshold = 0\n");
    TxId loser = 0;
    {
        auto db = Db::open_with_options(base,
                                        Options{.config_path = conf});
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();
        commit_put(d, "k", bytes_of("base...."));
        const std::vector<std::byte> big(2'000'000, std::byte(0x5A));
        auto tx = d.begin();
        CHECK(tx.has_value());
        if (!tx) return;
        // The small update is memory-staged and applied at call
        // time; the oversized one spill-stages and defers to
        // commit phase 1.
        CHECK(tx.value().put("k", bytes_of("planted!")).has_value());
        CHECK(tx.value().put("big", big).has_value());
        std::string spill;
        const std::filesystem::path dir =
            std::filesystem::path(base).parent_path();
        const std::string prefix =
            std::filesystem::path(base).filename().string() + ".spill.";
        for (const auto& entry : std::filesystem::directory_iterator(dir)) {
            const std::string name = entry.path().filename().string();
            if (name.starts_with(prefix)) {
                spill = entry.path().string();
                loser = static_cast<TxId>(
                    std::stoull(name.substr(prefix.size())));
            }
        }
        CHECK(!spill.empty());
        CHECK(loser != 0);
        if (!spill.empty()) {
            CHECK(::truncate(spill.c_str(), 0) == 0);
        }
        auto committed = tx.value().commit();
        CHECK(!committed.has_value());
        if (!committed) {
            CHECK(committed.error().error == Error::Io);
        }
        // The loser's version is invisible already; only its
        // aborted status keeps it so.
        auto seed = committed_get(d, "k");
        CHECK(seed && as_string(*seed) == "base....");
        // Later committed updates push the loser's record down
        // the chain and into spill batches.
        for (int i = 0; i < 150; ++i) {
            commit_put(d, "k", bytes_of(value_of(100 + i)));
        }
        CHECK(d.shutdown().has_value());
    }
    {
        // The reopen's recovery undo is what removes the
        // record; afterwards no trace of the loser remains
        // anywhere in the logical chain, and the newest
        // committed value is the head.
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        auto got = committed_get(db.value(), "k");
        CHECK(got && as_string(*got) == value_of(249));
        CHECK(committed_not_found(db.value(), "big"));
        CHECK(db.value().shutdown().has_value());
    }
    {
        auto inner = open_inner(base);
        DbInner& in = *inner;
        bool loser_seen = false;
        for (const auto& info : chain_of(in, "k")) {
            if (info.creator == loser) loser_seen = true;
        }
        for (const auto& batch : batches_of(in, "k")) {
            for (const auto& record : batch.records) {
                if (record.creator == loser) loser_seen = true;
            }
        }
        CHECK(!loser_seen);
        check_tree_clean(in);
        CHECK(in.shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// Vacuum whole-batch rounding under a pinned snapshot
// ------------------------------------------------------------------
void vacuum_whole_batch_rounding() {
    const std::string base = scratch_path("rounding");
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
        auto db = Db::open_with_options(base,
                                        Options{.config_path = conf});
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();
        for (std::size_t i = 0; i <= 30; ++i) {
            commit_put(d, "k", bytes_of(value_of(i)));
        }
        // Pin update 30's commit, then write past it.
        auto reader = d.begin();
        CHECK(reader.has_value());
        if (!reader) return;
        for (std::size_t i = 31; i < 60; ++i) {
            commit_put(d, "k", bytes_of(value_of(i)));
        }
        // Churn on J summons productive rounds (its garbage
        // crosses the share arm; the appends wake the
        // scheduler).
        for (int i = 0; i < 35; ++i) {
            commit_put(d, "J", bytes_of("j" + std::to_string(i)));
        }
        CHECK(wait_until(
            [&] { return productive_vacuum_lines(log_path) > 0; },
            90000));
        // The reader still reads its version — it survived
        // the round inside its batch.
        auto got = reader.value().get("k");
        CHECK(got.has_value());
        if (got) CHECK(as_string(*got) == value_of(30));
        // Shutdown with the reader still open: the scheduler
        // stops first, so no later round can collect the
        // boundary batch before the inspection below — the
        // state is exactly what the rounds under the live
        // snapshot left.
        CHECK(d.shutdown().has_value());
    }
    {
        auto inner = open_inner(base);
        DbInner& in = *inner;
        const auto chain = chain_of(in, "k");
        const auto batches = batches_of(in, "k");
        CHECK(!batches.empty());
        // The boundary batch — the one holding update 30's
        // record — is the OLDEST retained batch, and it is
        // severed: its previous-batch link is 0, the released
        // batches below it gone from the chain.
        const BatchContents& boundary = batches.back();
        bool has_30 = false;
        bool has_29 = false;
        for (const VersionRecord& r : boundary.records) {
            const std::string v = as_string(record_value(in, r));
            if (v == value_of(30)) has_30 = true;
            if (v == value_of(29)) has_29 = true;
        }
        CHECK(has_30);
        CHECK(boundary.previous_batch_head == 0);
        // Retained ENTIRE: update 29's record is collectable
        // (its successor committed at the horizon) but the
        // whole-batch rule keeps it in the boundary batch.
        CHECK(has_29);
        // The round did collect: fewer than the original 60
        // versions remain — but more than the 30 that strictly
        // survive (updates 30..59), the excess being exactly
        // the deferred garbage the rounding retains.
        std::size_t remaining = chain.size();
        for (const BatchContents& b : batches) {
            remaining += b.records.size();
        }
        CHECK(remaining < 60);
        CHECK(remaining > 30);
        check_tree_clean(in);

        // With the snapshot gone, a manual round collects
        // the rest: the chain is its head alone.
        auto round = run_vacuum_round(in);
        CHECK(round.has_value());
        const auto chain2 = chain_of(in, "k");
        CHECK(chain2.size() == 1);
        CHECK(!chain2.empty() &&
              chain2.back().version_chain_head == 0);
        check_tree_clean(in);
        CHECK(in.shutdown().has_value());
    }
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        auto latest = committed_get(db.value(), "k");
        CHECK(latest && as_string(*latest) == value_of(59));
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// Crash mid-spill: a frozen copy reopens consistently
// ------------------------------------------------------------------
void crash_mid_spill() {
    const std::string base = scratch_path("crash");
    cleanup(base);
    const std::string frozen = base + "-frozen";
    cleanup(frozen);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        // Committed spill traffic on "hot".
        for (std::size_t i = 0; i < 100; ++i) {
            commit_put(db.value(), "hot", bytes_of(value_of(i)));
        }
        // An uncommitted transaction whose own versions spill
        // on "k2" — its work is in the WAL, undecided.
        auto tx = db.value().begin();
        CHECK(tx.has_value());
        if (!tx) return;
        for (int i = 0; i < 30; ++i) {
            std::string v = "u" + std::to_string(i);
            v.resize(8, '.');
            CHECK(tx.value().put("k2", bytes_of(v)).has_value());
            CHECK(tx.value().delete_("k2").has_value());
        }
        // The freeze: files as they stand, no shutdown — the
        // crash. The handles are then deliberately leaked:
        // destroying them would run the close protocol, which
        // is not what a crash looks like. They are held by
        // statics so the leak is reachable memory (a crash
        // simulation, not a leak) under LeakSanitizer.
        copy_db_files(base, frozen);
        static auto* leaked_db = new auto(std::move(db).value());
        (void)leaked_db;
        static auto* leaked_tx = new auto(std::move(tx).value());
        (void)leaked_tx;
    }
    {
        // Recovery on the frozen copy: the committed key
        // reads at its newest value and the loser's key is
        // absent (its batch-resident versions were compensated
        // away, if its records reached the copy at all).
        auto db = Db::open(frozen);
        CHECK(db.has_value());
        if (!db) return;
        auto got = committed_get(db.value(), "hot");
        CHECK(got && as_string(*got) == value_of(99));
        CHECK(committed_not_found(db.value(), "k2"));
        CHECK(db.value().shutdown().has_value());
    }
    {
        auto inner = open_inner(frozen);
        check_tree_clean(*inner);
        CHECK(inner->shutdown().has_value());
    }
    cleanup(base);
    cleanup(frozen);
}

// ------------------------------------------------------------------
// Spill interacting with leaf splits
// ------------------------------------------------------------------
void spill_with_splits() {
    const std::string base = scratch_path("splits");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();
        auto key_of = [](int k) {
            return std::string(1, static_cast<char>('a' + k));
        };
        auto round_value = [](const std::string& key, int round) {
            std::string v = key + "-" + std::to_string(round);
            v.resize(8, '.');
            return v;
        };
        // Twenty rounds over 26 keys: every key's group
        // spills while the tree grows and splits around them.
        for (int round = 0; round < 20; ++round) {
            for (int k = 0; k < 26; ++k) {
                commit_put(d, key_of(k),
                           bytes_of(round_value(key_of(k), round)));
            }
        }
        auto pinned = d.begin();
        CHECK(pinned.has_value());
        if (!pinned) return;
        for (int round = 20; round < 40; ++round) {
            for (int k = 0; k < 26; ++k) {
                commit_put(d, key_of(k),
                           bytes_of(round_value(key_of(k), round)));
            }
        }
        // The pinned snapshot's scan resolves every key to
        // its round-19 value — read across spill batches, in
        // a tree that has split many times since.
        auto scanned = pinned.value().scan_range("", "");
        CHECK(scanned.has_value());
        if (scanned) {
            CHECK(scanned.value().size() == 26);
            for (const auto& entry : scanned.value()) {
                CHECK(as_string(entry.value) ==
                      round_value(entry.key, 19));
            }
        }
        CHECK(pinned.value().commit().has_value());
        // The current scan sees round 39 everywhere.
        auto reader = d.begin();
        CHECK(reader.has_value());
        if (reader) {
            auto now = reader.value().scan_range("", "");
            CHECK(now.has_value());
            if (now) {
                CHECK(now.value().size() == 26);
                for (const auto& entry : now.value()) {
                    CHECK(as_string(entry.value) ==
                          round_value(entry.key, 39));
                }
            }
            CHECK(reader.value().commit().has_value());
        }
        CHECK(d.shutdown().has_value());
    }
    {
        auto inner = open_inner(base);
        DbInner& in = *inner;
        // At least one key really spilled (its segment
        // carries a batch link) — the reads above crossed
        // batches.
        const auto chain = chain_of(in, "m");
        CHECK(!chain.empty() && chain.back().version_chain_head != 0);
        check_tree_clean(in);
        CHECK(in.shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// FSM batch figures (05 section 2)
// ------------------------------------------------------------------

// A config whose vacuum rounds run on the interval with a
// ZERO page quantum: they evaluate (refreshing figures) but
// cannot collect.
std::string figures_conf(const std::string& base,
                         const std::string& log_path) {
    const std::string conf = base + ".test.conf";
    write_text_file(conf,
                    "vacuum.interval_seconds = 1\n"
                    "vacuum.dead_percent_threshold = 0\n"
                    "vacuum.delete_threshold = 0\n"
                    "vacuum.max_pages = 0\n"
                    "vacuum.max_ms = 5000\n"
                    "log.file = " +
                        log_path + "\n");
    return conf;
}

// Waits until a vacuum round has STARTED after the moment of
// the call (the round's phase 0 evaluates every leaf, which
// is what refreshes the batch figures).
bool wait_for_evaluating_round(const std::string& log_path) {
    const std::size_t before = count_occurrences(
        read_text_file(log_path), "[vacuum] start");
    return wait_until(
        [&] {
            return count_occurrences(read_text_file(log_path),
                                     "[vacuum] start") > before;
        },
        30000);
}

void fsm_batch_figures() {
    // No snapshot: every batch is wholly collectable, so an
    // evaluating round sets every batch page's figure to the
    // full page size.
    {
        const std::string base = scratch_path("figures");
        cleanup(base);
        const std::string log_path = base + ".log";
        const std::string conf = figures_conf(base, log_path);
        {
            auto db = Db::open_with_options(
                base, Options{.config_path = conf});
            CHECK(db.has_value());
            if (!db) return;
            for (std::size_t i = 0; i < 60; ++i) {
                commit_put(db.value(), "k", bytes_of(value_of(i)));
            }
            CHECK(wait_for_evaluating_round(log_path));
            CHECK(db.value().shutdown().has_value());
        }
        {
            auto inner = open_inner(base);
            DbInner& in = *inner;
            const auto batches = batches_of(in, "k");
            CHECK(batches.size() >= 2);
            for (const BatchContents& b : batches) {
                for (const PageId id : b.pages) {
                    const auto entry = in.fsm().entry(id);
                    CHECK(entry && entry->garbage_bytes == kPageSize);
                }
            }
            CHECK(in.shutdown().has_value());
        }
        cleanup(base);
    }
    // A pinned snapshot: the newest batch holds versions the
    // snapshot still needs (figure 0); the oldest batch is
    // wholly collectable (figure 4096 per page).
    {
        const std::string base = scratch_path("figures2");
        cleanup(base);
        const std::string log_path = base + ".log";
        const std::string conf = figures_conf(base, log_path);
        {
            auto db = Db::open_with_options(
                base, Options{.config_path = conf});
            CHECK(db.has_value());
            if (!db) return;
            Db& d = db.value();
            for (std::size_t i = 0; i < 30; ++i) {
                commit_put(d, "k", bytes_of(value_of(i)));
            }
            auto reader = d.begin();
            CHECK(reader.has_value());
            if (!reader) return;
            for (std::size_t i = 30; i < 60; ++i) {
                commit_put(d, "k", bytes_of(value_of(i)));
            }
            CHECK(wait_for_evaluating_round(log_path));
            auto got = reader.value().get("k");
            CHECK(got.has_value());
            if (got) CHECK(as_string(*got) == value_of(29));
            CHECK(d.shutdown().has_value());
        }
        {
            auto inner = open_inner(base);
            DbInner& in = *inner;
            const auto batches = batches_of(in, "k");
            CHECK(batches.size() >= 2);
            if (batches.size() >= 2) {
                for (const PageId id : batches.front().pages) {
                    const auto entry = in.fsm().entry(id);
                    CHECK(entry && entry->garbage_bytes == 0);
                }
                for (const PageId id : batches.back().pages) {
                    const auto entry = in.fsm().entry(id);
                    CHECK(entry && entry->garbage_bytes == kPageSize);
                }
            }
            CHECK(in.shutdown().has_value());
        }
        cleanup(base);
    }
}

}  // namespace

int main() {
    spill_and_snapshot_reads();
    abort_after_spill();
    recovery_erases_batch_resident_loser();
    vacuum_whole_batch_rounding();
    crash_mid_spill();
    spill_with_splits();
    fsm_batch_figures();
    if (failures == 0) {
        std::printf("spill_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "spill_test: %d failure(s)\n", failures);
    return 1;
}
