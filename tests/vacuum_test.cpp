// Vacuum tests (design-mvcc/05 sections 4-6, 01 section 7,
// 06 sections 5.3-5.4, 03 section 2.6):
//
//   - registration: the scheduler's "vacuum" task is the real
//     one (run_task_now drives it; an empty database reports
//     idle), and a direct round on an empty database does
//     nothing;
//   - version collection: superseded versions are reclaimed
//     down to the visible minimum, and the hot-key chain bound
//     (Error::BufferFull) is relieved by a round;
//   - horizon protection: a live snapshot's version survives
//     rounds run while the snapshot is open, and is collected
//     by the first round after the snapshot ends;
//   - delete collection: committed tombstones are removed
//     entirely, including a deleted long key's key chain (the
//     FSM free count grows by the chain's pages);
//   - chain freeing order: a collected version's value chain
//     pages are InUse before the round and Free after it (the
//     logged rewrite dropped the references first);
//   - empty-leaf unlink: the leaf leaves the tree, its page is
//     Quarantined while an operation ticket taken before the
//     splice is outstanding, and is handed out again by the
//     allocator once the epoch has passed;
//   - bounded round: a one-page quantum makes partial
//     progress; later rounds finish the leaves, and the
//     conversion chains the quantum never funded stay InUse
//     at the refreshed figure until the open-time rebuild
//     recovers them;
//   - crash mid-vacuum: a frozen copy taken after a partial
//     round (rewrite logged, chains not yet freed) recovers
//     consistently — the rewrite replays, the leaked chain
//     pages come back Free through the FSM rebuild, and the
//     tree checker is clean;
//   - the overflow garbage refresh (05 section 3): an
//     evaluating round sets collectable chains' figures to
//     the full page size per page (retained chains stay 0),
//     the garbage-ratio trigger arms on chain garbage alone,
//     a funded round then collects the chains, and candidate
//     ranking follows aggregate (in-leaf + chain) garbage;
//   - the aborted-outcome drop rule: a transaction failed by
//     commit phase 1's I/O path (07 section 7.3) published
//     its aborted outcome WITHOUT undo, so its versions and
//     deleter marks sit in the chains under the status
//     entry's protection — scheduler-driven rounds must never
//     make its inserts visible or its deletes effective, and
//     the unit-level checks pin when an aborted outcome may
//     be dropped at all (round-start set + complete pass).
//     A loser's record that has migrated into a spill batch
//     adds the released-batch deferral: the batch's release
//     unlinks the trace, but a reader may still be streaming
//     the batch under its operation ticket, so the outcome
//     drops only once the epoch passes the batch's release
//     point — pinned at the DbInner gate seam, with the
//     batch-side wiring covered behaviourally.
//   - the start line (00 section 5.3): every round opens with
//     a [vacuum] start line naming its trigger (manual for
//     run_task_now and direct rounds, garbage-share for a
//     workload-summoned round).
//
// Suites alternate Db (public, for transactions) and DbInner
// (internal, for the FSM / scheduler / vacuum entry points)
// scopes over the same file, as the fsm and scheduler suites
// do — the two handles never coexist on one file.
//
// Plain main() + checks, in the style of the other suites.

#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <functional>
#include <optional>
#include <set>
#include <string>
#include <thread>
#include <vector>

#include <unistd.h>

#include "core/db_inner.hpp"
#include "jomodb/jomodb.hpp"
#include "scheduler/scheduler.hpp"
#include "scheduler/vacuum.hpp"
#include "storage/free_space_map.hpp"
#include "storage/page.hpp"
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
    return "/tmp/jomodb-vacuum-test-" +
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

std::vector<std::byte> pattern(std::size_t size, unsigned seed) {
    std::vector<std::byte> out(size);
    for (std::size_t i = 0; i < size; ++i) {
        out[i] = static_cast<std::byte>((i * 31 + seed) & 0xFF);
    }
    return out;
}

std::string as_string(std::span<const std::byte> bytes) {
    return {reinterpret_cast<const char*>(bytes.data()), bytes.size()};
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

// A configuration with every vacuum trigger disarmed (no
// interval, no workload arms), so rounds happen only when the
// test drives them, with the given work quantum.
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

// The version chain of `key`, newest first (empty when the key
// has no cells at all).
std::vector<Tree::VersionInfo> chain_of(DbInner& inner,
                                        const std::string& key) {
    Tree tree(inner);
    std::vector<Tree::VersionInfo> chain;
    auto visited = tree.visit_chain(
        key, [&](const std::vector<Tree::VersionInfo>& c) { chain = c; });
    CHECK(visited.has_value());
    return chain;
}

// Every page of the overflow chain headed at `head`, in walk
// order (the test-side twin of vacuum's enumeration).
std::vector<PageId> chain_pages(DbInner& inner, PageId head) {
    std::vector<PageId> pages;
    PageId current = head;
    while (current != kNoPage) {
        auto guard = inner.pool.fetch(current, LatchMode::kRead);
        CHECK(guard.has_value());
        if (!guard) break;
        if (!OverflowPage::is_overflow_image(guard.value().bytes())) break;
        const OverflowPage page(guard.value().bytes());
        pages.push_back(current);
        current = page.next_page();
        CHECK(pages.size() < 1000);  // cycle guard
    }
    return pages;
}

// Every overflow page referenced by any version of `key`
// (the versions' value chains).
std::set<PageId> version_chain_pages(DbInner& inner,
                                     const std::string& key) {
    std::set<PageId> pages;
    for (const auto& version : chain_of(inner, key)) {
        if (version.value_chain_head != kNoPage) {
            for (const PageId id :
                 chain_pages(inner, version.value_chain_head)) {
                pages.insert(id);
            }
        }
    }
    return pages;
}

// The garbage total over tree entries alone — the in-leaf
// accounting, without any overflow chain figures.
std::uint64_t tree_garbage_bytes(DbInner& inner) {
    std::uint64_t total = 0;
    for (const FsmEntry& entry : inner.fsm().entries()) {
        if (entry.kind == FsmKind::kTreeLeaf ||
            entry.kind == FsmKind::kTreeInternal) {
            total += entry.garbage_bytes;
        }
    }
    return total;
}

// A configuration with the garbage-ratio trigger arm armed
// (the delete arm parked at a huge threshold, no interval),
// so the workload predicate of 05 section 6 turns on the
// FSM's garbage total alone, with the given work quantum.
internal::LoadedConfig ratio_config(std::uint64_t dead_percent,
                                    std::uint64_t max_pages,
                                    std::uint64_t max_ms) {
    internal::LoadedConfig loaded;
    loaded.config.vacuum_interval_seconds = 0;
    loaded.config.vacuum_dead_percent_threshold = dead_percent;
    loaded.config.vacuum_delete_threshold = 100000000;
    loaded.config.vacuum_max_pages = max_pages;
    loaded.config.vacuum_max_ms = max_ms;
    return loaded;
}

void check_tree_clean(DbInner& inner) {
    jomodb_test::InvariantChecker checker(inner);
    const bool ok = checker.run();
    if (!ok) {
        std::fprintf(stderr, "tree checker: %s\n", checker.why.c_str());
    }
    CHECK(ok);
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

// Copies the DB file and every WAL segment, the frozen-crash
// pattern of the checkpoint suite.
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

bool wait_until(const std::function<bool()>& pred, int timeout_ms) {
    const auto deadline = std::chrono::steady_clock::now() +
                          std::chrono::milliseconds(timeout_ms);
    while (std::chrono::steady_clock::now() < deadline) {
        if (pred()) return true;
        std::this_thread::sleep_for(std::chrono::milliseconds(100));
    }
    return pred();
}

// Vacuum rounds that started, counted from the text log's
// start lines (every round logs one, productive or not).
std::size_t vacuum_start_lines(const std::string& log_path) {
    const std::string text = read_text_file(log_path);
    std::size_t count = 0;
    std::size_t pos = 0;
    while ((pos = text.find("[vacuum] start", pos)) != std::string::npos) {
        ++count;
        pos += 10;
    }
    return count;
}

// Vacuum rounds that reclaimed at least one version, counted
// from the text log's done lines.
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
// Registration and the idle round.
// ------------------------------------------------------------------
void registration_and_idle_round() {
    const std::string base = scratch_path("registration");
    cleanup(base);
    auto inner = DbInner::create(base, Options{.frame_count = 64},
                                 quiet_config(64, 1000));
    CHECK(inner.has_value());
    if (!inner) return;
    DbInner& in = *inner.value();

    // The task is registered under its design name, and a
    // manual run on an empty database reports idle.
    auto outcome = in.scheduler().run_task_now("vacuum");
    CHECK(outcome.has_value());
    if (outcome) CHECK(outcome.value() == TaskOutcome::kIdle);
    // (The name is not vacuously accepted: an unknown task
    // errors.)
    CHECK(!in.scheduler().run_task_now("no-such-task").has_value());

    auto round = run_vacuum_round(in);
    CHECK(round.has_value());
    if (round) CHECK(!round.value().did_work());

    CHECK(in.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// Version collection down to the visible minimum.
// ------------------------------------------------------------------
void version_collection() {
    const std::string base = scratch_path("versions");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        for (int i = 1; i <= 6; ++i) {
            commit_put(db.value(), "K",
                       bytes_of("value-" + std::to_string(i)));
        }
        commit_put(db.value(), "a", bytes_of("1"));
        commit_put(db.value(), "b", bytes_of("2"));
        CHECK(db.value().shutdown().has_value());
    }
    {
        auto inner = DbInner::open_existing(
            base, Options{.frame_count = 64}, quiet_config(64, 10000));
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        const PageId root = in.root_page_id();
        const auto before = in.fsm().entry(root);
        CHECK(before && before->garbage_bytes > 0);
        CHECK(chain_of(in, "K").size() == 6);

        // The round runs through the scheduler registration
        // itself (run_task_now drives the real task body).
        auto outcome = in.scheduler().run_task_now("vacuum");
        CHECK(outcome.has_value());
        if (outcome) CHECK(outcome.value() == TaskOutcome::kDidWork);

        CHECK(chain_of(in, "K").size() == 1);
        const auto after = in.fsm().entry(root);
        CHECK(after && after->garbage_bytes == 0);
        check_tree_clean(in);
        CHECK(in.shutdown().has_value());
    }
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        auto got = committed_get(db.value(), "K");
        CHECK(got && as_string(*got) == "value-6");
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// A hot key's spilled garbage is collected by vacuum: the
// dead versions leave in whole batches (05 section 4, class
// 5), the chain collapses to its head, and the key keeps
// accepting versions throughout — there is no bound for
// vacuum to relieve any more; it is space reclamation only.
// ------------------------------------------------------------------
void hot_key_relief() {
    const std::string base = scratch_path("hotkey");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        // 300 committed updates of one key: every one succeeds
        // (the spill of 01 section 3.4, not an error, absorbs
        // the growth).
        for (int i = 0; i < 300; ++i) {
            std::string v = "v" + std::to_string(i);
            v.resize(8, '.');
            commit_put(db.value(), "hot", bytes_of(v));
        }
        CHECK(db.value().shutdown().has_value());
    }
    {
        auto inner = DbInner::open_existing(
            base, Options{.frame_count = 64}, quiet_config(64, 10000));
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        // The in-leaf segment is short and carries a spill
        // link: most of the 300 versions live in batches.
        const auto before = chain_of(in, "hot");
        CHECK(before.size() < 100);
        CHECK(!before.empty() && before.back().version_chain_head != 0);
        auto round = run_vacuum_round(in);
        CHECK(round.has_value());
        if (round) CHECK(round.value().versions_reclaimed >= 250);
        // The chain is its head alone, batch link gone: every
        // batch was wholly collectable and released whole.
        const auto after = chain_of(in, "hot");
        CHECK(after.size() == 1);
        CHECK(!after.empty() && after.back().version_chain_head == 0);
        check_tree_clean(in);
        CHECK(in.shutdown().has_value());
    }
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_put(db.value(), "hot", bytes_of("vvvvvvvv"));
        commit_put(db.value(), "hot", bytes_of("wwwwwwww"));
        auto got = committed_get(db.value(), "hot");
        CHECK(got && as_string(*got) == "wwwwwwww");
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// Horizon protection: a live snapshot's version survives;
// after the snapshot ends, the next round collects it.
// ------------------------------------------------------------------
void horizon_protection() {
    const std::string base = scratch_path("horizon");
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
        // Seed: J accumulates garbage (all committed before the
        // reader begins), K starts at v0.
        for (int i = 0; i < 30; ++i) {
            commit_put(d, "J", bytes_of("j" + std::to_string(i)));
        }
        commit_put(d, "K", bytes_of("v0"));

        auto reader = d.begin();
        CHECK(reader.has_value());
        if (!reader) return;
        const std::size_t lines_before = productive_vacuum_lines(log_path);
        // K moves on past the reader's snapshot; J keeps
        // producing collectable garbage (and WAL appends that
        // wake the scheduler).
        commit_put(d, "K", bytes_of("v1"));
        commit_put(d, "K", bytes_of("v2"));
        commit_put(d, "K", bytes_of("v3"));
        for (int i = 30; i < 35; ++i) {
            commit_put(d, "J", bytes_of("j" + std::to_string(i)));
        }
        // A productive round runs while the reader is live...
        CHECK(wait_until(
            [&] { return productive_vacuum_lines(log_path) > lines_before; },
            90000));
        // ...and the reader still resolves K to its snapshot's
        // version: v0's cell survived the round.
        auto seen = reader.value().get("K");
        CHECK(seen.has_value());
        if (seen) CHECK(as_string(*seen) == "v0");
        CHECK(reader.value().commit().has_value());

        // With the snapshot gone, the next productive round
        // collects K's dead versions.
        const std::size_t lines_mid = productive_vacuum_lines(log_path);
        for (int i = 35; i < 40; ++i) {
            commit_put(d, "J", bytes_of("j" + std::to_string(i)));
        }
        CHECK(wait_until(
            [&] { return productive_vacuum_lines(log_path) > lines_mid; },
            90000));
        CHECK(d.shutdown().has_value());
    }
    {
        auto inner = DbInner::open_existing(base, Options{.frame_count = 64});
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        CHECK(chain_of(in, "K").size() == 1);
        Tree tree(in);
        auto latest = tree.get_latest("K");
        CHECK(latest.has_value());
        if (latest) CHECK(as_string(*latest) == "v3");
        check_tree_clean(in);
        CHECK(in.shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// Delete collection, including the deleted key's key chain.
// ------------------------------------------------------------------
void delete_collection_and_key_chain() {
    const std::string base = scratch_path("deletes");
    cleanup(base);
    const std::string long_key(1500, 'L');  // chained key (>1024)
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_put(db.value(), long_key, bytes_of("lv"));
        commit_put(db.value(), "gone", bytes_of("x"));
        for (int i = 0; i < 5; ++i) {
            commit_put(db.value(), "f" + std::to_string(i),
                       bytes_of("fv"));
        }
        auto tx = db.value().begin();
        CHECK(tx.has_value());
        if (tx) {
            CHECK(tx.value().delete_(long_key).has_value());
            CHECK(tx.value().delete_("gone").has_value());
            CHECK(tx.value().commit().has_value());
        }
        CHECK(db.value().shutdown().has_value());
    }
    {
        auto inner = DbInner::open_existing(
            base, Options{.frame_count = 64}, quiet_config(64, 10000));
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        // The tombstone still references the key chain.
        CHECK(chain_of(in, long_key).size() == 1);
        PageId key_chain_head = kNoPage;
        {
            auto guard = in.pool.fetch(in.root_page_id(), LatchMode::kRead);
            CHECK(guard.has_value());
            if (guard) {
                TreePage page(guard.value().bytes());
                for (std::size_t i = 0; i < page.cell_count(); ++i) {
                    const auto cell = page.leaf_cell(i);
                    if (cell.key_chain_head != kNoPage) {
                        key_chain_head = cell.key_chain_head;
                    }
                }
            }
        }
        CHECK(key_chain_head != kNoPage);
        const std::vector<PageId> key_pages =
            chain_pages(in, key_chain_head);
        CHECK(!key_pages.empty());
        const std::size_t free_before = in.fsm().free_page_count();

        auto round = run_vacuum_round(in);
        CHECK(round.has_value());
        if (round) CHECK(round.value().versions_reclaimed >= 2);

        // Both keys are gone entirely — no tombstone cells —
        // and the key chain's pages are Free.
        CHECK(chain_of(in, long_key).empty());
        CHECK(chain_of(in, "gone").empty());
        for (const PageId id : key_pages) {
            const auto entry = in.fsm().entry(id);
            CHECK(entry && entry->state == FsmState::kFree);
        }
        CHECK(in.fsm().free_page_count() >= free_before + key_pages.size());
        check_tree_clean(in);
        CHECK(in.shutdown().has_value());
    }
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        CHECK(committed_not_found(db.value(), long_key));
        CHECK(committed_not_found(db.value(), "gone"));
        auto got = committed_get(db.value(), "f3");
        CHECK(got && as_string(*got) == "fv");
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// Chain freeing order: collected versions' chain pages go
// InUse -> Free across the round that drops the references.
// ------------------------------------------------------------------
void chain_freeing_order() {
    const std::string base = scratch_path("chains");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_put(db.value(), "K", pattern(5000, 1));  // 2-page chain
        commit_put(db.value(), "K", pattern(6000, 2));  // 2-page chain
        commit_put(db.value(), "K", bytes_of("small"));
        CHECK(db.value().shutdown().has_value());
    }
    {
        auto inner = DbInner::open_existing(
            base, Options{.frame_count = 64}, quiet_config(64, 10000));
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        const auto chain = chain_of(in, "K");
        CHECK(chain.size() == 3);
        std::set<PageId> chain_page_set;
        for (const auto& version : chain) {
            if (version.value_chain_head != kNoPage) {
                for (const PageId id :
                     chain_pages(in, version.value_chain_head)) {
                    chain_page_set.insert(id);
                }
            }
        }
        CHECK(chain_page_set.size() == 4);
        for (const PageId id : chain_page_set) {
            const auto entry = in.fsm().entry(id);
            CHECK(entry && entry->state == FsmState::kInUse);
        }
        auto round = run_vacuum_round(in);
        CHECK(round.has_value());
        if (round) {
            CHECK(round.value().versions_reclaimed == 2);
            CHECK(round.value().chain_pages_freed == 4);
        }
        for (const PageId id : chain_page_set) {
            const auto entry = in.fsm().entry(id);
            CHECK(entry && entry->state == FsmState::kFree);
        }
        CHECK(chain_of(in, "K").size() == 1);
        Tree tree(in);
        auto latest = tree.get_latest("K");
        CHECK(latest.has_value());
        if (latest) CHECK(as_string(*latest) == "small");
        check_tree_clean(in);
        CHECK(in.shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// Empty-leaf unlink and the quarantine epoch.
// ------------------------------------------------------------------
void empty_leaf_unlink_and_quarantine() {
    const std::string base = scratch_path("unlink");
    cleanup(base);
    constexpr int kKeys = 300;
    auto key_name = [](int i) {
        char buf[32];
        std::snprintf(buf, sizeof buf, "key-%04d", i);
        return std::string(buf);
    };
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        for (int i = 0; i < kKeys; ++i) {
            commit_put(db.value(), key_name(i), pattern(200, i % 251));
        }
        CHECK(db.value().shutdown().has_value());
    }
    // Find the second leaf and its keys.
    PageId leaf_id = kNoPage;
    std::vector<std::string> leaf_keys;
    {
        auto inner = DbInner::open_existing(base, Options{.frame_count = 64});
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        // Descend to the leftmost leaf, then follow right links.
        PageId current = in.root_page_id();
        for (;;) {
            auto guard = in.pool.fetch(current, LatchMode::kRead);
            CHECK(guard.has_value());
            if (!guard) return;
            TreePage page(guard.value().bytes());
            if (page.type() == PageType::kLeaf) break;
            current = page.internal_cell(0).child;
        }
        std::vector<PageId> leaves;
        while (current != kNoPage) {
            leaves.push_back(current);
            auto guard = in.pool.fetch(current, LatchMode::kRead);
            CHECK(guard.has_value());
            if (!guard) break;
            TreePage page(guard.value().bytes());
            current = page.right_link();
        }
        CHECK(leaves.size() >= 3);
        if (leaves.size() < 3) return;
        leaf_id = leaves[1];
        auto guard = in.pool.fetch(leaf_id, LatchMode::kRead);
        CHECK(guard.has_value());
        if (guard) {
            TreePage page(guard.value().bytes());
            CHECK(page.cell_count() > 0);
            for (std::size_t i = 0; i < page.cell_count(); ++i) {
                const auto cell = page.leaf_cell(i);
                CHECK(cell.key_chain_head == kNoPage);
                leaf_keys.push_back(as_string(cell.key));
            }
        }
        CHECK(!leaf_keys.empty());
        CHECK(in.shutdown().has_value());
    }
    // Delete exactly that leaf's keys.
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        auto tx = db.value().begin();
        CHECK(tx.has_value());
        if (tx) {
            for (const std::string& key : leaf_keys) {
                CHECK(tx.value().delete_(key).has_value());
            }
            CHECK(tx.value().commit().has_value());
        }
        CHECK(db.value().shutdown().has_value());
    }
    {
        auto inner = DbInner::open_existing(
            base, Options{.frame_count = 64}, quiet_config(64, 10000));
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        const auto entry_before = in.fsm().entry(leaf_id);
        CHECK(entry_before && entry_before->state == FsmState::kEmpty);
        {
            // An operation ticket taken before the round stands
            // in for an in-flight descent: while it is
            // outstanding, the unlinked page must not be reused.
            auto ticket = in.begin_op_ticket();
            auto round = run_vacuum_round(in);
            CHECK(round.has_value());
            if (round) CHECK(round.value().pages_touched >= 1);
            const auto quarantined = in.fsm().entry(leaf_id);
            CHECK(quarantined &&
                  quarantined->state == FsmState::kQuarantined);
            check_tree_clean(in);
            auto alloc = in.allocate_page();
            CHECK(alloc.has_value());
            if (alloc) CHECK(alloc.value() != leaf_id);
        }
        // The ticket is returned. One more tree operation
        // issues (and returns) a fresh ticket, moving the epoch
        // past the splice; the allocator's release pass then
        // frees the page and hands it out.
        Tree tree(in);
        auto probe = tree.get_latest(key_name(0));
        CHECK(probe.has_value());
        auto alloc = in.allocate_page();
        CHECK(alloc.has_value());
        if (alloc) CHECK(alloc.value() == leaf_id);
        const auto claimed = in.fsm().entry(leaf_id);
        CHECK(claimed && claimed->state == FsmState::kInTree);
        check_tree_clean(in);
        CHECK(in.shutdown().has_value());
    }
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        for (const std::string& key : leaf_keys) {
            CHECK(committed_not_found(db.value(), key));
        }
        auto got = committed_get(db.value(), key_name(0));
        CHECK(got && got->size() == 200);
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// A bounded round makes partial progress; later rounds finish.
// ------------------------------------------------------------------
void bounded_round() {
    const std::string base = scratch_path("bounded");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        for (int i = 0; i < 60; ++i) {
            char buf[32];
            std::snprintf(buf, sizeof buf, "b-%03d", i);
            for (int v = 0; v < 3; ++v) {
                commit_put(db.value(), buf,
                           pattern(300, i * 3 + v));
            }
        }
        CHECK(db.value().shutdown().has_value());
    }
    {
        auto inner = DbInner::open_existing(
            base, Options{.frame_count = 64}, quiet_config(1, 100000));
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        CHECK(in.fsm().total_garbage_bytes() > 0);
        // One page of quantum: exactly one leaf is rewritten,
        // and garbage remains for later rounds.
        auto first = run_vacuum_round(in);
        CHECK(first.has_value());
        if (first) {
            CHECK(first.value().pages_touched == 1);
            CHECK(first.value().versions_reclaimed > 0);
        }
        CHECK(in.fsm().total_garbage_bytes() > 0);
        // Rounds proceed until no leaf carries garbage. The
        // total does NOT reach zero in-session, by design:
        // every dead version here owns a one-page conversion
        // chain (06 section 3.4 — a superseded inline value is
        // converted to a chain), and a one-page round spends
        // its whole quantum on the leaf rewrite, so the chain
        // marking is never funded. The chains stay InUse,
        // unreferenced, carrying the refreshed full-page
        // garbage figure (05 sections 3 and 5.3) until the
        // open-time rebuild recovers them — asserted below.
        auto leaf_garbage = [&] {
            std::uint64_t total = 0;
            for (const FsmEntry& entry : in.fsm().entries()) {
                if (entry.kind == FsmKind::kTreeLeaf) {
                    total += entry.garbage_bytes;
                }
            }
            return total;
        };
        int rounds = 1;
        while (leaf_garbage() > 0 && rounds < 60) {
            auto round = run_vacuum_round(in);
            CHECK(round.has_value());
            ++rounds;
        }
        CHECK(leaf_garbage() == 0);
        CHECK(rounds >= 2);
        CHECK(chain_of(in, "b-000").size() == 1);
        CHECK(chain_of(in, "b-059").size() == 1);
        // 60 keys x 2 dead versions x 1 conversion-chain page,
        // all leaked in-session at the refreshed figure.
        std::size_t leaked = 0;
        for (const FsmEntry& entry : in.fsm().entries()) {
            if (entry.kind == FsmKind::kOverflow &&
                entry.state == FsmState::kInUse) {
                CHECK(entry.garbage_bytes == 4096);
                ++leaked;
            }
        }
        CHECK(leaked == 120);
        CHECK(in.fsm().total_garbage_bytes() == 120 * 4096);
        check_tree_clean(in);
        CHECK(in.shutdown().has_value());
    }
    {
        // The rebuild at open recovers the leaked chains
        // (05 section 7): the total reaches zero at last.
        auto inner = DbInner::open_existing(base, Options{.frame_count = 64});
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        CHECK(in.fsm().total_garbage_bytes() == 0);
        check_tree_clean(in);
        CHECK(in.shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// Crash mid-vacuum: the frozen copy recovers consistently.
// ------------------------------------------------------------------
void crash_mid_vacuum() {
    const std::string base = scratch_path("crash");
    const std::string copy = scratch_path("crash-copy");
    cleanup(base);
    cleanup(copy);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_put(db.value(), "K", pattern(5000, 1));
        commit_put(db.value(), "K", pattern(6000, 2));
        commit_put(db.value(), "K", bytes_of("small"));
        for (int i = 0; i < 10; ++i) {
            commit_put(db.value(), "x" + std::to_string(i),
                       bytes_of("xv"));
        }
        CHECK(db.value().shutdown().has_value());
    }
    std::set<PageId> leaked_chain_pages;
    {
        auto inner = DbInner::open_existing(
            base, Options{.frame_count = 64}, quiet_config(1, 100000));
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        for (const auto& version : chain_of(in, "K")) {
            if (version.value_chain_head != kNoPage) {
                for (const PageId id :
                     chain_pages(in, version.value_chain_head)) {
                    leaked_chain_pages.insert(id);
                }
            }
        }
        CHECK(leaked_chain_pages.size() == 4);
        // A one-page round: the leaf rewrite is logged (the
        // versions are reclaimed), but the quantum is spent
        // before a single chain page can be marked — the
        // classic mid-vacuum interruption point.
        auto round = run_vacuum_round(in);
        CHECK(round.has_value());
        if (round) {
            CHECK(round.value().versions_reclaimed == 2);
            CHECK(round.value().chain_pages_freed == 0);
        }
        for (const PageId id : leaked_chain_pages) {
            const auto entry = in.fsm().entry(id);
            CHECK(entry && entry->state == FsmState::kInUse);
        }
        // Make the WAL durable, then freeze the file family:
        // the copy is the state a crash at this instant would
        // leave behind.
        CHECK(in.log.flush_up_to(in.log.next_lsn()).has_value());
        copy_db_files(base, copy);
        CHECK(in.shutdown().has_value());
    }
    {
        // Recovery on the frozen copy: the PageRewrite replays
        // (K is at its newest version, chain length 1), the
        // tree is consistent, and the never-freed chain pages
        // are recovered as Free by the FSM rebuild's
        // reachability pass.
        auto inner = DbInner::open_existing(copy, Options{.frame_count = 64});
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        CHECK(chain_of(in, "K").size() == 1);
        Tree tree(in);
        auto latest = tree.get_latest("K");
        CHECK(latest.has_value());
        if (latest) CHECK(as_string(*latest) == "small");
        for (const PageId id : leaked_chain_pages) {
            const auto entry = in.fsm().entry(id);
            CHECK(entry && entry->state == FsmState::kFree);
        }
        auto scanned = tree.scan_latest("", "");
        CHECK(scanned.has_value());
        if (scanned) CHECK(scanned.value().size() == 11);
        check_tree_clean(in);
        CHECK(in.shutdown().has_value());
    }
    cleanup(base);
    cleanup(copy);
}

// ------------------------------------------------------------------
// The overflow garbage refresh (05 section 3): a round that
// only evaluates — its page quantum is zero, so it collects
// nothing — still refreshes the chain figures of the
// versions it finds collectable to the full page size per
// page, and the FSM total then includes the chains. A
// retained version's chain keeps a zero figure.
// ------------------------------------------------------------------
void chain_garbage_figures() {
    const std::string base = scratch_path("chainfigures");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_put(db.value(), "live", pattern(5000, 7));  // retained
        commit_put(db.value(), "K", pattern(5000, 1));     // 2-page chain
        commit_put(db.value(), "K", pattern(6000, 2));     // 2-page chain
        commit_put(db.value(), "K", bytes_of("small"));
        CHECK(db.value().shutdown().has_value());
    }
    {
        auto inner = DbInner::open_existing(
            base, Options{.frame_count = 64}, quiet_config(0, 10000));
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        // K's two dead versions own four chain pages between
        // them; "live" owns two more, retained.
        const std::set<PageId> dead_pages = [&] {
            std::set<PageId> pages;
            const auto chain = chain_of(in, "K");
            CHECK(chain.size() == 3);
            for (std::size_t i = 1; i < chain.size(); ++i) {
                for (const PageId id :
                     chain_pages(in, chain[i].value_chain_head)) {
                    pages.insert(id);
                }
            }
            return pages;
        }();
        CHECK(dead_pages.size() == 4);
        const std::set<PageId> live_pages =
            version_chain_pages(in, "live");
        CHECK(live_pages.size() == 2);
        for (const PageId id : dead_pages) {
            const auto entry = in.fsm().entry(id);
            CHECK(entry && entry->state == FsmState::kInUse);
            CHECK(entry && entry->garbage_bytes == 0);
        }
        // Before any evaluation, the total is the in-leaf
        // accounting alone — well below the chains' footprint.
        const std::uint64_t in_leaf = tree_garbage_bytes(in);
        CHECK(in.fsm().total_garbage_bytes() == in_leaf);
        CHECK(in_leaf < 4 * 4096);

        // A zero-quantum round: evaluation and the refresh
        // happen, collection cannot.
        auto round = run_vacuum_round(in);
        CHECK(round.has_value());
        if (round) CHECK(!round.value().did_work());
        CHECK(chain_of(in, "K").size() == 3);

        for (const PageId id : dead_pages) {
            const auto entry = in.fsm().entry(id);
            CHECK(entry && entry->state == FsmState::kInUse);
            CHECK(entry && entry->garbage_bytes == 4096);
        }
        for (const PageId id : live_pages) {
            const auto entry = in.fsm().entry(id);
            CHECK(entry && entry->state == FsmState::kInUse);
            CHECK(entry && entry->garbage_bytes == 0);
        }
        CHECK(in.fsm().total_garbage_bytes() == in_leaf + 4 * 4096);
        check_tree_clean(in);
        CHECK(in.shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// The garbage-ratio trigger (05 section 6) on chain garbage
// alone: with the in-leaf figures below the threshold, the
// workload predicate is unarmed; once a round's evaluation
// has refreshed the collectable chains' figures, the same
// predicate is armed by the chains' footprint alone. A
// funded round then collects the chains and the total
// returns to zero.
// ------------------------------------------------------------------
void chain_garbage_trigger() {
    const std::string base = scratch_path("chaintrigger");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_put(db.value(), "K", pattern(5000, 1));
        commit_put(db.value(), "K", pattern(6000, 2));
        commit_put(db.value(), "K", bytes_of("small"));
        for (int i = 0; i < 4; ++i) {
            commit_put(db.value(), "s" + std::to_string(i),
                       bytes_of("sv"));
        }
        CHECK(db.value().shutdown().has_value());
    }
    // The predicate's own comparison (register_vacuum_task's
    // garbage arm), restated on the FSM's figures.
    auto ratio_due = [](DbInner& in, std::uint64_t total) {
        const std::uint64_t file_bytes =
            in.page_count() * static_cast<std::uint64_t>(kPageSize);
        return total * 100 >= file_bytes * 20;
    };
    std::set<PageId> chain_page_set;
    {
        auto inner = DbInner::open_existing(base,
                                            Options{.frame_count = 64},
                                            ratio_config(20, 0, 10000));
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        chain_page_set = version_chain_pages(in, "K");
        CHECK(chain_page_set.size() == 4);
        // Unarmed: neither the total nor its in-leaf part
        // reaches 20% of the file's bytes.
        CHECK(!ratio_due(in, in.fsm().total_garbage_bytes()));
        CHECK(!ratio_due(in, tree_garbage_bytes(in)));

        // A zero-quantum round through the registered task:
        // it evaluates (and refreshes) but cannot collect.
        auto outcome = in.scheduler().run_task_now("vacuum");
        CHECK(outcome.has_value());
        if (outcome) CHECK(outcome.value() == TaskOutcome::kIdle);
        CHECK(chain_of(in, "K").size() == 3);

        // Armed — by the chains alone: the in-leaf part is
        // unchanged and still below the threshold.
        CHECK(ratio_due(in, in.fsm().total_garbage_bytes()));
        CHECK(!ratio_due(in, tree_garbage_bytes(in)));
        CHECK(in.fsm().total_garbage_bytes() ==
              tree_garbage_bytes(in) + 4 * 4096);
        CHECK(in.shutdown().has_value());
    }
    {
        // A funded round collects the versions and frees the
        // chains; the total returns to zero.
        auto inner = DbInner::open_existing(base,
                                            Options{.frame_count = 64},
                                            ratio_config(20, 64, 10000));
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        auto outcome = in.scheduler().run_task_now("vacuum");
        CHECK(outcome.has_value());
        if (outcome) CHECK(outcome.value() == TaskOutcome::kDidWork);
        for (const PageId id : chain_page_set) {
            const auto entry = in.fsm().entry(id);
            CHECK(entry && entry->state == FsmState::kFree);
        }
        CHECK(in.fsm().total_garbage_bytes() == 0);
        CHECK(chain_of(in, "K").size() == 1);
        check_tree_clean(in);
        CHECK(in.shutdown().has_value());
    }
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        auto got = committed_get(db.value(), "K");
        CHECK(got && as_string(*got) == "small");
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// Candidate ranking by aggregate garbage (05 section 6):
// with one page of quantum, the round collects the leaf
// whose garbage is mostly overflow chain ahead of a leaf
// with more in-leaf garbage but no chains — the in-leaf
// figures alone would have ranked them the other way.
// ------------------------------------------------------------------
void aggregate_ranking() {
    const std::string base = scratch_path("ranking");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        Db& d = db.value();
        for (int i = 0; i < 100; ++i) {
            char buf[16];
            std::snprintf(buf, sizeof buf, "a-%03d", i);
            commit_put(d, buf, pattern(200, i % 251));
            std::snprintf(buf, sizeof buf, "z-%03d", i);
            commit_put(d, buf, pattern(200, (i + 50) % 251));
        }
        // Leaf A material: six filler keys deleted — six
        // tombstone cells of in-leaf garbage (~255 bytes
        // each), no chains (a tombstone's value stays inline
        // in its cell; it is still the newest version of its
        // key). The keys sit among live fillers, so their
        // leaf stays InTree — an all-tombstone leaf would be
        // Empty-state and leave through phase 1 instead.
        {
            auto tx = d.begin();
            CHECK(tx.has_value());
            if (tx) {
                for (int i = 40; i < 46; ++i) {
                    char buf[16];
                    std::snprintf(buf, sizeof buf, "a-%03d", i);
                    CHECK(tx.value().delete_(buf).has_value());
                }
                CHECK(tx.value().commit().has_value());
            }
        }
        // Leaf B material: z-500 with two dead versions whose
        // values are 2-page chains each — a small in-leaf
        // figure (~2 reference cells), a large aggregate.
        commit_put(d, "z-500", pattern(5000, 1));
        commit_put(d, "z-500", pattern(5000, 2));
        commit_put(d, "z-500", bytes_of("sv"));
        CHECK(d.shutdown().has_value());
    }
    {
        auto inner = DbInner::open_existing(base,
                                            Options{.frame_count = 64},
                                            ratio_config(20, 1, 100000));
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        CHECK(chain_of(in, "a-040").size() == 1);  // a tombstone
        CHECK(chain_of(in, "z-500").size() == 3);
        const std::set<PageId> b_chain_pages =
            version_chain_pages(in, "z-500");
        CHECK(b_chain_pages.size() == 4);

        // One page of quantum: exactly one leaf is rewritten,
        // and by aggregate garbage it is z-500's — the round
        // reclaims its two dead versions and nothing else.
        auto round = run_vacuum_round(in);
        CHECK(round.has_value());
        if (round) {
            CHECK(round.value().versions_reclaimed == 2);
            CHECK(round.value().pages_touched == 1);
        }
        CHECK(chain_of(in, "z-500").size() == 1);
        // The tombstones were not touched this round.
        CHECK(chain_of(in, "a-040").size() == 1);
        CHECK(chain_of(in, "a-045").size() == 1);
        // z-500's chains were not freed (the quantum went to
        // the rewrite) — they stay InUse at the refreshed
        // figure, the state the next round inherits.
        for (const PageId id : b_chain_pages) {
            const auto entry = in.fsm().entry(id);
            CHECK(entry && entry->state == FsmState::kInUse);
            CHECK(entry && entry->garbage_bytes == 4096);
        }
        check_tree_clean(in);
        CHECK(in.shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// The aborted-outcome drop rule, end to end: commit phase 1's
// I/O failure (07 section 7.3) publishes the aborted outcome
// WITHOUT running undo, so the failed transaction's applied
// insert and its deleter mark remain physically in the chains,
// invisible only because the status entry resolves the
// creator/deleter as aborted. If vacuum dropped that outcome
// before a complete pass retired the physical traces, the ID
// would read as committed-at-0: the insert would become
// visible and the delete would take effect. Scheduler-driven
// rounds run here (interval + garbage trigger armed); the
// failed transaction's keys must stay exactly as if it had
// never run, before and after a restart.
// ------------------------------------------------------------------
void commit_phase1_failure_stays_invisible() {
    const std::string base = scratch_path("phase1fail");
    cleanup(base);
    const std::string conf = base + ".test.conf";
    const std::string log_path = base + ".log";
    write_text_file(conf,
                    "memory.transaction_limit_bytes = 1000000\n"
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
        commit_put(d, "victim", bytes_of("old-value"));
        for (int i = 0; i < 6; ++i) {
            commit_put(d, "churn",
                       bytes_of("churn-" + std::to_string(i)));
        }

        // The failing transaction: an applied insert and an
        // applied delete first (both memory-staged, so they
        // land in the chains at call time), then a value too
        // large for the memory limit, which spill-stages and
        // defers to commit phase 1.
        const auto big = pattern(2'000'000, 7);
        {
            auto tx = d.begin();
            CHECK(tx.has_value());
            if (!tx) return;
            CHECK(tx.value().put("ins", bytes_of("planted"))
                      .has_value());
            CHECK(tx.value().delete_("victim").has_value());
            CHECK(tx.value().put("big", big).has_value());
            // Damage the spill file under the transaction:
            // phase 1's read-back of the deferred payload then
            // fails with Error::Io — the one abort path that
            // publishes without undo. (The file is found by
            // name; its owner ID is whatever this transaction
            // was assigned.)
            std::string spill;
            const std::filesystem::path dir =
                std::filesystem::path(base).parent_path();
            const std::string prefix =
                std::filesystem::path(base).filename().string() +
                ".spill.";
            for (const auto& entry :
                 std::filesystem::directory_iterator(dir)) {
                const std::string name =
                    entry.path().filename().string();
                if (name.starts_with(prefix)) {
                    spill = entry.path().string();
                }
            }
            CHECK(!spill.empty());
            if (!spill.empty()) {
                CHECK(::truncate(spill.c_str(), 0) == 0);
            }
            auto committed = tx.value().commit();
            CHECK(!committed.has_value());
            if (!committed) {
                CHECK(committed.error().error == Error::Io);
            }
        }
        // The status entry alone keeps the traces invisible.
        CHECK(committed_not_found(d, "ins"));
        CHECK(committed_not_found(d, "big"));
        auto victim = committed_get(d, "victim");
        CHECK(victim && as_string(*victim) == "old-value");

        // Scheduler rounds run (the productive-round lines in
        // the text log are the witness); after each, the same
        // assertions must hold. The first post-failure round is
        // the one that collects "ins" and clears the mark.
        std::size_t lines = productive_vacuum_lines(log_path);
        for (int round_no = 0; round_no < 2; ++round_no) {
            for (int i = 0; i < 5; ++i) {
                commit_put(d, "churn",
                           bytes_of("more-" + std::to_string(round_no) +
                                    "-" + std::to_string(i)));
            }
            CHECK(wait_until(
                [&] { return productive_vacuum_lines(log_path) > lines; },
                60000));
            lines = productive_vacuum_lines(log_path);
            CHECK(committed_not_found(d, "ins"));
            CHECK(committed_not_found(d, "big"));
            auto after = committed_get(d, "victim");
            CHECK(after && as_string(*after) == "old-value");
        }
        CHECK(d.shutdown().has_value());
    }
    {
        // After a restart the loser is undone by recovery; the
        // end state is the same.
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        CHECK(committed_not_found(db.value(), "ins"));
        CHECK(committed_not_found(db.value(), "big"));
        auto victim = committed_get(db.value(), "victim");
        CHECK(victim && as_string(*victim) == "old-value");
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// The drop rule's gate, at the unit level (driven directly
// against DbInner's status table): a round-start aborted
// outcome drops after a COMPLETE pass and is kept by a
// cut-short one, while the committed arm (csn <= horizon)
// drops either way — the table's growth stays bounded for the
// ordinary paths.
// ------------------------------------------------------------------
void status_outcome_drop_rule() {
    {
        const std::string base = scratch_path("dropfull");
        cleanup(base);
        auto inner = DbInner::create(base, Options{.frame_count = 64},
                                     quiet_config(64, 10000));
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        in.begin_snapshot(501);
        in.publish_aborted(501);
        in.begin_snapshot(502);
        CHECK(in.publish_committed(502) == 1);
        auto round = run_vacuum_round(in);
        CHECK(round.has_value());
        // Complete pass: both outcomes dropped.
        CHECK(in.status_of(501).kind == TxStatus::Kind::kUnknown);
        CHECK(in.status_of(502).kind == TxStatus::Kind::kUnknown);
        CHECK(in.shutdown().has_value());
        cleanup(base);
    }
    {
        const std::string base = scratch_path("dropcut");
        cleanup(base);
        // A zero page quantum cuts every round at its first
        // step: no pass is ever complete.
        auto inner = DbInner::create(base, Options{.frame_count = 64},
                                     quiet_config(0, 100000));
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        in.begin_snapshot(601);
        in.publish_aborted(601);
        in.begin_snapshot(602);
        CHECK(in.publish_committed(602) == 1);
        auto round = run_vacuum_round(in);
        CHECK(round.has_value());
        // The aborted outcome survives the cut-short round;
        // the committed arm is not gated and drops as before.
        CHECK(in.status_of(601).kind == TxStatus::Kind::kAborted);
        CHECK(in.status_of(602).kind == TxStatus::Kind::kUnknown);
        CHECK(in.shutdown().has_value());
        cleanup(base);
    }
}

// ------------------------------------------------------------------
// Start line (00 section 5.3): every round — scheduler-driven
// or direct — opens with a [vacuum] start line naming its
// trigger, symmetric with the checkpoint task's start line;
// the summary line still follows a productive round.
// ------------------------------------------------------------------
void start_line_names_trigger() {
    // Manual: run_task_now and a direct round both report
    // trigger=manual.
    const std::string base = scratch_path("startline");
    cleanup(base);
    const std::string log_path = base + ".log";
    {
        internal::LoadedConfig loaded;
        loaded.config.vacuum_interval_seconds = 0;
        loaded.config.vacuum_dead_percent_threshold = 0;
        loaded.config.vacuum_delete_threshold = 0;
        loaded.config.log_file = log_path;
        auto inner = DbInner::create(base, Options{.frame_count = 64},
                                     loaded);
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        auto ran = in.scheduler().run_task_now("vacuum");
        CHECK(ran.has_value());
        auto round = run_vacuum_round(in);
        CHECK(round.has_value());
        CHECK(in.shutdown().has_value());
    }
    {
        const std::string text = read_text_file(log_path);
        std::size_t occurrences = 0;
        for (std::size_t pos = 0;
             (pos = text.find("[vacuum] start (trigger=manual)", pos)) !=
                 std::string::npos;
             pos += 10) {
            ++occurrences;
        }
        CHECK(occurrences == 2);  // run_task_now + the direct round
    }
    cleanup(base);

    // Garbage-share: with the interval disabled and the delete
    // arm parked, a garbage-heavy workload can only be summoned
    // by the garbage-share arm, and the start line says so.
    const std::string base2 = scratch_path("startshare");
    cleanup(base2);
    const std::string conf2 = base2 + ".test.conf";
    const std::string log2 = base2 + ".log";
    write_text_file(conf2,
                    "vacuum.interval_seconds = 0\n"
                    "vacuum.dead_percent_threshold = 1\n"
                    "vacuum.delete_threshold = 100000000\n"
                    "vacuum.max_pages = 10000\n"
                    "vacuum.max_ms = 5000\n"
                    "log.file = " +
                        log2 + "\n");
    {
        auto db = Db::open_with_options(
            base2, Options{.config_path = conf2});
        CHECK(db.has_value());
        if (!db) return;
        // The garbage must be IN-LEAF garbage: the trigger
        // reads the FSM total, and a hot key's dead versions
        // spill into batches whose figures only a vacuum
        // evaluation refreshes — so the workload spreads its
        // dead versions over many keys (three versions each,
        // the two older ones dead in the leaf), which crosses
        // the 1% share on leaf figures alone.
        for (int k = 0; k < 80; ++k) {
            const std::string key = "k" + std::to_string(k);
            for (int i = 0; i < 3; ++i) {
                commit_put(db.value(), key, pattern(100, k + i));
            }
        }
        CHECK(wait_until(
            [&] {
                return read_text_file(log2).find(
                           "[vacuum] start (trigger=garbage-share)") !=
                       std::string::npos;
            },
            30000));
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base2);
}

// ------------------------------------------------------------------
// The released-batch deferral of the aborted-outcome drop,
// at the DbInner gate seam: an aborted outcome named by a
// batch a round RELEASED must survive the round — a reader
// may still be streaming that batch under its operation
// ticket, resolving the outcome with no latch held — and may
// drop only on a later round, once the operation epoch has
// passed the batch's release point (the same drain condition
// that frees the batch's pages). A fully deterministic
// in-flight stream cannot be held open across a round
// through the public seams (a get's ticket lives only for
// the call, and a snapshot old enough to reach the record
// pins the horizon and retains the batch), so the gate is
// pinned here, where the ticket and the release point are
// both directly manipulable; the batch-side wiring (the
// analysis collecting the IDs, the severing registering
// them) is covered behaviourally by
// phase1_failure_record_in_released_batch below.
// ------------------------------------------------------------------
void aborted_drop_deferred_by_released_batch() {
    const std::string base = scratch_path("dropdefer");
    cleanup(base);
    auto inner = DbInner::create(base, Options{.frame_count = 64},
                                 quiet_config(10000, 10000));
    CHECK(inner.has_value());
    if (!inner) return;
    DbInner& in = *inner.value();
    in.begin_snapshot(501);
    in.publish_aborted(501);
    in.begin_snapshot(502);
    in.publish_aborted(502);
    // A reader's ticket in flight, as a batch stream holds:
    // the release point a severing in this state records is
    // the current epoch value, and the deferral for 501 is
    // registered against it. 502's deferral names a point the
    // epoch has already passed (0), so it must not block.
    auto ticket = in.begin_op_ticket();
    const std::uint64_t release_after = in.op_tickets_issued();
    in.defer_aborted_outcome_drop(501, release_after);
    in.defer_aborted_outcome_drop(502, 0);
    // A complete round runs while the ticket is held: the
    // round-start set names both outcomes and the pass is
    // complete, yet 501's outcome survives — its batch's
    // quarantine has not drained — while 502's drops.
    auto round = run_vacuum_round(in);
    CHECK(round.has_value());
    CHECK(in.status_of(501).kind == TxStatus::Kind::kAborted);
    CHECK(in.status_of(502).kind == TxStatus::Kind::kUnknown);
    // The stream ends; one more operation issued and drained
    // moves the oldest active ticket past the release point.
    ticket = DbInner::OpTicket{};
    { auto past = in.begin_op_ticket(); }
    // The next complete round re-checks the deferral against
    // the epoch and now drops the outcome.
    auto round2 = run_vacuum_round(in);
    CHECK(round2.has_value());
    CHECK(in.status_of(501).kind == TxStatus::Kind::kUnknown);
    CHECK(in.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// The batch-side wiring of the deferral, behaviourally: a
// commit phase-1 loser's applied update sits on a hot key,
// later updates push its record into spill batches, and
// scheduler rounds run over the chain — a snapshot pinned
// just after the failure keeps resolving the key to the seed
// value (its walk streams the batches, the loser's record
// among them), and once the snapshot closes, the rounds that
// release the batches leave every read correct.
// ------------------------------------------------------------------
void phase1_failure_record_in_released_batch() {
    const std::string base = scratch_path("phase1batch");
    cleanup(base);
    const std::string conf = base + ".test.conf";
    const std::string log_path = base + ".log";
    write_text_file(conf,
                    "memory.transaction_limit_bytes = 1000000\n"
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
        // Garbage committed before any snapshot, so productive
        // rounds have work even while a snapshot is pinned.
        for (int i = 0; i < 50; ++i) {
            commit_put(d, "junk",
                       bytes_of("junk-" + std::to_string(i)));
        }
        commit_put(d, "hot", bytes_of("seed-v0."));

        // The failing transaction (the commit_phase1 test's
        // construction): its "hot" update is memory-staged
        // and applied at call time; the oversized value
        // spill-stages and defers to commit phase 1, whose
        // read-back of the damaged spill file fails — the
        // abort that publishes without undo.
        const auto big = pattern(2'000'000, 7);
        {
            auto tx = d.begin();
            CHECK(tx.has_value());
            if (!tx) return;
            CHECK(tx.value().put("hot", bytes_of("planted!"))
                      .has_value());
            CHECK(tx.value().put("big", big).has_value());
            std::string spill;
            const std::filesystem::path dir =
                std::filesystem::path(base).parent_path();
            const std::string prefix =
                std::filesystem::path(base).filename().string() +
                ".spill.";
            for (const auto& entry :
                 std::filesystem::directory_iterator(dir)) {
                const std::string name =
                    entry.path().filename().string();
                if (name.starts_with(prefix)) {
                    spill = entry.path().string();
                }
            }
            CHECK(!spill.empty());
            if (!spill.empty()) {
                CHECK(::truncate(spill.c_str(), 0) == 0);
            }
            auto committed = tx.value().commit();
            CHECK(!committed.has_value());
            if (!committed) {
                CHECK(committed.error().error == Error::Io);
            }
        }
        // The status entry alone keeps the loser's version
        // invisible.
        auto seed = committed_get(d, "hot");
        CHECK(seed && as_string(*seed) == "seed-v0.");

        // A snapshot pinned now: its walk of "hot" streams
        // every later version, the loser's record among them,
        // down to the seed.
        auto pinned = d.begin();
        CHECK(pinned.has_value());
        if (!pinned) return;
        // 300 further updates push the loser's record into
        // spill batches.
        for (int i = 1; i <= 300; ++i) {
            std::string v = "v" + std::to_string(i);
            v.resize(8, '.');
            commit_put(d, "hot", bytes_of(v));
        }
        // Rounds run while the snapshot is pinned: the start
        // lines are the witness (a round under the pin may
        // legitimately find nothing to collect — the hot
        // chain's versions are all protected by the horizon,
        // and the junk garbage seeded before the pin may
        // already be drained — so a productive-round witness
        // would race the drain).
        const std::size_t starts = vacuum_start_lines(log_path);
        for (int i = 50; i < 55; ++i) {
            commit_put(d, "junk",
                       bytes_of("junk-" + std::to_string(i)));
        }
        CHECK(wait_until(
            [&] { return vacuum_start_lines(log_path) >= starts + 2; },
            90000));
        std::size_t lines = productive_vacuum_lines(log_path);
        // After rounds ran over the chain, the pinned walk
        // still resolves to the seed — never to the loser's
        // planted value.
        auto seen = pinned.value().get("hot");
        CHECK(seen.has_value());
        if (seen) CHECK(as_string(*seen) == "seed-v0.");
        CHECK(pinned.value().commit().has_value());

        // With the snapshot gone, the batches holding the
        // loser's record become releasable; the rounds that
        // release them leave every read correct.
        for (int i = 55; i < 60; ++i) {
            commit_put(d, "junk",
                       bytes_of("junk-" + std::to_string(i)));
        }
        CHECK(wait_until(
            [&] { return productive_vacuum_lines(log_path) > lines; },
            90000));
        auto latest = committed_get(d, "hot");
        CHECK(latest && as_string(*latest) == "v300....");
        CHECK(committed_not_found(d, "big"));
        CHECK(d.shutdown().has_value());
    }
    {
        // After a restart the loser is undone by recovery; the
        // end state is the same.
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        auto latest = committed_get(db.value(), "hot");
        CHECK(latest && as_string(*latest) == "v300....");
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

}  // namespace

int main() {
    registration_and_idle_round();
    version_collection();
    hot_key_relief();
    horizon_protection();
    delete_collection_and_key_chain();
    chain_freeing_order();
    empty_leaf_unlink_and_quarantine();
    bounded_round();
    crash_mid_vacuum();
    chain_garbage_figures();
    chain_garbage_trigger();
    aggregate_ranking();
    commit_phase1_failure_stays_invisible();
    status_outcome_drop_rule();
    aborted_drop_deferred_by_released_batch();
    phase1_failure_record_in_released_batch();
    start_line_names_trigger();
    if (failures == 0) {
        std::printf("vacuum_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "vacuum_test: %d failures\n", failures);
    return 1;
}
