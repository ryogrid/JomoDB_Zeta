// MVCC internals (design-mvcc/01): the version store's physical
// side, which the public-API suites can only observe through
// visibility outcomes. Two layers, following the other suites'
// patterns: version chains are inspected on disk through a
// DbInner reopened after shutdown (creator/deleter fields are
// page content and survive), and the in-memory status table
// plus the oldest-live-snapshot registry are exercised directly
// on a DbInner with synthetic transaction IDs. Plain main() +
// checks, in the style of the other suites.

#include <cstdio>
#include <string>
#include <vector>

#include <unistd.h>

#include "core/db_inner.hpp"
#include "core/tx_state.hpp"
#include "jomodb/jomodb.hpp"
#include "tree/tree.hpp"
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
    return "/tmp/jomodb-mvcc-test-" +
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

// The version chain of `key` in an opened DbInner, newest first
// (empty = no chain).
std::vector<Tree::VersionInfo> chain_of(DbInner& inner,
                                        const std::string& key) {
    Tree tree(inner);
    std::vector<Tree::VersionInfo> out;
    auto visited = tree.visit_chain(
        key, [&](const std::vector<Tree::VersionInfo>& chain) {
            out = chain;
        });
    CHECK(visited.has_value());
    return out;
}

// Runs `fn` against a DbInner opened on an existing (shut down)
// database file, for chain inspection.
template <typename F>
void inspect(const std::string& base, F&& fn) {
    auto inner = DbInner::open_existing(base, Options{});
    CHECK(inner.has_value());
    if (!inner) return;
    fn(*inner.value());
    CHECK(inner.value()->shutdown().has_value());
}

void commit_put(Db& db, const std::string& key, const std::string& val) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return;
    CHECK(tx.value().put(key, bytes_of(val)).has_value());
    CHECK(tx.value().commit().has_value());
}

// Chain growth: each committed overwrite adds exactly one
// version; an overwrite of the transaction's OWN live version
// rewrites it in place and the chain does not grow; a delete
// marks the head and adds nothing; a put after a committed
// delete adds one.
void chain_growth() {
    const std::string base = scratch_path("growth");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_put(db.value(), "k", "v0");
        commit_put(db.value(), "k", "v1");
        commit_put(db.value(), "k", "v2");
        // Own-version overwrite in place: two puts in one
        // transaction leave a single new version holding the
        // last value.
        auto tx = db.value().begin();
        CHECK(tx.has_value());
        CHECK(tx.value().put("k", bytes_of("w1")).has_value());
        CHECK(tx.value().put("k", bytes_of("w2")).has_value());
        CHECK(tx.value().commit().has_value());
        // Delete marks the head.
        auto del = db.value().begin();
        CHECK(del.has_value());
        CHECK(del.value().delete_("k").has_value());
        CHECK(del.value().commit().has_value());
        // Put after the committed delete inserts a new head.
        commit_put(db.value(), "k", "v3");
        CHECK(db.value().shutdown().has_value());
    }
    inspect(base, [](DbInner& inner) {
        const auto chain = chain_of(inner, "k");
        // v0, v1, v2, the in-place-overwritten w2, v3: five
        // versions, newest first. Only the newest (v3) holds its
        // value in its cell: every older version was converted
        // to a value chain when a newer version was inserted
        // over it (design-mvcc/06 section 3.4), so the older
        // values are read through their chains.
        auto value_of = [&inner](const Tree::VersionInfo& info) {
            if (info.value_chain_head == 0) return string_of(info.value);
            OverflowChains chains(inner);
            auto bytes = chains.read_chain(info.value_chain_head,
                                           info.value_length,
                                           kChainKindValue);
            CHECK(bytes.has_value());
            return bytes ? string_of(bytes.value()) : std::string{};
        };
        CHECK(chain.size() == 5);
        if (chain.size() == 5) {
            CHECK(value_of(chain[0]) == "v3");
            CHECK(value_of(chain[1]) == "w2");
            CHECK(value_of(chain[2]) == "v2");
            CHECK(value_of(chain[3]) == "v1");
            CHECK(value_of(chain[4]) == "v0");
            CHECK(chain[0].value_chain_head == 0);
            CHECK(chain[1].value_chain_head != 0 &&
                  chain[2].value_chain_head != 0 &&
                  chain[3].value_chain_head != 0 &&
                  chain[4].value_chain_head != 0);
            CHECK(chain[0].deleter == 0);
            CHECK(chain[1].deleter != 0);  // the delete's mark
            CHECK(chain[2].deleter == 0 && chain[3].deleter == 0 &&
                  chain[4].deleter == 0);
            // Every version names a distinct creator.
            for (std::size_t i = 0; i < chain.size(); ++i) {
                for (std::size_t j = i + 1; j < chain.size(); ++j) {
                    CHECK(chain[i].creator != chain[j].creator);
                }
            }
        }
    });
    cleanup(base);
}

// Abort: the aborted transaction's created versions are
// physically removed and its deleter marks cleared — the chain
// after the rollback is exactly the pre-transaction chain.
void abort_removes_versions() {
    const std::string base = scratch_path("abort");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_put(db.value(), "k", "v0");
        commit_put(db.value(), "k", "v1");
        CHECK(db.value().shutdown().has_value());
    }
    std::vector<Tree::VersionInfo> before;
    inspect(base, [&](DbInner& inner) { before = chain_of(inner, "k"); });
    CHECK(before.size() == 2);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        auto tx = db.value().begin();
        CHECK(tx.has_value());
        CHECK(tx.value().put("k", bytes_of("bad")).has_value());
        CHECK(tx.value().put("fresh", bytes_of("bad")).has_value());
        // The transaction's own head, marked: also undone.
        CHECK(tx.value().delete_("k").has_value());
        CHECK(tx.value().rollback().has_value());
        CHECK(db.value().shutdown().has_value());
    }
    inspect(base, [&](DbInner& inner) {
        const auto after = chain_of(inner, "k");
        CHECK(after.size() == before.size());
        if (after.size() == before.size()) {
            for (std::size_t i = 0; i < after.size(); ++i) {
                CHECK(after[i].creator == before[i].creator);
                CHECK(after[i].deleter == before[i].deleter);
                CHECK(after[i].value == before[i].value);
            }
        }
        CHECK(chain_of(inner, "fresh").empty());
    });
    cleanup(base);
}

// The status table (01 section 4.3), driven directly: unknown
// IDs read as committed-at-0; Begin registers active and
// returns the current sequence; publication allocates
// sequences in order from 1; abort publishes kAborted.
void status_table_outcomes() {
    const std::string base = scratch_path("status");
    cleanup(base);
    auto inner = DbInner::create(base, Options{});
    CHECK(inner.has_value());
    if (!inner) return;
    DbInner& db = *inner.value();
    CHECK(db.status_of(424242).kind == TxStatus::Kind::kUnknown);
    CHECK(db.commit_sequence() == 0);
    CHECK(db.begin_snapshot(101) == 0);
    CHECK(db.status_of(101).kind == TxStatus::Kind::kActive);
    CHECK(db.begin_snapshot(102) == 0);
    CHECK(db.publish_committed(101) == 1);
    const TxStatus s1 = db.status_of(101);
    CHECK(s1.kind == TxStatus::Kind::kCommitted &&
          s1.commit_sequence == 1);
    // A snapshot taken now starts from sequence 1.
    CHECK(db.begin_snapshot(103) == 1);
    CHECK(db.publish_committed(102) == 2);
    CHECK(db.commit_sequence() == 2);
    db.publish_aborted(103);
    CHECK(db.status_of(103).kind == TxStatus::Kind::kAborted);
    db.retire_tx_status(103);
    CHECK(db.status_of(103).kind == TxStatus::Kind::kUnknown);
    CHECK(db.shutdown().has_value());
    cleanup(base);
}

// The oldest-live-snapshot registry (01 section 7): while a
// transaction is registered active, the horizon is its
// snapshot; once it unregisters, the horizon is the current
// commit sequence. Phase 3's vacuum consumes exactly this.
void oldest_snapshot_registry() {
    const std::string base = scratch_path("horizon");
    cleanup(base);
    auto inner = DbInner::create(base, Options{});
    CHECK(inner.has_value());
    if (!inner) return;
    DbInner& db = *inner.value();
    db.begin_snapshot(201);
    CHECK(db.publish_committed(201) == 1);
    CHECK(db.oldest_active_snapshot() == 1);  // nobody active

    // A live transaction whose snapshot is 1, registered the
    // way Db::begin registers it.
    TxState reader;
    reader.db = &db;
    reader.id = 202;
    reader.snapshot = db.begin_snapshot(202);
    CHECK(reader.snapshot == 1);
    CHECK(db.try_register_tx(&reader));
    db.begin_snapshot(203);
    CHECK(db.publish_committed(203) == 2);
    db.begin_snapshot(204);
    CHECK(db.publish_committed(204) == 3);
    CHECK(db.commit_sequence() == 3);
    CHECK(db.oldest_active_snapshot() == 1);  // pinned by reader
    db.unregister_tx(&reader);
    CHECK(db.oldest_active_snapshot() == 3);  // released
    CHECK(db.shutdown().has_value());
    cleanup(base);
}

// No chain bound remains (design-mvcc/01 section 3.4): one
// hot key updated thousands of times commits every update —
// the oldest versions spill into overflow batches instead of
// failing the put — and reads stay correct on both sides of
// the spill boundary: a snapshot pinned early still reads
// its version (which now lives in a batch), and a fresh read
// sees the newest value.
void hot_key_updates_unbounded() {
    const std::string base = scratch_path("hotkey");
    cleanup(base);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    auto value_of = [](std::size_t i) {
        std::string v = "v" + std::to_string(i);
        v.resize(8, '.');
        return v;
    };
    auto put_committed = [&](std::size_t i) {
        auto tx = db.value().begin();
        CHECK(tx.has_value());
        if (!tx) return;
        CHECK(tx.value().put("hot", bytes_of(value_of(i))).has_value());
        CHECK(tx.value().commit().has_value());
    };
    for (std::size_t i = 0; i < 100; ++i) put_committed(i);
    // Pin a snapshot at version 99's commit, then keep writing
    // far past the spill budget (a version cell is ~69 bytes,
    // so the in-leaf segment spills every ~20 versions).
    auto pinned = db.value().begin();
    CHECK(pinned.has_value());
    if (!pinned) return;
    for (std::size_t i = 100; i < 3000; ++i) put_committed(i);
    // The pinned snapshot still reads version 99 — long since
    // spilled into a batch — and the newest read sees 2999.
    auto got = pinned.value().get("hot");
    CHECK(got.has_value());
    if (got) CHECK(string_of(got.value()) == value_of(99));
    CHECK(pinned.value().commit().has_value());
    auto reader = db.value().begin();
    CHECK(reader.has_value());
    if (reader) {
        auto latest = reader.value().get("hot");
        CHECK(latest.has_value());
        if (latest) CHECK(string_of(latest.value()) == value_of(2999));
        CHECK(reader.value().commit().has_value());
    }
    CHECK(db.value().shutdown().has_value());
    cleanup(base);
}

// Interposed delete (01 sections 2 and 5.1): a transaction
// whose snapshot predates the current head deletes the key —
// the delete is applied to the newest version standing, whose
// creator committed after the deleter's snapshot. The deleter's
// own reads must still see the key as absent: the walk's
// deleter-reject (deleter == reader) stops at that head and
// never falls back to the version the snapshot can see.
// (Regression: the walk once evaluated the creator test first
// and skipped the interposed head, returning the pre-snapshot
// value to the deleter's Get and ScanRange; found by
// fuzz_ops_test seed 3.)
void interposed_delete_hides_key() {
    const std::string base = scratch_path("interposed");
    cleanup(base);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    commit_put(db.value(), "K", "v0");
    auto reader = db.value().begin();  // snapshot: K = v0
    CHECK(reader.has_value());
    if (!reader) return;
    commit_put(db.value(), "K", "v1");  // new head, after snapshot
    CHECK(reader.value().delete_("K").has_value());
    auto got = reader.value().get("K");
    CHECK(!got && got.error().error == Error::NotFound);
    auto entries = reader.value().scan_range("", "");
    CHECK(entries.has_value());
    if (entries) {
        bool seen = false;
        for (const auto& e : entries.value()) seen |= e.key == "K";
        CHECK(!seen);
    }
    CHECK(reader.value().commit().has_value());
    // And the delete itself stands for later transactions.
    auto fresh = db.value().begin();
    CHECK(fresh.has_value());
    if (fresh) {
        auto got2 = fresh.value().get("K");
        CHECK(!got2 && got2.error().error == Error::NotFound);
        CHECK(fresh.value().commit().has_value());
    }
    CHECK(db.value().shutdown().has_value());
    cleanup(base);
}

}  // namespace

int main() {
    chain_growth();
    abort_removes_versions();
    status_table_outcomes();
    oldest_snapshot_registry();
    hot_key_updates_unbounded();
    interposed_delete_hides_key();
    if (failures == 0) {
        std::printf("mvcc_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "mvcc_test: %d failure(s)\n", failures);
    return 1;
}
