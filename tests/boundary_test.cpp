// Phase 6 tests: boundary conditions at the public API level
// (09 Phase 6). The internal layers have their own boundary
// coverage (tree_test's boundary_sizes and three_level_growth
// work on the raw Tree); what is pinned here is the contract a
// library user observes, with persistence across shutdown/reopen:
// the size limits of 02 section 5 (maximum key, the guaranteed
// value size, and per-operation values up to the absolute
// ceiling), the empty value, a single-entry database, multi-level
// growth driven entirely through transactions, and scan edge
// cases. Plain main() + checks, in the style of the other suites.

#include <cstdio>
#include <cstring>
#include <map>
#include <optional>
#include <string>
#include <vector>

#include <unistd.h>

#include "jomodb/jomodb.hpp"
#include "storage/page.hpp"  // kAbsoluteMaxValueSize (02 section 5)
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
    return "/tmp/jomodb-boundary-test-" +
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

// A value of `size` bytes whose content depends on position and
// seed, so a shifted or truncated round-trip cannot pass.
std::vector<std::byte> pattern_value(std::size_t size, unsigned seed) {
    std::vector<std::byte> value(size);
    for (std::size_t i = 0; i < size; ++i) {
        value[i] = static_cast<std::byte>(
            (seed * 131u + static_cast<unsigned>(i) * 7u +
             (static_cast<unsigned>(i) >> 3)) & 0xFFu);
    }
    return value;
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

void commit_put(Db& db, const std::string& key,
                std::span<const std::byte> value) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return;
    CHECK(tx.value().put(key, value).has_value());
    CHECK(tx.value().commit().has_value());
}

std::optional<std::vector<std::byte>> committed_get(
    Db& db, const std::string& key) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return std::nullopt;
    auto value = tx.value().get(key);
    std::optional<std::vector<std::byte>> out;
    if (value) {
        out = value.value();
    } else {
        CHECK(value.error().error == Error::NotFound);
    }
    CHECK(tx.value().commit().has_value());
    return out;
}

std::map<std::string, std::vector<std::byte>> scan_all(Db& db) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    std::map<std::string, std::vector<std::byte>> out;
    if (!tx) return out;
    auto entries = tx.value().scan_range("", "");
    CHECK(entries.has_value());
    if (entries) {
        for (const auto& e : entries.value()) {
            out[e.key] = e.value;
        }
    }
    CHECK(tx.value().commit().has_value());
    return out;
}

// ----------------------------------------------------------------
// Maximum key (1,024 bytes) with a 1,934-byte value, including
// after the tree has split around it: the guarantee of 02
// section 5 holds for any key in any leaf. (1,934 was the
// guaranteed in-page value size under the 48-byte cell fixed
// part; the 56-byte fixed part of the current format puts the
// in-page figure at 1,926, and under design-mvcc/06's
// representation rules a value of either size is carried by
// an overflow chain, so the pair fits any leaf by
// construction. The byte counts are literals here: the public
// kMaxKeySize/kMaxValueSize constants are now the 10 GB
// configured-limit defaults of design-mvcc/06 section 1.1,
// not the format's inline capacities.)
// ----------------------------------------------------------------
void max_key_and_guaranteed_value() {
    Db db = open_fresh("maxkey");
    const std::string key_a(1024, 'K');
    const std::string key_b(1024, 'L');
    const auto value_a = pattern_value(1934, 1);
    const auto value_b = pattern_value(1934, 2);
    commit_put(db, key_a, value_a);
    // Force splits with ordinary keys, then place the second
    // max-size pair. The filler keys ("f...") all sort after both
    // max keys, so the leaf that receives key_b has a short filler
    // key (or nothing) as its high key: the worst case HK = 1,024
    // is NOT constructed here. The assertion still covers the
    // guarantee, because the per-operation limit 3982 - K - HK
    // shrinks as HK grows and reaches its minimum, exactly
    // 1,934, at the largest legal HK = K = 1,024 — a 1,934-byte
    // value is within the limit for every legal high-key length,
    // so placing it under a maximum key in an already-split tree
    // exercises the guarantee in a non-trivial leaf.
    char buf[32];
    for (int i = 0; i < 120; ++i) {
        std::snprintf(buf, sizeof(buf), "f%03d", i);
        commit_put(db, buf, pattern_value(64, static_cast<unsigned>(i)));
    }
    commit_put(db, key_b, value_b);
    CHECK(db.shutdown().has_value());

    Db db2 = reopen("maxkey");
    auto got_a = committed_get(db2, key_a);
    CHECK(got_a.has_value() && *got_a == value_a);
    auto got_b = committed_get(db2, key_b);
    CHECK(got_b.has_value() && *got_b == value_b);
    const auto all = scan_all(db2);
    CHECK(all.size() == 122);
    CHECK(db2.shutdown().has_value());
    cleanup(scratch_path("maxkey"));
}

// ----------------------------------------------------------------
// Values at and past the old per-operation ceiling (02 section
// 5): the two largest sizes that used to fit in a page still
// store and persist (the first blocks), and the sizes the
// ceiling used to reject are ordinary chained values since
// overflow storage landed (design-mvcc/06) — the third block
// pins that acceptance.
// ----------------------------------------------------------------
void per_operation_ceiling() {
    {
        Db db = open_fresh("ceil1");
        const auto value = pattern_value(kAbsoluteMaxValueSize, 3);
        commit_put(db, "x", value);
        CHECK(db.shutdown().has_value());
        Db db2 = reopen("ceil1");
        auto got = committed_get(db2, "x");
        CHECK(got.has_value() && *got == value);
        CHECK(db2.shutdown().has_value());
        cleanup(scratch_path("ceil1"));
    }
    {
        Db db = open_fresh("ceil2");
        const std::string key(1024, 'K');
        const auto value = pattern_value(2958, 4);
        commit_put(db, key, value);
        CHECK(db.shutdown().has_value());
        Db db2 = reopen("ceil2");
        auto got = committed_get(db2, key);
        CHECK(got.has_value() && *got == value);
        CHECK(db2.shutdown().has_value());
        cleanup(scratch_path("ceil2"));
    }
    {
        // The sizes the per-operation ceiling used to reject
        // are ordinary chained values now (design-mvcc/06): a
        // 2,959-byte value under a maximum key, and a value one
        // byte past the old absolute in-page maximum, both
        // store, commit, and read back after a restart.
        Db db = open_fresh("ceil3");
        const std::string key(1024, 'K');
        const auto v2959 = pattern_value(2959, 5);
        commit_put(db, key, v2959);
        const auto vbig = pattern_value(kAbsoluteMaxValueSize + 1, 6);
        commit_put(db, "x", vbig);
        CHECK(db.shutdown().has_value());
        Db db2 = reopen("ceil3");
        auto got_key = committed_get(db2, key);
        CHECK(got_key.has_value() && *got_key == v2959);
        auto got_x = committed_get(db2, "x");
        CHECK(got_x.has_value() && *got_x == vbig);
        CHECK(db2.shutdown().has_value());
        cleanup(scratch_path("ceil3"));
    }
}

// ----------------------------------------------------------------
// The empty value (02 section 5): a real value, distinct from
// NotFound, that persists, scans, and deletes like any other.
// ----------------------------------------------------------------
void empty_value_persists() {
    Db db = open_fresh("emptyval");
    commit_put(db, "e", std::span<const std::byte>{});
    commit_put(db, "f", bytes_of("x"));
    CHECK(db.shutdown().has_value());

    Db db2 = reopen("emptyval");
    auto got = committed_get(db2, "e");
    CHECK(got.has_value() && got->empty());
    const auto all = scan_all(db2);
    CHECK(all.size() == 2);
    CHECK(all.count("e") == 1 && all.at("e").empty());
    // Delete it; after another reopen it is NotFound, not empty.
    {
        auto tx = db2.begin();
        CHECK(tx.has_value());
        CHECK(tx.value().delete_("e").has_value());
        CHECK(tx.value().commit().has_value());
    }
    CHECK(db2.shutdown().has_value());
    Db db3 = reopen("emptyval");
    CHECK(committed_get(db3, "e") == std::nullopt);
    auto f = committed_get(db3, "f");
    CHECK(f.has_value() && string_of(*f) == "x");
    CHECK(db3.shutdown().has_value());
    cleanup(scratch_path("emptyval"));
}

// ----------------------------------------------------------------
// A single-entry database, and an empty one: scans of an empty
// database succeed with no entries; the one entry is visible to
// point and range reads; deleting it returns the database to
// empty, across reopens, and the database stays usable.
// ----------------------------------------------------------------
void single_entry_database() {
    Db db = open_fresh("single");
    CHECK(scan_all(db).empty());
    {
        auto tx = db.begin();
        CHECK(tx.has_value());
        auto entries = tx.value().scan_range("a", "z");
        CHECK(entries.has_value() && entries.value().empty());
        CHECK(tx.value().commit().has_value());
    }
    commit_put(db, "only", bytes_of("one"));
    CHECK(db.shutdown().has_value());

    Db db2 = reopen("single");
    const auto all = scan_all(db2);
    CHECK(all.size() == 1);
    CHECK(all.count("only") == 1 &&
          string_of(all.at("only")) == "one");
    {
        auto tx = db2.begin();
        CHECK(tx.has_value());
        // Ranges that just miss the entry on either side.
        auto before = tx.value().scan_range("", "only");
        CHECK(before.has_value() && before.value().empty());
        auto after = tx.value().scan_range("only", "");
        CHECK(after.has_value() && after.value().size() == 1);
        auto past = tx.value().scan_range("onlz", "");
        CHECK(past.has_value() && past.value().empty());
        CHECK(tx.value().delete_("only").has_value());
        CHECK(tx.value().commit().has_value());
    }
    CHECK(scan_all(db2).empty());
    CHECK(db2.shutdown().has_value());

    Db db3 = reopen("single");
    CHECK(committed_get(db3, "only") == std::nullopt);
    CHECK(scan_all(db3).empty());
    commit_put(db3, "again", bytes_of("two"));
    auto got = committed_get(db3, "again");
    CHECK(got.has_value() && string_of(*got) == "two");
    CHECK(db3.shutdown().has_value());
    cleanup(scratch_path("single"));
}

// ----------------------------------------------------------------
// Multi-level growth through the public API: 6,000 entries with
// 200-byte values in batched transactions — enough for a
// 3-level tree (the height itself is asserted at the Tree layer
// in tree_test) — verified by full scans and spot reads, before
// and after a reopen, plus a bounded range count.
// ----------------------------------------------------------------
void three_level_growth_via_api() {
    Db db = open_fresh("growth");
    constexpr int kCount = 6000;
    std::map<std::string, std::vector<std::byte>> model;
    char buf[32];
    for (int base = 0; base < kCount; base += 200) {
        auto tx = db.begin();
        CHECK(tx.has_value());
        if (!tx) return;
        for (int i = base; i < base + 200; ++i) {
            std::snprintf(buf, sizeof(buf), "k%05d", i);
            auto value = pattern_value(200, static_cast<unsigned>(i));
            CHECK(tx.value().put(buf, value).has_value());
            model[buf] = value;
        }
        CHECK(tx.value().commit().has_value());
    }
    CHECK(scan_all(db) == model);
    CHECK(db.shutdown().has_value());

    Db db2 = reopen("growth");
    CHECK(scan_all(db2) == model);
    for (int i = 0; i < kCount; i += 499) {
        std::snprintf(buf, sizeof(buf), "k%05d", i);
        auto got = committed_get(db2, buf);
        CHECK(got.has_value() && *got == model[buf]);
    }
    {
        auto tx = db2.begin();
        CHECK(tx.has_value());
        auto range = tx.value().scan_range("k01000", "k02000");
        CHECK(range.has_value() && range.value().size() == 1000);
        if (range && range.value().size() == 1000) {
            CHECK(range.value().front().key == "k01000");
            CHECK(range.value().back().key == "k01999");
        }
        CHECK(tx.value().commit().has_value());
    }
    CHECK(db2.shutdown().has_value());
    cleanup(scratch_path("growth"));
}

// ----------------------------------------------------------------
// Scan edge cases (07 section 2, decision D6): [start, end),
// empty end = unbounded, empty start = from the first key.
// ----------------------------------------------------------------
void scan_edge_cases() {
    Db db = open_fresh("scanedge");
    for (const char* key : {"a1", "a2", "b1", "b2", "c1"}) {
        commit_put(db, key, bytes_of(std::string("v-") + key));
    }
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return;
    auto scan = [&](std::string_view start, std::string_view end) {
        auto result = tx.value().scan_range(start, end);
        CHECK(result.has_value());
        std::vector<std::string> keys;
        if (result) {
            for (const auto& e : result.value()) keys.push_back(e.key);
        }
        return keys;
    };
    using V = std::vector<std::string>;
    CHECK(scan("", "") == V({"a1", "a2", "b1", "b2", "c1"}));
    CHECK(scan("a2", "a2").empty());        // start == end, at a key
    CHECK(scan("b1", "b1").empty());
    CHECK(scan("c1", "a1").empty());        // start > end
    CHECK(scan("", "a1").empty());          // end == first key
    CHECK(scan("", "a2") == V({"a1"}));     // end is exclusive
    CHECK(scan("a2", "") == V({"a2", "b1", "b2", "c1"}));
    CHECK(scan("c1", "") == V({"c1"}));     // start == last key
    CHECK(scan("c2", "").empty());          // start past the last key
    CHECK(scan("a", "a2") == V({"a1"}));    // start a prefix of a key
    CHECK(scan("a1x", "b1") == V({"a2"}));  // start between keys
    CHECK(scan("b", "b1").empty());         // end == key, start prefix
    CHECK(scan("0", "a1").empty());         // range before all keys
    CHECK(tx.value().commit().has_value());
    CHECK(db.shutdown().has_value());
    cleanup(scratch_path("scanedge"));
}

}  // namespace

int main() {
    max_key_and_guaranteed_value();
    per_operation_ceiling();
    empty_value_persists();
    single_entry_database();
    three_level_growth_via_api();
    scan_edge_cases();
    if (failures == 0) {
        std::printf("boundary_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "boundary_test: %d failure(s)\n", failures);
    return 1;
}
