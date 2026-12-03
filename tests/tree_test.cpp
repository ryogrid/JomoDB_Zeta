// Phase 2 tests: B-link tree operations (03-b-link-tree.md).
// Scripted cases (CRUD, splits, root installation, multi-level
// growth, scans, boundary sizes), a tree invariant checker
// (I1-I4 + uniform leaf depth + right-link chains), and a
// randomized model test against std::map with a tiny buffer pool.
// Plain main() + checks, std only.

#include <algorithm>
#include <cstdio>
#include <map>
#include <optional>
#include <random>
#include <string>
#include <utility>
#include <vector>

#include <unistd.h>

#include "core/db_inner.hpp"
#include "tree/tree.hpp"
#include "tree_checker.hpp"
#include "test_cleanup.hpp"
#include "tree/page_change_sink.hpp"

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
using jomodb_test::InvariantChecker;
using jomodb_test::fetch_copy;

using Model = std::map<std::string, std::vector<std::byte>>;

std::string scratch_path(const char* name) {
    return "/tmp/jomodb-tree-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    jomodb_test::remove_db_files(base);
}

std::vector<std::byte> bytes_of(const std::string& s) {
    std::vector<std::byte> v(s.size());
    for (std::size_t i = 0; i < s.size(); ++i) {
        v[i] = static_cast<std::byte>(s[i]);
    }
    return v;
}

std::vector<std::byte> pattern_value(std::size_t n, unsigned seed) {
    std::vector<std::byte> v(n);
    for (std::size_t i = 0; i < n; ++i) {
        v[i] = static_cast<std::byte>((i * 31 + seed * 17) & 0xFF);
    }
    return v;
}

struct Fixture {
    std::string path;
    std::shared_ptr<DbInner> inner;

    static Fixture create(const char* name, std::size_t frames) {
        Fixture f;
        f.path = scratch_path(name);
        cleanup(f.path);
        auto r = DbInner::create(f.path, Options{.frame_count = frames});
        CHECK(r.has_value());
        if (r) f.inner = std::move(r).value();
        return f;
    }
    void reopen(std::size_t frames) {
        CHECK(inner->shutdown().has_value());
        inner.reset();
        auto r = DbInner::open_existing(path, Options{.frame_count = frames});
        CHECK(r.has_value());
        if (r) inner = std::move(r).value();
    }
    void dispose() {
        if (inner) {
            CHECK(inner->shutdown().has_value());
            inner.reset();
        }
        cleanup(path);
    }
};


// A no-WAL PageChangeSink for this suite: the tree's structural
// behaviour is what is under test, not logging, so the sink just
// stamps each modified page with the next value of a counter and
// marks it dirty — the shape of the transaction layer's sink
// minus the log appends.
class StampSink final : public PageChangeSink {
  public:
    std::expected<void, ErrorState> data_page_changed(
        PageGuard& guard, const PageImage&) override {
        return stamp(guard);
    }
    std::expected<void, ErrorState> structural_page_changed(
        PageGuard& guard, const PageImage&) override {
        return stamp(guard);
    }
    std::expected<void, ErrorState> page_created(PageGuard& guard) override {
        return stamp(guard);
    }

  private:
    std::expected<void, ErrorState> stamp(PageGuard& guard) {
        TreePage(guard.bytes()).set_page_lsn(++counter_);
        guard.mark_dirty();
        return {};
    }
    Lsn counter_ = 0;
};

void check_tree(DbInner& inner, const char* where) {
    InvariantChecker checker(inner);
    if (!checker.run()) {
        std::fprintf(stderr, "FAIL invariant checker at %s: %s\n", where,
                     checker.why.c_str());
        ++failures;
    }
}

// ------------------------------------------------------------------
// Model comparison helpers
// ------------------------------------------------------------------

void check_get(Tree& tree, const Model& model, const std::string& key) {
    auto it = model.find(key);
    auto got = tree.get_latest(key);
    if (it == model.end()) {
        CHECK(!got.has_value());
        if (got) return;
        CHECK(got.error().error == Error::NotFound);
    } else {
        CHECK(got.has_value());
        if (got) CHECK(got.value() == it->second);
    }
}

void check_scan(Tree& tree, const Model& model, const std::string& start,
                const std::string& end) {
    auto got = tree.scan_latest(start, end);
    CHECK(got.has_value());
    if (!got) return;
    std::vector<Tree::Entry> expected;
    auto it = start.empty() ? model.begin() : model.lower_bound(start);
    for (; it != model.end(); ++it) {
        if (!end.empty() && it->first >= end) break;
        expected.push_back(Tree::Entry{it->first, it->second});
    }
    CHECK(got.value().size() == expected.size());
    if (got.value().size() != expected.size()) return;
    for (std::size_t i = 0; i < expected.size(); ++i) {
        CHECK(got.value()[i].key == expected[i].key);
        CHECK(got.value()[i].value == expected[i].value);
    }
}

void check_full(Tree& tree, const Model& model) {
    check_scan(tree, model, "", "");
}

// ------------------------------------------------------------------
// Scripted tests
// ------------------------------------------------------------------

void single_leaf_crud_and_validation() {
    Fixture f = Fixture::create("crud", 16);
    Tree tree(*f.inner);
    StampSink sink;
    Model model;

    check_get(tree, model, "a");
    auto missing_erase = tree.erase("a", /*self=*/1, sink);
    CHECK(!missing_erase.has_value());
    CHECK(missing_erase.error().error == Error::NotFound);

    CHECK(tree.put("a", bytes_of("1"), /*self=*/1, sink).has_value());
    model["a"] = bytes_of("1");
    CHECK(tree.put("b", bytes_of(""), /*self=*/1, sink).has_value());  // empty value
    model["b"] = {};
    check_get(tree, model, "a");
    check_get(tree, model, "b");

    CHECK(tree.put("a", bytes_of("22"), /*self=*/1, sink).has_value());  // overwrite
    model["a"] = bytes_of("22");
    check_get(tree, model, "a");

    CHECK(tree.erase("a", /*self=*/1, sink).has_value());
    model.erase("a");
    check_get(tree, model, "a");
    auto again = tree.erase("a", /*self=*/1, sink);
    CHECK(!again.has_value());
    CHECK(again.error().error == Error::NotFound);

    // Validation (07): the empty key is the one argument error
    // left at this layer. What used to be format limits are
    // ordinary data since design-mvcc/06: a 1,025-byte key
    // (stored through a key chain), a value past the old
    // absolute in-page maximum (a value chain), and a key that
    // is not valid UTF-8 (keys are arbitrary byte strings, 06
    // section 9) all store and read back.
    auto empty_key = tree.put("", bytes_of("v"), /*self=*/1, sink);
    CHECK(!empty_key.has_value());
    CHECK(empty_key.error().error == Error::InvalidArgument);
    auto empty_get = tree.get_latest("");
    CHECK(!empty_get.has_value());
    CHECK(empty_get.error().error == Error::InvalidArgument);
    const std::string big_key(1025, 'k');
    CHECK(tree.put(big_key, bytes_of("v"), /*self=*/1, sink).has_value());
    model[big_key] = bytes_of("v");
    const std::string bad_utf8("\xff\xfe", 2);
    CHECK(tree.put(bad_utf8, bytes_of("v"), /*self=*/1, sink).has_value());
    model[bad_utf8] = bytes_of("v");
    const auto big_value = pattern_value(4026, 1);
    CHECK(tree.put("ok", big_value, /*self=*/1, sink).has_value());
    model["ok"] = big_value;
    auto bad_scan = tree.scan_latest("", bad_utf8);
    CHECK(bad_scan.has_value());

    check_full(tree, model);
    check_tree(*f.inner, "crud");
    f.dispose();
}

void leaf_split_and_root_install() {
    Fixture f = Fixture::create("split", 8);
    Tree tree(*f.inner);
    StampSink sink;
    Model model;
    char buf[16];
    for (int i = 0; i < 200; ++i) {
        std::snprintf(buf, sizeof(buf), "k%03d", i);
        auto v = pattern_value(64, static_cast<unsigned>(i));
        CHECK(tree.put(buf, v, /*self=*/1, sink).has_value());
        model[buf] = v;
    }
    // The root must have been replaced by an internal node.
    CHECK(f.inner->root_page_id() != 2);
    PageImage img;
    CHECK(fetch_copy(*f.inner, f.inner->root_page_id(), img));
    CHECK(TreePage(img).type() == PageType::kInternal);
    CHECK(TreePage(img).level() == 1);

    check_tree(*f.inner, "split");
    check_full(tree, model);
    for (int i = 0; i < 200; i += 7) {
        std::snprintf(buf, sizeof(buf), "k%03d", i);
        check_get(tree, model, buf);
    }
    // Range scans across leaf boundaries.
    check_scan(tree, model, "k050", "k060");
    check_scan(tree, model, "k199", "");
    check_scan(tree, model, "", "k003");
    check_scan(tree, model, "k060", "k060");  // empty range
    check_scan(tree, model, "k070", "k060");  // start > end
    f.dispose();
}

void three_level_growth() {
    Fixture f = Fixture::create("height", 8);
    Tree tree(*f.inner);
    StampSink sink;
    Model model;
    char buf[16];
    for (int i = 0; i < 5000; ++i) {
        std::snprintf(buf, sizeof(buf), "n%05d", i);
        auto v = pattern_value(200, static_cast<unsigned>(i));
        CHECK(tree.put(buf, v, /*self=*/1, sink).has_value());
        model[buf] = v;
    }
    PageImage img;
    CHECK(fetch_copy(*f.inner, f.inner->root_page_id(), img));
    CHECK(TreePage(img).level() == 2);  // height 3
    check_tree(*f.inner, "height");
    check_full(tree, model);
    for (int i = 0; i < 5000; i += 97) {
        std::snprintf(buf, sizeof(buf), "n%05d", i);
        check_get(tree, model, buf);
    }
    f.dispose();

    // Random insertion order into a fresh tree.
    Fixture g = Fixture::create("height-rand", 8);
    Tree tree2(*g.inner);
    Model model2;
    std::vector<int> order(4000);
    for (int i = 0; i < 4000; ++i) order[i] = i;
    std::mt19937 rng(42);
    std::shuffle(order.begin(), order.end(), rng);
    for (int idx : order) {
        std::snprintf(buf, sizeof(buf), "s%05d", idx);
        auto v = pattern_value(300, static_cast<unsigned>(idx));
        CHECK(tree2.put(buf, v, /*self=*/1, sink).has_value());
        model2[buf] = v;
    }
    CHECK(fetch_copy(*g.inner, g.inner->root_page_id(), img));
    CHECK(TreePage(img).level() == 2);
    check_tree(*g.inner, "height-rand");
    check_full(tree2, model2);
    g.dispose();
}

void erase_empties_leaf_no_merge() {
    Fixture f = Fixture::create("erase", 8);
    Tree tree(*f.inner);
    StampSink sink;
    Model model;
    char buf[16];
    for (int i = 0; i < 60; ++i) {
        std::snprintf(buf, sizeof(buf), "a%02d", i);
        auto v = pattern_value(300, static_cast<unsigned>(i));
        CHECK(tree.put(buf, v, /*self=*/1, sink).has_value());
        model[buf] = v;
    }
    // Erase a contiguous run long enough to fully delete at
    // least one whole leaf (a leaf here holds ~11 entries).
    for (int i = 10; i < 50; ++i) {
        std::snprintf(buf, sizeof(buf), "a%02d", i);
        CHECK(tree.erase(buf, /*self=*/1, sink).has_value());
        model.erase(buf);
    }
    check_tree(*f.inner, "erase");
    check_full(tree, model);
    check_get(tree, model, "a25");  // inside the erased run
    check_get(tree, model, "a05");  // neighbours survive
    check_get(tree, model, "a55");

    // Walk the leaf level and confirm a fully-deleted leaf is
    // still linked: deletes mark versions (the cells stay), and
    // leaves are never merged away.
    PageId id = f.inner->root_page_id();
    for (;;) {
        PageImage img;
        CHECK(fetch_copy(*f.inner, id, img));
        TreePage page(img);
        if (page.type() == PageType::kLeaf) break;
        id = page.internal_cell(0).child;
    }
    int dead_leaves = 0;
    while (id != kNoPage) {
        PageImage img;
        CHECK(fetch_copy(*f.inner, id, img));
        TreePage page(img);
        bool all_dead = page.cell_count() > 0;
        for (std::size_t i = 0; i < page.cell_count(); ++i) {
            if (page.leaf_cell(i).deleter == 0) all_dead = false;
        }
        if (all_dead) ++dead_leaves;
        id = page.right_link();
    }
    CHECK(dead_leaves >= 1);
    f.dispose();
}

void boundary_sizes() {
    Fixture f = Fixture::create("bounds", 8);
    Tree tree(*f.inner);
    StampSink sink;
    Model model;

    const std::string key1024(1024, 'K');
    const auto v1934 = pattern_value(1934, 3);
    CHECK(tree.put(key1024, v1934, /*self=*/1, sink).has_value());  // guaranteed limit
    model[key1024] = v1934;

    const auto v3973 = pattern_value(3973, 4);
    CHECK(tree.put("x", v3973, /*self=*/1, sink).has_value());  // in-page max, HK = 0
    model["x"] = v3973;

    const std::string key1024b(1024, 'L');
    const auto v1935 = pattern_value(1935, 5);
    CHECK(tree.put(key1024b, v1935, /*self=*/1, sink).has_value());  // chained, fits anywhere
    model[key1024b] = v1935;

    // One byte past the absolute in-page maximum (4096 - 64
    // - 2 - 56 - 1 = 3973 with the 56-byte fixed part): an
    // ordinary chained value since design-mvcc/06.
    const auto v3974 = pattern_value(3974, 6);
    CHECK(tree.put("y", v3974, /*self=*/1, sink).has_value());
    model["y"] = v3974;

    // Force many splits around the boundary entries.
    char buf[16];
    for (int i = 0; i < 300; ++i) {
        std::snprintf(buf, sizeof(buf), "m%03d", i);
        auto v = pattern_value(100, static_cast<unsigned>(i));
        CHECK(tree.put(buf, v, /*self=*/1, sink).has_value());
        model[buf] = v;
    }
    check_tree(*f.inner, "bounds");
    check_full(tree, model);
    check_get(tree, model, "x");
    check_get(tree, model, key1024);
    f.dispose();

    // Overwrite that only fits by splitting the (root) leaf.
    Fixture g = Fixture::create("bounds2", 8);
    Tree tree2(*g.inner);
    Model model2;
    for (int i = 0; i < 15; ++i) {
        std::snprintf(buf, sizeof(buf), "o%02d", i);
        auto v = pattern_value(200, static_cast<unsigned>(i));
        CHECK(tree2.put(buf, v, /*self=*/1, sink).has_value());
        model2[buf] = v;
    }
    CHECK(g.inner->root_page_id() == 2);  // still a single leaf
    // A maximum INLINE value (1,024 bytes): a larger one would
    // be chained and the cell would not grow at all.
    const auto big = pattern_value(1024, 9);
    CHECK(tree2.put("o00", big, /*self=*/1, sink).has_value());
    model2["o00"] = big;
    CHECK(g.inner->root_page_id() != 2);  // the overwrite split it
    check_tree(*g.inner, "bounds2");
    check_full(tree2, model2);
    g.dispose();
}

// ------------------------------------------------------------------
// Internal split with maximum-length keys: many 1,024-byte keys
// (each stored whole in its leaf cells) with small values fill
// leaves one or two at a time, so inserts keep splitting leaves
// and posting separators until the root itself splits and the
// tree reaches level 2. Separator derivation shortens every
// posted separator to a prefix of the boundary key
// (design-mvcc/06 section 4.3), so the internal pages stay
// small; the checker validates the relaxed separator invariant
// over the full keys.
// ------------------------------------------------------------------

std::string padded_key(char first, std::size_t len) {
    return std::string(1, first) + std::string(len - 1, 'x');
}

void internal_split_byte_boundary() {
    Fixture f = Fixture::create("ibound", 64);
    Tree tree(*f.inner);
    StampSink sink;
    Model model;
    for (int i = 0; i < 200; ++i) {
        const std::string k =
            padded_key(static_cast<char>('a' + (i % 26)), 1020) +
            std::to_string(1000 + i);  // 1,024 bytes in all
        const auto v = pattern_value(60, static_cast<unsigned>(i));
        CHECK(tree.put(k, v, /*self=*/1, sink).has_value());
        model[k] = v;
    }
    PageImage img;
    CHECK(fetch_copy(*f.inner, f.inner->root_page_id(), img));
    CHECK(TreePage(img).type() == PageType::kInternal);
    CHECK(TreePage(img).level() == 2);  // the splits raised the tree
    check_tree(*f.inner, "ibound");
    check_full(tree, model);
    f.dispose();
}

// ------------------------------------------------------------------
// Splits among chained keys: keys past the inline threshold
// store a 64-byte prefix per cell, so a leaf holds dozens of
// long keys; splits derive separators from the full keys
// (design-mvcc/06 section 4.3) — here adjacent keys share more
// than 64 bytes of prefix, so the derived separators are
// themselves long and chained. The checker validates the
// relaxed invariant over the materialised strings, and the
// model check reads every key back through its chain.
// ------------------------------------------------------------------

void leaf_split_chain_fallback() {
    Fixture f = Fixture::create("chain", 16);
    Tree tree(*f.inner);
    StampSink sink;
    Model model;
    // 60 keys of 2,000 bytes sharing a 1,900-byte prefix: the
    // distinguishing suffix sits far past the stored prefix, so
    // every separator derivation walks both key chains.
    const std::string prefix(1900, 'p');
    for (int i = 0; i < 60; ++i) {
        const std::string k = prefix + std::to_string(1000 + i) +
                              std::string(96, 'q');
        const auto v = pattern_value(50, static_cast<unsigned>(i));
        CHECK(tree.put(k, v, /*self=*/1, sink).has_value());
        model[k] = v;
    }
    check_tree(*f.inner, "chain");
    check_full(tree, model);
    f.dispose();
}

// ------------------------------------------------------------------
// Huge values are chained, not rejected: a value far past the
// old in-page maximum stores through a value chain and reads
// back whole (design-mvcc/06 sections 3.1 and 5.5). The old
// "no split can place it" rejection is gone with the
// per-operation limit — placement only ever moves the cell's
// 56-byte fixed part, however long the chain behind it is.
// ------------------------------------------------------------------

void split_value_too_large() {
    Fixture f = Fixture::create("toolarge", 16);
    Tree tree(*f.inner);
    StampSink sink;
    Model model;
    for (int i = 0; i < 30; ++i) {
        const std::string k =
            "a" + std::to_string(1000 + i) + std::string(27, 'x');
        const auto v = pattern_value(30, static_cast<unsigned>(i));
        CHECK(tree.put(k, v, /*self=*/1, sink).has_value());
        model[k] = v;
    }
    const auto vn = bytes_of("");
    CHECK(tree.put("n", vn, /*self=*/1, sink).has_value());
    model["n"] = vn;
    const auto big = pattern_value(200'000, 7);
    CHECK(tree.put("m", big, /*self=*/1, sink).has_value());
    model["m"] = big;
    check_tree(*f.inner, "toolarge");
    check_full(tree, model);
    f.dispose();
}

// ------------------------------------------------------------------
// A chain outgrows its leaf segment: the spill of
// design-mvcc/01 section 3.4 takes over. A version created
// with a 100-byte value under a 1,024-byte key occupies
// 56 + 1024 + 100 = 1,180 bytes while newest and 56 + 1024 =
// 1,080 once a newer version converts it (design-mvcc/06
// section 3.4), so a second version already pushes the group
// past the 1,536-byte spill budget: each put spills the
// previous marked version into its own batch, the in-leaf
// segment never holds more than the head, and no put ever
// fails for chain size — the bound this test used to assert
// (Error::BufferFull) is gone.
// ------------------------------------------------------------------

void chain_spills_instead_of_failing() {
    Fixture f = Fixture::create("chainbig", 16);
    Tree tree(*f.inner);
    StampSink sink;
    Model model;
    const std::string key(1024, 'K');
    const auto v = pattern_value(100, 21);
    CHECK(tree.put(key, v, /*self=*/1, sink).has_value());
    CHECK(tree.erase(key, /*self=*/1, sink).has_value());
    CHECK(tree.put(key, v, /*self=*/1, sink).has_value());
    CHECK(tree.erase(key, /*self=*/1, sink).has_value());
    CHECK(tree.put(key, v, /*self=*/1, sink).has_value());
    CHECK(tree.erase(key, /*self=*/1, sink).has_value());
    // The chain now holds three marked versions: the head in
    // the leaf, the two older ones in spill batches behind it.
    std::size_t chain_n = 0;
    PageId tail_link = 0;
    auto vc = tree.visit_chain(
        key, [&](const std::vector<Tree::VersionInfo>& ch) {
            chain_n = ch.size();
            if (!ch.empty()) tail_link = ch.back().version_chain_head;
        });
    CHECK(vc.has_value());
    CHECK(chain_n == 1);       // only the head stays in the leaf
    CHECK(tail_link != 0);     // the rest spilled into batches
    // A fourth version is placed without error, and the
    // latest-state view follows it.
    const auto v4 = pattern_value(100, 23);
    CHECK(tree.put(key, v4, /*self=*/1, sink).has_value());
    model[key] = v4;
    auto got = tree.get_latest(key);
    CHECK(got.has_value());
    if (got) CHECK(got.value() == v4);
    check_full(tree, model);
    check_tree(*f.inner, "chainbig");
    f.dispose();
}

// ------------------------------------------------------------------
// Randomized model test
// ------------------------------------------------------------------

std::string random_key(std::mt19937_64& rng) {
    static const char* fragments[] = {"a",  "b",  "c",  "d",  "e",  "k",
                                      "x",  "0",  "1",  "aa", "ab", "zz",
                                      "key", "-", "_",  "é",  "あ", "𝄞"};
    if (rng() % 100 < 3) {
        // Long key near the 1,024-byte cap.
        return std::string(900 + rng() % 125, 'q');
    }
    std::string key;
    const int parts = 1 + static_cast<int>(rng() % 5);
    for (int i = 0; i < parts; ++i) {
        key += fragments[rng() % 18];
    }
    return key;
}

std::vector<std::byte> random_value(std::mt19937_64& rng) {
    const unsigned roll = static_cast<unsigned>(rng() % 100);
    std::size_t n;
    if (roll < 70) {
        n = rng() % 65;
    } else if (roll < 90) {
        n = 65 + rng() % 536;
    } else if (roll < 97) {
        n = 601 + rng() % 1334;
    } else {
        n = 1934;  // exactly the guaranteed limit
    }
    return pattern_value(n, static_cast<unsigned>(rng() % 251));
}

void random_model_test(std::uint64_t seed) {
    Fixture f = Fixture::create("random", 4);  // tiny pool: evictions
    Tree tree(*f.inner);
    StampSink sink;
    Model model;
    std::mt19937_64 rng(seed);

    constexpr int kOps = 4000;
    for (int op = 0; op < kOps; ++op) {
        const unsigned roll = static_cast<unsigned>(rng() % 100);
        if (roll < 45) {
            const std::string key = random_key(rng);
            auto value = random_value(rng);
            // A put can no longer fail for chain size (the
            // spill of design-mvcc/01 section 3.4 moves old
            // versions out of the leaf), so every put here must
            // succeed regardless; the cap below just keeps the
            // random workload's chains short enough that the
            // in-leaf accounting this loop tracks stays the
            // whole story.
            std::size_t chain_bytes = 0;
            auto vc = tree.visit_chain(
                key, [&](const std::vector<Tree::VersionInfo>& ch) {
                    for (const auto& v : ch) {
                        chain_bytes += kLeafCellOverhead +
                                       key.size() + v.value.size();
                    }
                });
            CHECK(vc.has_value());
            if (chain_bytes + kLeafCellOverhead + key.size() +
                    value.size() >
                3500) {
                value = pattern_value(32, 7);
            }
            auto r = tree.put(key, value, /*self=*/1, sink);
            CHECK(r.has_value());
            if (r) model[key] = value;
        } else if (roll < 65) {
            check_get(tree, model, random_key(rng));
        } else if (roll < 80) {
            const std::string key = random_key(rng);
            auto r = tree.erase(key, /*self=*/1, sink);
            const bool existed = model.erase(key) > 0;
            CHECK(r.has_value() == existed);
            if (!r) CHECK(r.error().error == Error::NotFound);
        } else {
            std::string start = (rng() % 4 == 0) ? "" : random_key(rng);
            std::string end = (rng() % 4 == 0) ? "" : random_key(rng);
            check_scan(tree, model, start, end);
        }
        if (op % 200 == 199) {
            check_full(tree, model);
            check_tree(*f.inner, "random batch");
        }
    }
    check_full(tree, model);
    check_tree(*f.inner, "random final");

    // Close, reopen with the same tiny pool, and compare again.
    f.reopen(4);
    Tree tree2(*f.inner);
    check_full(tree2, model);
    check_tree(*f.inner, "random reopened");
    f.dispose();
}

}  // namespace

int main() {
    single_leaf_crud_and_validation();
    leaf_split_and_root_install();
    three_level_growth();
    erase_empties_leaf_no_merge();
    boundary_sizes();
    internal_split_byte_boundary();
    leaf_split_chain_fallback();
    split_value_too_large();
    chain_spills_instead_of_failing();
    for (std::uint64_t seed : {1, 7, 12345}) {
        random_model_test(seed);
    }

    if (failures != 0) {
        std::fprintf(stderr, "tree_test: %d check(s) failed\n", failures);
        return 1;
    }
    std::puts("tree_test: all checks passed");
    return 0;
}
