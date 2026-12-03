// Overflow storage tests (design-mvcc/06): the inline/chain
// thresholds for keys and values, long keys and values end to
// end (put/get/scan/delete/update), separator correctness
// after splits among long keys (the tree checker validates the
// relaxed invariant of 06 section 4.1), the version-conversion
// rule of section 3.4, chain freeing at the reclamation points
// of sections 5.3/5.4 (the crash-recovery path, whose marks
// live in the recovered session's registry), and the
// configured size limits of section 1.1. Plain main() +
// checks, in the style of the other suites.

#include <cstdio>
#include <cstring>
#include <filesystem>
#include <limits>
#include <optional>
#include <string>
#include <vector>

#include <unistd.h>

#include "core/db_inner.hpp"
#include "jomodb/jomodb.hpp"
#include "storage/page.hpp"
#include "test_cleanup.hpp"
#include "tree/tree.hpp"
#include "tx/version_store.hpp"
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

#define CHECK_ERR(result, err)                                          \
    do {                                                                \
        const auto& r_ = (result);                                      \
        if (!(!r_.has_value() && r_.error().error == (err))) {           \
            std::fprintf(stderr, "FAIL %s:%d: %s -> %s, want %s\n",     \
                         __FILE__, __LINE__, #result,                   \
                         r_.has_value() ? "<value>"                     \
                                        : to_string(r_.error().error),   \
                         to_string(err));                               \
            ++failures;                                                 \
        }                                                               \
    } while (0)

using namespace jomodb;

std::string scratch_path(const char* name) {
    return "/tmp/jomodb-overflow-test-" +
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

// A deterministic byte pattern of length n (distinct content
// per seed, so a value read back from the wrong chain cannot
// accidentally match).
std::vector<std::byte> pattern(std::size_t n, unsigned seed) {
    std::vector<std::byte> out(n);
    for (std::size_t i = 0; i < n; ++i) {
        out[i] = static_cast<std::byte>((i * 31 + seed * 17 + (i >> 8)) & 0xFF);
    }
    return out;
}

std::string pattern_string(std::size_t n, char fill, unsigned vary_at) {
    std::string out(n, fill);
    if (vary_at < n) out[vary_at] = static_cast<char>(fill + 1);
    return out;
}

std::optional<std::vector<std::byte>> get_bytes(Tx& tx,
                                                const std::string& key) {
    auto value = tx.get(key);
    if (!value) {
        CHECK(value.error().error == Error::NotFound);
        return std::nullopt;
    }
    return value.value();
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
    auto out = get_bytes(tx.value(), key);
    CHECK(tx.value().commit().has_value());
    return out;
}

Db create_db(const std::string& base, Options options = {}) {
    cleanup(base);
    auto db = Db::open_with_options(base, options);
    CHECK(db.has_value());
    return std::move(db).value();
}

Db open_db(const std::string& base, Options options = {}) {
    auto db = Db::open_with_options(base, options);
    CHECK(db.has_value());
    return std::move(db).value();
}

// Runs `fn` against a DbInner opened on an existing (shut
// down) database, for chain and registry inspection — the
// registry it sees is the recovery session's, which is where
// recovery's own freeing marks live.
template <typename F>
void inspect(const std::string& base, F&& fn) {
    auto inner = DbInner::open_existing(base, Options{});
    CHECK(inner.has_value());
    if (!inner) return;
    fn(*inner.value());
    CHECK(inner.value()->shutdown().has_value());
}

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

bool kind_is_free(DbInner& inner, PageId id) {
    const auto entry = inner.page_kind(id);
    return entry.has_value() &&
           entry->state == DbInner::PageState::kFree;
}

// ------------------------------------------------------------------
// The thresholds of 06 section 1.2: 1,024 bytes stores inline,
// 1,025 chains — for keys and for values independently.
// ------------------------------------------------------------------
void boundary_sizes() {
    const std::string base = scratch_path("bounds");
    Db db = create_db(base);
    const std::string key_inline(1024, 'a');
    const std::string key_chained(1025, 'b');
    commit_put(db, key_inline, bytes_of("v"));
    commit_put(db, key_chained, bytes_of("v"));
    const auto val_inline = pattern(1024, 1);
    const auto val_chained = pattern(1025, 2);
    commit_put(db, "vi", val_inline);
    commit_put(db, "vc", val_chained);
    CHECK(committed_get(db, "vi") == val_inline);
    CHECK(committed_get(db, "vc") == val_chained);
    CHECK(db.shutdown().has_value());

    inspect(base, [&](DbInner& inner) {
        Tree tree(inner);
        auto hs_inline = tree.head_state(key_inline);
        CHECK(hs_inline.has_value());
        CHECK(hs_inline.value().key_chain_head == 0);
        auto hs_chained = tree.head_state(key_chained);
        CHECK(hs_chained.has_value());
        CHECK(hs_chained.value().key_chain_head != 0);
        const auto chain_i = chain_of(inner, "vi");
        CHECK(chain_i.size() == 1);
        if (chain_i.size() == 1) {
            CHECK(chain_i[0].value_chain_head == 0);
            CHECK(chain_i[0].value == val_inline);
        }
        const auto chain_c = chain_of(inner, "vc");
        CHECK(chain_c.size() == 1);
        if (chain_c.size() == 1) {
            CHECK(chain_c[0].value_chain_head != 0);
            CHECK(chain_c[0].value.empty());  // nothing stored in-cell
            CHECK(chain_c[0].value_length == 1025);
        }
    });
    cleanup(base);
}

// ------------------------------------------------------------------
// A 200 KB key and a 1 MB value: round-trip through get, scan,
// and a restart.
// ------------------------------------------------------------------
void long_key_and_value_round_trip() {
    const std::string base = scratch_path("long");
    const std::string big_key = pattern_string(200'000, 'K', 150'000);
    const auto big_value = pattern(1'000'000, 7);
    {
        Db db = create_db(base);
        commit_put(db, big_key, big_value);
        commit_put(db, "small", bytes_of("s"));
        CHECK(committed_get(db, big_key) == big_value);
        // A scan materialises the full key.
        auto tx = db.begin();
        CHECK(tx.has_value());
        auto entries = tx.value().scan_range("", "");
        CHECK(entries.has_value() && entries.value().size() == 2);
        if (entries && entries.value().size() == 2) {
            CHECK(entries.value()[0].key == big_key);
            CHECK(entries.value()[0].value == big_value);
            CHECK(entries.value()[1].key == "small");
        }
        CHECK(tx.value().commit().has_value());
        CHECK(db.shutdown().has_value());
    }
    {
        Db db = open_db(base);
        CHECK(committed_get(db, big_key) == big_value);
        CHECK(db.shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// Updates across the threshold, both directions: committed
// version inserts, and an in-place overwrite sequence inside
// one transaction (short -> long -> short, the middle step
// detaching a chain the commit then frees, 06 section 5.3 —
// the freeing itself is bookkeeping; what is pinned here is
// that every read sees the right bytes throughout).
// ------------------------------------------------------------------
void update_long_short() {
    const std::string base = scratch_path("upd");
    Db db = create_db(base);
    const auto long_value = pattern(5000, 3);
    const auto short_value = pattern(100, 4);

    commit_put(db, "k", long_value);
    commit_put(db, "k", short_value);
    CHECK(committed_get(db, "k") == short_value);
    commit_put(db, "k", long_value);
    CHECK(committed_get(db, "k") == long_value);

    {
        auto tx = db.begin();
        CHECK(tx.has_value());
        CHECK(tx.value().put("k", short_value).has_value());
        CHECK(tx.value().put("k", long_value).has_value());
        // The transaction reads its own chained value back.
        CHECK(get_bytes(tx.value(), "k") == long_value);
        CHECK(tx.value().put("k", short_value).has_value());
        CHECK(get_bytes(tx.value(), "k") == short_value);
        CHECK(tx.value().commit().has_value());
    }
    CHECK(committed_get(db, "k") == short_value);
    CHECK(db.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// Delete of a long-key entry, and scan ordering among long keys
// that share more than a stored prefix (06 section 4.4: the
// prefix alone must never decide an ordering or a bound).
// ------------------------------------------------------------------
void delete_and_scan_ordering() {
    const std::string base = scratch_path("scan");
    Db db = create_db(base);

    // Keys sharing a 100-byte prefix, distinguished at byte 100
    // (past the 64-byte stored prefix), inserted shuffled.
    std::vector<std::string> keys;
    for (int i = 0; i < 12; ++i) {
        std::string k(300, 'p');
        k[100] = static_cast<char>('a' + i);
        k[200] = static_cast<char>('z' - i);
        keys.push_back(k);
    }
    std::vector<std::string> shuffled = keys;
    for (std::size_t i = 0; i < shuffled.size(); ++i) {
        std::swap(shuffled[i], shuffled[(i * 5 + 3) % shuffled.size()]);
    }
    for (const auto& k : shuffled) {
        commit_put(db, k, bytes_of("v"));
    }
    {
        auto tx = db.begin();
        CHECK(tx.has_value());
        auto entries = tx.value().scan_range("", "");
        CHECK(entries.has_value());
        if (entries) {
            CHECK(entries.value().size() == keys.size());
            // `keys` was built in ascending order of byte 100.
            for (std::size_t i = 0; i < keys.size() &&
                                i < entries.value().size(); ++i) {
                CHECK(entries.value()[i].key == keys[i]);
            }
        }
        // A bounded scan whose bounds are long keys themselves
        // returns exactly the covered keys.
        auto bounded = tx.value().scan_range(keys[3], keys[7]);
        CHECK(bounded.has_value() && bounded.value().size() == 4);
        CHECK(tx.value().commit().has_value());
    }
    // Delete one long-key entry.
    {
        auto tx = db.begin();
        CHECK(tx.has_value());
        CHECK(tx.value().delete_(keys[5]).has_value());
        CHECK(tx.value().commit().has_value());
    }
    CHECK(committed_get(db, keys[5]) == std::nullopt);
    CHECK(committed_get(db, keys[4]).has_value());
    CHECK(db.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// Splits among long keys: the tree checker validates the
// relaxed separator invariant over the full keys, and every
// entry reads back.
// ------------------------------------------------------------------
void splits_with_long_keys() {
    const std::string base = scratch_path("splits");
    Db db = create_db(base);
    // 2,000-byte keys sharing a 1,900-byte prefix (the derived
    // separators are themselves chained), small values.
    const std::string prefix(1900, 's');
    std::vector<std::pair<std::string, std::vector<std::byte>>> model;
    for (int i = 0; i < 80; ++i) {
        const std::string k = prefix + std::to_string(1000 + i) +
                              std::string(96, 'q');
        const auto v = pattern(40, static_cast<unsigned>(i));
        commit_put(db, k, v);
        model.emplace_back(k, v);
    }
    for (const auto& [k, v] : model) {
        CHECK(committed_get(db, k) == v);
    }
    CHECK(db.shutdown().has_value());
    inspect(base, [](DbInner& inner) {
        jomodb_test::InvariantChecker checker(inner);
        CHECK(checker.run());
        if (!checker.ok) {
            std::fprintf(stderr, "checker: %s\n", checker.why.c_str());
        }
    });
    cleanup(base);
}

// ------------------------------------------------------------------
// Conversion (06 section 3.4): inserting a newer version over
// an inline head moves the head's value into a chain; a
// snapshot taken before still reads the full value.
// ------------------------------------------------------------------
void conversion_keeps_old_snapshot() {
    const std::string base = scratch_path("conv");
    Db db = create_db(base);
    const auto v1 = pattern(300, 11);
    const auto v2 = pattern(300, 12);
    commit_put(db, "k", v1);
    auto reader = db.begin();  // snapshot before the second put
    CHECK(reader.has_value());
    commit_put(db, "k", v2);
    // The old snapshot still reads the full first value, and a
    // fresh reader reads the second.
    if (reader) {
        CHECK(get_bytes(reader.value(), "k") == v1);
        CHECK(reader.value().commit().has_value());
    }
    CHECK(committed_get(db, "k") == v2);
    CHECK(db.shutdown().has_value());

    inspect(base, [&](DbInner& inner) {
        // The older version's representation is chained now;
        // only the newest holds its value in its cell.
        const auto chain = chain_of(inner, "k");
        CHECK(chain.size() == 2);
        if (chain.size() == 2) {
            CHECK(chain[0].value_chain_head == 0);
            CHECK(chain[1].value_chain_head != 0);
            CHECK(chain[1].value.empty());
            CHECK(chain[1].value_length == v1.size());
        }
    });
    cleanup(base);
}

// ------------------------------------------------------------------
// Runtime abort with chains (06 section 5.4): a rolled-back
// transaction's inserts vanish, its conversion is undone (the
// victim's head is inline again), and the pre-transaction
// state is exactly restored. (The abort's chain freeing itself
// is session bookkeeping; the same free path's marks are
// pinned by the crash test below, in the recovered session's
// registry.)
// ------------------------------------------------------------------
void abort_restores_chains() {
    const std::string base = scratch_path("abort");
    Db db = create_db(base);
    const auto committed = pattern(200, 21);
    commit_put(db, "victim", committed);  // inline head

    const std::string long_key(3000, 'L');
    const auto long_value = pattern(9000, 22);
    {
        auto tx = db.begin();
        CHECK(tx.has_value());
        // A long value under a long key (both chains), and an
        // insert over the inline committed head (conversion).
        CHECK(tx.value().put(long_key, long_value).has_value());
        CHECK(tx.value().put("victim", pattern(200, 23)).has_value());
        CHECK(tx.value().rollback().has_value());
    }
    CHECK(committed_get(db, long_key) == std::nullopt);
    CHECK(committed_get(db, "victim") == committed);
    CHECK(db.shutdown().has_value());

    inspect(base, [&](DbInner& inner) {
        const auto vc = chain_of(inner, "victim");
        CHECK(vc.size() == 1);
        if (vc.size() == 1) {
            // The conversion was undone with the insert: the
            // head holds its value inline again.
            CHECK(vc[0].value_chain_head == 0);
            CHECK(vc[0].value == committed);
        }
        CHECK(chain_of(inner, long_key).empty());
    });
    cleanup(base);
}

// ------------------------------------------------------------------
// Crash recovery with chains: a committed long entry survives
// an unclean shutdown; a loser transaction's own chains are
// freed by recovery's reclamation while the conversion chain
// of its (surviving) converted version stays in use
// (06 section 5.4, 03 section 2.7).
// ------------------------------------------------------------------

void copy_file_family(const std::string& from, const std::string& to) {
    std::filesystem::copy_file(
        from, to, std::filesystem::copy_options::overwrite_existing);
    // WAL segments: <base>.wal.NNNNNNNNNN, numbered from 1.
    for (int i = 1;; ++i) {
        char suffix[32];
        std::snprintf(suffix, sizeof(suffix), ".wal.%010d", i);
        const std::string src = from + suffix;
        if (!std::filesystem::exists(src)) break;
        std::filesystem::copy_file(
            src, to + suffix,
            std::filesystem::copy_options::overwrite_existing);
    }
}

void crash_recovery_with_chains() {
    const std::string base = scratch_path("crash");
    const std::string copy = scratch_path("crashcopy");
    cleanup(base);
    cleanup(copy);
    const auto committed_value = pattern(6000, 31);
    const std::string loser_key(2500, 'Z');
    const auto loser_value = pattern(7000, 32);
    {
        Db db = create_db(base);
        commit_put(db, "anchor", committed_value);   // chained value
        commit_put(db, "victim", pattern(200, 33));  // inline head
        // The loser: a chained entry of its own, plus an insert
        // over the victim's inline head (a conversion).
        auto loser = db.begin();
        CHECK(loser.has_value());
        CHECK(loser.value().put(loser_key, loser_value).has_value());
        CHECK(loser.value().put("victim", pattern(200, 34)).has_value());
        // A winner commit flushes the WAL through the loser's
        // records, so the copy below holds them.
        commit_put(db, "marker", bytes_of("x"));
        copy_file_family(base, copy);
        // Abandon the original without shutdown: the loser's
        // fate in the ORIGINAL is irrelevant — the copy holds
        // the pre-abandon state. (The handles are destroyed at
        // the end of this scope; their cleanup touches only the
        // original's files.)
    }
    cleanup(base);
    {
        // Open the copy through its DbInner directly: the
        // recovery below runs in THIS session, whose page-kind
        // registry is where recovery's freeing marks live (the
        // registry is session-scoped by design).
        auto inner = DbInner::open_existing(copy, Options{});
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        VersionStore store(in);
        auto visible_get = [&](const std::string& key) {
            return store.get(/*self=*/0,
                             std::numeric_limits<std::uint64_t>::max(),
                             key);
        };
        // The committed chained value survived; the loser's
        // entry is gone; the victim reads its committed value.
        auto anchor = visible_get("anchor");
        CHECK(anchor.has_value() && anchor.value() == committed_value);
        auto loser_got = visible_get(loser_key);
        CHECK(loser_got.has_value() && !loser_got.value().has_value());
        auto victim = visible_get("victim");
        CHECK(victim.has_value() && victim.value() == pattern(200, 33));
        // The victim's surviving version still references the
        // conversion chain the loser wrote, and recovery kept
        // it: not marked Free, and the value reads through it.
        const auto vc = chain_of(in, "victim");
        CHECK(vc.size() == 1);
        if (vc.size() == 1) {
            CHECK(vc[0].value_chain_head != 0);
            CHECK(!kind_is_free(in, vc[0].value_chain_head));
            OverflowChains chains(in);
            auto bytes = chains.read_chain(vc[0].value_chain_head,
                                           vc[0].value_length,
                                           kChainKindValue);
            CHECK(bytes.has_value());
            if (bytes) CHECK(bytes.value() == pattern(200, 33));
        }
        // The anchor's committed chain is not Free either.
        const auto ac = chain_of(in, "anchor");
        CHECK(ac.size() == 1);
        if (ac.size() == 1) {
            CHECK(ac[0].value_chain_head != 0);
            CHECK(!kind_is_free(in, ac[0].value_chain_head));
        }
        // The loser's own chains were freed by recovery's
        // reclamation: its value chain (7,000 bytes, 2 pages)
        // and its key chain (2,436 bytes, 1 page) account for
        // at least three Free overflow pages in this session's
        // registry.
        std::size_t free_overflow = 0;
        for (PageId id = 2; id < in.page_count(); ++id) {
            const auto entry = in.page_kind(id);
            if (entry && entry->kind == DbInner::PageKind::kOverflow &&
                entry->state == DbInner::PageState::kFree) {
                ++free_overflow;
            }
        }
        CHECK(free_overflow >= 3);
        CHECK(in.shutdown().has_value());
    }
    cleanup(copy);
}

// ------------------------------------------------------------------
// The configured limits (06 section 1.1): a value above
// storage.max_value_bytes is Error::ValueTooLarge; raising the
// limit through the config file admits it.
// ------------------------------------------------------------------
void config_limit_enforcement() {
    const std::string base = scratch_path("limits");
    const std::string conf = base + "-test.conf";
    cleanup(base);
    std::remove(conf.c_str());
    {
        auto* f = ::fopen(conf.c_str(), "wb");
        CHECK(f != nullptr);
        if (f) {
            std::fputs("storage.max_value_bytes = 4096\n", f);
            ::fclose(f);
        }
        auto db = Db::open_with_options(base, Options{.config_path = conf});
        CHECK(db.has_value());
        if (!db) return;
        auto tx = db.value().begin();
        CHECK(tx.has_value());
        CHECK_ERR(tx.value().put("k", pattern(4097, 41)),
                  Error::ValueTooLarge);
        // The rejection leaves the transaction active.
        CHECK(tx.value().put("k", pattern(4096, 42)).has_value());
        CHECK(tx.value().commit().has_value());
        CHECK(db.value().shutdown().has_value());
    }
    {
        // The same database, reopened with the limit raised.
        auto* f = ::fopen(conf.c_str(), "wb");
        CHECK(f != nullptr);
        if (f) {
            std::fputs("storage.max_value_bytes = 8192\n", f);
            ::fclose(f);
        }
        auto db = Db::open_with_options(base, Options{.config_path = conf});
        CHECK(db.has_value());
        if (!db) return;
        commit_put(db.value(), "k", pattern(4097, 41));
        CHECK(committed_get(db.value(), "k") == pattern(4097, 41));
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
    std::remove(conf.c_str());
}

}  // namespace

int main() {
    boundary_sizes();
    long_key_and_value_round_trip();
    update_long_short();
    delete_and_scan_ordering();
    splits_with_long_keys();
    conversion_keeps_old_snapshot();
    abort_restores_chains();
    crash_recovery_with_chains();
    config_limit_enforcement();

    if (failures != 0) {
        std::fprintf(stderr, "overflow_test: %d check(s) failed\n", failures);
        return 1;
    }
    std::puts("overflow_test: all checks passed");
    return 0;
}
