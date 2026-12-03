// Transaction memory limit and spill tests
// (design-mvcc/07-memory-limit-and-spill.md):
//
//   - the budget tracker and DbInner's charged-bytes counter:
//     charges are RAII, sum over transactions, and release at
//     the terminal transition;
//   - a value above the soft limit spill-stages (a spill file
//     appears during the transaction), is invisible to other
//     transactions until commit, reads back through the
//     writer's own overlay, and commits byte-identical through
//     an overflow chain created at commit;
//   - the contagion rule of section 4 / 7.2: after a spilled
//     entry, later writes to the same key defer too and apply
//     at commit in operation order;
//   - a retained deferred payload pressures OTHER transactions
//     into spilling (the budget is a sum over all live
//     transactions);
//   - abort discards spilled entries and unlinks the file;
//   - open-time cleanup removes a header-valid leftover and
//     leaves a foreign spill-named file untouched;
//   - limit 0 disables spilling entirely.
//
// Plain main() + checks, in the style of the other suites.

#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <optional>
#include <string>
#include <vector>

#include <unistd.h>

#include "common/config.hpp"
#include "core/db_inner.hpp"
#include "core/tx_state.hpp"
#include "jomodb/jomodb.hpp"
#include "test_cleanup.hpp"
#include "tree/tree.hpp"
#include "tx/spill_file.hpp"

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
    return "/tmp/jomodb-memory-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    jomodb_test::remove_db_files(base);
    ::unlink((base + ".conf").c_str());
    ::unlink((base + ".log").c_str());
}

std::span<const std::byte> bytes_of(std::string_view s) {
    return std::as_bytes(std::span<const char>(s.data(), s.size()));
}

std::vector<std::byte> pattern(std::size_t n, unsigned seed) {
    std::vector<std::byte> out(n);
    for (std::size_t i = 0; i < n; ++i) {
        out[i] = static_cast<std::byte>((i * 31 + seed * 17 + (i >> 8)) & 0xFF);
    }
    return out;
}

bool exists(const std::string& path) {
    return ::access(path.c_str(), F_OK) == 0;
}

std::string spill_path(const std::string& base, TxId tx) {
    return base + ".spill." + std::to_string(tx);
}

// Writes a config file naming only the memory limit (every
// other key keeps its compiled-in default) and returns the
// Options that load it explicitly.
Options options_with_limit(const std::string& base, std::uint64_t limit) {
    const std::string conf = base + ".conf";
    std::ofstream out(conf, std::ios::trunc);
    out << "memory.transaction_limit_bytes = " << limit << "\n";
    out.close();
    Options options;
    options.config_path = conf;
    return options;
}

// Opens a fresh database at `base`. Does NOT clean up first:
// the caller cleans up BEFORE building the Options, because
// options_with_limit writes the config file cleanup would
// remove.
Db create_db(const std::string& base, const Options& options) {
    auto db = Db::open_with_options(base, options);
    CHECK(db.has_value());
    return std::move(db).value();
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

std::optional<std::vector<std::byte>> committed_get(Db& db,
                                                    const std::string& key) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return std::nullopt;
    auto out = get_bytes(tx.value(), key);
    CHECK(tx.value().commit().has_value());
    return out;
}

// ------------------------------------------------------------------
// The budget tracker and the DbInner counter (07 sections 2–3):
// charges sum, try_charge respects the limit, RAII releases.
// ------------------------------------------------------------------
void budget_tracker_and_counter() {
    const std::string base = scratch_path("budget");
    cleanup(base);
    internal::LoadedConfig loaded;
    loaded.config.memory_transaction_limit_bytes = 4096;
    auto inner = DbInner::create(base, Options{}, loaded);
    CHECK(inner.has_value());
    if (!inner) return;
    DbInner& db = *inner.value();
    CHECK(db.transaction_memory_charged_bytes() == 0);
    CHECK(db.memory_budget().limit() == 4096);
    {
        // Two fake transactions' staged state, charged the way
        // TxState holds it: a bookkeeping charge and entry
        // charges on the states themselves.
        TxState a;
        a.db = &db;
        a.id = 1;
        a.bookkeeping_charge = db.memory_budget().charge(512);
        TxState::StagedWrite entry_a;
        entry_a.descriptor_charge = db.memory_budget().charge(128);
        entry_a.value_charge = db.memory_budget().charge(1000);
        a.staged_writes.push_back(std::move(entry_a));
        TxState b;
        b.db = &db;
        b.id = 2;
        b.bookkeeping_charge = db.memory_budget().charge(512);
        CHECK(db.transaction_memory_charged_bytes() == 512 + 128 + 1000 + 512);
        // try_charge admits what fits and refuses what does
        // not — without blocking and without failing anything.
        auto admitted = db.memory_budget().try_charge(1000);
        CHECK(admitted.has_value());
        CHECK(db.transaction_memory_charged_bytes() == 3152);
        auto refused = db.memory_budget().try_charge(1000);
        CHECK(!refused.has_value());
        admitted.reset();
        CHECK(db.transaction_memory_charged_bytes() == 2152);
        // Clearing a staged write set releases its charges
        // (the terminal-transition mechanism of 07 section 3.2).
        a.staged_writes.clear();
        a.bookkeeping_charge.reset();
        b.bookkeeping_charge.reset();
        CHECK(db.transaction_memory_charged_bytes() == 0);
    }
    CHECK(inner.value()->shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// One oversized value under a small limit (07 sections 5–7):
// spill-staged at Put, invisible to others, own reads served
// from the spill file, chain created at commit.
// ------------------------------------------------------------------
void single_spill_round_trip() {
    const std::string base = scratch_path("single");
    cleanup(base);
    Db db = create_db(base, options_with_limit(base, 3'000'000));
    const auto big = pattern(4'000'000, 3);
    {
        auto tx = db.begin();
        CHECK(tx.has_value());
        CHECK(tx.value().put("big", big).has_value());
        // The value could not be charged (4 MB > 3 MB limit),
        // so it spill-staged: the file exists and the entry is
        // unapplied.
        CHECK(exists(spill_path(base, 1)));
        CHECK(get_bytes(tx.value(), "big") == big);
        // Another transaction's snapshot does not see the
        // unapplied entry at all.
        auto other = db.begin();
        CHECK(other.has_value());
        auto unseen = other.value().get("big");
        CHECK(!unseen.has_value() &&
              unseen.error().error == Error::NotFound);
        CHECK(other.value().commit().has_value());
        CHECK(tx.value().commit().has_value());
        // The terminal transition unlinked the spill file.
        CHECK(!exists(spill_path(base, 1)));
    }
    CHECK(committed_get(db, "big") == big);
    CHECK(db.shutdown().has_value());
    // The committed value lives in an overflow chain (created
    // at commit, 06 section 3.3): verified in a fresh session.
    auto inner = DbInner::open_existing(base, Options{});
    CHECK(inner.has_value());
    if (inner) {
        Tree tree(*inner.value());
        std::vector<Tree::VersionInfo> chain;
        auto visited = tree.visit_chain(
            "big", [&](const std::vector<Tree::VersionInfo>& c) {
                chain = c;
            });
        CHECK(visited.has_value());
        CHECK(chain.size() == 1);
        if (chain.size() == 1) {
            CHECK(chain[0].value_chain_head != 0);
            CHECK(chain[0].value_length == big.size());
        }
        CHECK(inner.value()->shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// Contagion and operation order (07 sections 4, 5.3, 7.2):
// after a spilled entry, later entries for the same key defer
// too — even a small one — and all apply at commit in order.
// Scan and delete resolve the latest staged entry.
// ------------------------------------------------------------------
void contagion_and_order() {
    const std::string base = scratch_path("contagion");
    cleanup(base);
    Db db = create_db(base, options_with_limit(base, 3'000'000));
    const auto v1 = pattern(4'000'000, 5);
    const auto v3 = pattern(4'000'000, 9);
    {
        auto tx = db.begin();
        CHECK(tx.has_value());
        CHECK(tx.value().put("k", v1).has_value());        // spills, defers
        CHECK(tx.value().put("k", bytes_of("small-v2"))
                  .has_value());                            // defers (contagion)
        const std::vector<std::byte> small_v2 = {
            std::byte{'s'}, std::byte{'m'}, std::byte{'a'}, std::byte{'l'},
            std::byte{'l'}, std::byte{'-'}, std::byte{'v'}, std::byte{'2'}};
        CHECK(get_bytes(tx.value(), "k") == small_v2);
        CHECK(tx.value().put("k", v3).has_value());        // spills, defers
        CHECK(get_bytes(tx.value(), "k") == v3);
        // The scan overlay resolves the same latest entry.
        auto entries = tx.value().scan_range("", "");
        CHECK(entries.has_value());
        CHECK(entries.value().size() == 1);
        if (entries.value().size() == 1) {
            CHECK(entries.value()[0].key == "k");
            CHECK(entries.value()[0].value == v3);
        }
        // A deferred delete hides the key for own reads...
        CHECK(tx.value().delete_("k").has_value());
        auto gone = tx.value().get("k");
        CHECK(!gone.has_value() &&
              gone.error().error == Error::NotFound);
        // ...and rolling back discards everything, unlinking
        // the spill file (07 section 7.4).
        CHECK(tx.value().rollback().has_value());
        CHECK(!exists(spill_path(base, 1)));
    }
    CHECK(!committed_get(db, "k").has_value());
    {
        // The same sequence, committed: the final value is the
        // last write, byte-identical (the entries applied in
        // operation order at commit).
        auto tx = db.begin();
        CHECK(tx.has_value());
        CHECK(tx.value().put("k", v1).has_value());
        CHECK(tx.value().put("k", bytes_of("small-v2")).has_value());
        CHECK(tx.value().put("k", v3).has_value());
        CHECK(tx.value().commit().has_value());
    }
    CHECK(committed_get(db, "k") == v3);
    CHECK(db.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// The budget is a sum over ALL live transactions (07 section
// 3): a payload retained by one transaction's deferred entry
// pressures another transaction into spilling.
// ------------------------------------------------------------------
void cross_transaction_pressure() {
    const std::string base = scratch_path("pressure");
    cleanup(base);
    Db db = create_db(base, options_with_limit(base, 3'000'000));
    const auto big = pattern(4'000'000, 11);
    const auto two_mb = pattern(2'000'000, 13);
    auto tx_a = db.begin();
    CHECK(tx_a.has_value());
    // A's first write spills and defers; its second write to
    // the same key defers by contagion and its 2 MB payload
    // stays memory-resident — charged against the budget for
    // as long as A is live.
    CHECK(tx_a.value().put("shared", big).has_value());
    CHECK(tx_a.value().put("shared", two_mb).has_value());
    {
        auto tx_b = db.begin();
        CHECK(tx_b.has_value());
        // B's own 2 MB value would fit the 3 MB limit alone,
        // but A's retained 2 MB leaves no room: B spills too.
        CHECK(tx_b.value().put("other", two_mb).has_value());
        CHECK(exists(spill_path(base, 2)));
        CHECK(get_bytes(tx_b.value(), "other") == two_mb);
        CHECK(tx_b.value().commit().has_value());
        CHECK(!exists(spill_path(base, 2)));
    }
    CHECK(tx_a.value().commit().has_value());
    CHECK(committed_get(db, "shared") == two_mb);
    CHECK(committed_get(db, "other") == two_mb);
    CHECK(db.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// Abort of a spilled transaction (07 section 7.4) and the
// update-of-spilled-entry path.
// ------------------------------------------------------------------
void abort_discards_spilled() {
    const std::string base = scratch_path("abort");
    cleanup(base);
    Db db = create_db(base, options_with_limit(base, 1'000'000));
    const auto big = pattern(2'000'000, 17);
    {
        auto tx = db.begin();
        CHECK(tx.has_value());
        CHECK(tx.value().put("doomed", big).has_value());
        CHECK(exists(spill_path(base, 1)));
        CHECK(tx.value().rollback().has_value());
        CHECK(!exists(spill_path(base, 1)));
    }
    CHECK(!committed_get(db, "doomed").has_value());
    {
        // Update a spilled entry, then delete it, in one
        // transaction; commit leaves the key absent.
        auto tx = db.begin();
        CHECK(tx.has_value());
        CHECK(tx.value().put("temp", big).has_value());
        const auto big2 = pattern(2'000'000, 19);
        CHECK(tx.value().put("temp", big2).has_value());
        CHECK(get_bytes(tx.value(), "temp") == big2);
        CHECK(tx.value().delete_("temp").has_value());
        CHECK(tx.value().commit().has_value());
    }
    CHECK(!committed_get(db, "temp").has_value());
    CHECK(db.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// Open-time cleanup (07 section 8): a header-valid leftover is
// unlinked by the next open; a foreign file with a spill-like
// name but a bad header is left alone.
// ------------------------------------------------------------------
void open_time_cleanup() {
    const std::string base = scratch_path("cleanup");
    {
        cleanup(base);
    Db db = create_db(base, options_with_limit(base, 1'000'000));
        CHECK(db.shutdown().has_value());
    }
    // A leftover written by the library's own spill component
    // (as a crash would leave it: the creating object is gone,
    // the file remains).
    {
        auto spill = SpillFile::create(base, 4242);
        CHECK(spill.has_value());
        if (spill) {
            auto ref = spill.value().append_put(
                bytes_of("leftover-key"), pattern(100, 23));
            CHECK(ref.has_value());
        }
    }
    CHECK(exists(spill_path(base, 4242)));
    // A foreign file: right name shape, wrong magic.
    const std::string foreign = spill_path(base, 777);
    {
        std::ofstream out(foreign, std::ios::trunc);
        out << "NOT A SPILL FILE AT ALL........";
    }
    CHECK(exists(foreign));
    {
        // Reopen WITHOUT the test cleanup: the open itself is
        // what must remove the leftover (07 section 8).
        auto reopened = Db::open_with_options(base, Options{});
        CHECK(reopened.has_value());
        if (reopened) {
            CHECK(!exists(spill_path(base, 4242)));
            CHECK(exists(foreign));
            CHECK(reopened.value().shutdown().has_value());
        }
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// Limit 0 disables the mechanism (07 section 9.1): no spill
// files ever, staging behaves as the pre-enhancement library.
// ------------------------------------------------------------------
void limit_disabled() {
    const std::string base = scratch_path("disabled");
    cleanup(base);
    Db db = create_db(base, options_with_limit(base, 0));
    const auto big = pattern(2'000'000, 29);
    {
        auto tx = db.begin();
        CHECK(tx.has_value());
        CHECK(tx.value().put("big", big).has_value());
        CHECK(!exists(spill_path(base, 1)));
        CHECK(get_bytes(tx.value(), "big") == big);
        CHECK(tx.value().commit().has_value());
    }
    CHECK(committed_get(db, "big") == big);
    CHECK(db.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// Keys at or above the spill granularity (07 sections 5-6):
// the key itself spill-stages as a key-only record, and the
// staged-key operations stream it from the spill file —
// equality (chunked, over the 8 KiB compare chunks), ordering
// against scan bounds, pairwise staged comparison, and
// materialisation into scan results.
// ------------------------------------------------------------------
void huge_key_spill_staging() {
    const std::string base = scratch_path("hugekey");
    cleanup(base);
    Db db = create_db(base, Options{});
    const std::string key_a(1'048'589, 'a');
    const std::string key_b(1'048'589, 'b');  // same length as a
    const std::string key_c(1'049'113, 'c');  // different length
    const std::vector<std::byte> va = {std::byte('v'), std::byte('a')};
    const std::vector<std::byte> va2 = {std::byte('v'), std::byte('A')};
    const std::vector<std::byte> vb = {std::byte('v'), std::byte('b')};
    const std::vector<std::byte> vc = {std::byte('v'), std::byte('c')};
    {
        auto tx = db.begin();
        CHECK(tx.has_value());
        CHECK(tx.value().put(key_a, va).has_value());
        CHECK(tx.value().put(key_b, vb).has_value());
        CHECK(tx.value().put(key_c, vc).has_value());
        // All three keys spill-staged (key-only records).
        CHECK(exists(spill_path(base, 1)));
        // Own reads stream the staged keys from the spill file.
        CHECK(get_bytes(tx.value(), key_a) == va);
        CHECK(get_bytes(tx.value(), key_b) == vb);
        // A bounded scan orders the spilled keys against its
        // bounds by streaming comparison: only key_a falls in
        // ["a", "b").
        auto ranged = tx.value().scan_range("a", "b");
        CHECK(ranged.has_value());
        if (ranged) {
            CHECK(ranged.value().size() == 1);
            if (ranged.value().size() == 1) {
                CHECK(ranged.value()[0].key.size() == key_a.size());
                CHECK(ranged.value()[0].value == va);
            }
        }
        // A second put to key_a: the scan overlay compares the
        // staged entries pairwise (both keys spilled, equal and
        // unequal), and the newest entry wins.
        CHECK(tx.value().put(key_a, va2).has_value());
        CHECK(get_bytes(tx.value(), key_a) == va2);
        auto all = tx.value().scan_range("", "");
        CHECK(all.has_value());
        if (all) {
            CHECK(all.value().size() == 3);
            for (const auto& entry : all.value()) {
                if (entry.key.size() == key_a.size() &&
                    entry.key[0] == 'a') {
                    CHECK(entry.value == va2);
                }
            }
        }
        CHECK(tx.value().commit().has_value());
    }
    CHECK(!exists(spill_path(base, 1)));
    CHECK(committed_get(db, key_a) == va2);
    CHECK(committed_get(db, key_b) == vb);
    CHECK(committed_get(db, key_c) == vc);
    CHECK(db.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// A delete_ of an oversized key spill-stages its key-only
// record too (07 section 5.2): the staged delete is found by
// streaming comparison, and the key is gone after commit.
// ------------------------------------------------------------------
void huge_key_delete_spill() {
    const std::string base = scratch_path("hugedel");
    cleanup(base);
    Db db = create_db(base, Options{});
    const std::string key_d(1'048'600, 'd');
    const std::vector<std::byte> vd = {std::byte('v'), std::byte('d')};
    {
        auto tx = db.begin();
        CHECK(tx.has_value());
        CHECK(tx.value().put(key_d, vd).has_value());
        CHECK(tx.value().commit().has_value());
    }
    CHECK(committed_get(db, key_d) == vd);
    {
        auto tx = db.begin();
        CHECK(tx.has_value());
        CHECK(tx.value().delete_(key_d).has_value());
        // TxIds so far: 1 = the seed put, 2 = the verification
        // read above, 3 = this delete.
        CHECK(exists(spill_path(base, 3)));
        CHECK(get_bytes(tx.value(), key_d) == std::nullopt);
        CHECK(tx.value().commit().has_value());
    }
    CHECK(committed_get(db, key_d) == std::nullopt);
    CHECK(db.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// Key and value both at the granularity, under a limit too
// small to admit the value: one Put-payload record serves both
// references (07 section 6.3), and commit's deferred
// application reads both back whole.
// ------------------------------------------------------------------
void key_and_value_both_spill() {
    const std::string base = scratch_path("bothspill");
    cleanup(base);
    Db db = create_db(base, options_with_limit(base, 1024));
    const std::string key_e(1'048'590, 'e');
    const auto big = pattern(1'048'576, 77);
    {
        auto tx = db.begin();
        CHECK(tx.has_value());
        CHECK(tx.value().put(key_e, big).has_value());
        CHECK(exists(spill_path(base, 1)));
        CHECK(get_bytes(tx.value(), key_e) == big);
        CHECK(tx.value().commit().has_value());
    }
    CHECK(committed_get(db, key_e) == big);
    CHECK(db.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// A spill record damaged under the transaction (07 section
// 6.3's sanity check): the next staged read reports an I/O
// failure — never database corruption — and the transaction
// rolls back, unlinking the file.
// ------------------------------------------------------------------
void corrupt_spill_record_header() {
    const std::string base = scratch_path("corruptspill");
    cleanup(base);
    Db db = create_db(base, Options{});
    const std::string key_f(1'048'591, 'f');
    const std::vector<std::byte> vf = {std::byte('v'), std::byte('f')};
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return;
    CHECK(tx.value().put(key_f, vf).has_value());
    const std::string spill = spill_path(base, 1);
    CHECK(exists(spill));
    {
        // The first record starts right after the 24-byte file
        // header; its first field is the key length. Flip its
        // low byte: the reference no longer describes the
        // record it lands on.
        std::fstream io(spill,
                        std::ios::binary | std::ios::in | std::ios::out);
        CHECK(io.good());
        io.seekg(24);
        char byte = 0;
        io.get(byte);
        io.seekp(24);
        io.put(static_cast<char>(byte ^ 0xFF));
        io.flush();
        CHECK(io.good());
    }
    auto got = tx.value().get(key_f);
    CHECK(!got);
    if (!got) CHECK(got.error().error == Error::Io);
    // The I/O error already terminated the transaction (07
    // section 9.2): a rollback now reports TxNotActive, and the
    // terminal transition unlinked the spill file.
    auto rolled = tx.value().rollback();
    CHECK(!rolled);
    if (!rolled) CHECK(rolled.error().error == Error::TxNotActive);
    CHECK(!exists(spill));
    CHECK(db.shutdown().has_value());
    cleanup(base);
}

}  // namespace

int main() {
    budget_tracker_and_counter();
    single_spill_round_trip();
    contagion_and_order();
    cross_transaction_pressure();
    abort_discards_spilled();
    open_time_cleanup();
    limit_disabled();
    huge_key_spill_staging();
    huge_key_delete_spill();
    key_and_value_both_spill();
    corrupt_spill_record_header();
    if (failures == 0) {
        std::printf("memory_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "memory_test: %d failure(s)\n", failures);
    return 1;
}
