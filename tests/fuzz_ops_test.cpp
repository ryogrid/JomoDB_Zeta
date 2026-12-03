// Operation-sequence model fuzzing (whole-database companion to
// the WAL scanner fuzzing of tests/wal_fuzz_test.cpp): a
// deterministic PRNG drives interleaved transactions against the
// public API, and every result is checked against an in-memory
// model that implements the snapshot-isolation semantics of
// design-mvcc/01 directly:
//
//   - a transaction reads the committed state as of its begin,
//     overlaid with its own staged writes (its snapshot never
//     moves, and keys committed by others after its begin stay
//     invisible to it — no phantoms, repeatable reads);
//   - delete_ is the one operation decided against the WRITER's
//     view rather than the snapshot (01 section 5.3's delete
//     rows): the latest earlier staged entry of the same
//     transaction when there is one, else the chain head in the
//     latest committed state. The model mirrors exactly that;
//   - commit publishes the staged writes onto the committed
//     state in real commit order; rollback discards them.
//
// The interleaving is single-threaded and deterministic, so the
// oracle is exact. Concurrency is the concurrency suite's job;
// this fuzzer hunts semantic drift. Lock waits are avoided by
// construction: the driver tracks which open transaction owns
// each key's uncommitted writes and never issues a put/delete_
// on a key owned by another open transaction, so no operation
// can block on a key lock. (Reads take no locks and are always
// safe.) One subtlety the construction must respect: a
// delete_ that returns NotFound has still taken the key's
// write lock and holds it to the end of its transaction
// (strict 2PL — the lock precedes the existence check), so
// the driver records ownership for a NotFound delete too,
// even though nothing is staged. The only errors an operation
// may then legitimately return are NotFound (get/delete_),
// InvalidArgument (empty key), and the transactional abort
// TxAborted, which the taxonomy defines as "the transaction
// was rolled back": the driver mirrors that by rolling the
// model transaction back too, and counts it. BufferFull is
// NOT legitimate here: since the spill round it designates
// buffer-pool exhaustion only, and this driver is
// single-threaded, retains no page guard between operations,
// and walks tree paths and overflow chains a page at a time,
// so an operation holds only a handful of pins at once —
// far below the smallest configured pool (37 frames). A
// BufferFull therefore fails the run. Anything else is a
// failure too.
//
// Between operations the driver injects phase events:
//   - task phases: scheduler vacuum and checkpoint rounds driven
//     through DbInner's run_task_now, with the tree invariant
//     checker run over the result;
//   - crash phases: the database files are copied while the Db
//     is open and quiescent (the frozen-copy pattern of
//     crash_test.cpp, without the kill), the copy is reopened
//     and must equal exactly the committed model at copy time,
//     and fuzzing then continues on the copy;
//   - clean shutdown + reopen phases.
// The invariant checker also runs after every reopen.
//
// Reproduction: the campaign is a pure function of the seed.
//   jomodb-fuzz-ops-test [seed_count] [ops_per_seed] [first_seed]
//   JOMODB_FUZZ_OPS_SEED=<n>   run exactly seed <n>
//   JOMODB_FUZZ_OPS_OPS=<n>    override ops per seed
// A failure line names the seed, the phase, and the operation
// index; rerunning that seed replays the identical sequence.

#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <map>
#include <optional>
#include <random>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include <unistd.h>

#include "core/db_inner.hpp"
#include "jomodb/jomodb.hpp"
#include "scheduler/scheduler.hpp"
#include "test_cleanup.hpp"
#include "tree_checker.hpp"

namespace {

using namespace jomodb;

// The committed state (live keys only) and a transaction's
// snapshot have the same shape.
using Model = std::map<std::string, std::string>;

std::uint64_t g_seed = 0;
long g_op_index = 0;
std::string g_phase = "prologue";
std::string g_op_desc;
std::string g_config_desc;
long g_mirrored_aborts = 0;
long g_buffer_full_failures = 0;
long g_commits = 0;
int failures = 0;
std::vector<std::string> g_history;
bool g_history_dumped = false;

void note_op(const std::string& note) {
    g_history.push_back(std::to_string(g_op_index) + " [" + g_phase +
                        "] " + g_op_desc + " -> " + note);
    if (std::getenv("JOMODB_FUZZ_OPS_TRACE")) {
        std::fprintf(stderr, "  %s\n", g_history.back().c_str());
    }
}

void fail_here(int line, const std::string& what) {
    std::fprintf(stderr,
                 "FAIL fuzz_ops seed %llu phase %s op %ld (%s) "
                 "config [%s] line %d: %s\n",
                 static_cast<unsigned long long>(g_seed),
                 g_phase.c_str(), g_op_index, g_op_desc.c_str(),
                 g_config_desc.c_str(), line, what.c_str());
    ++failures;
    if (!g_history_dumped) {
        g_history_dumped = true;
        std::fprintf(stderr, "--- op history (last 200) ---\n");
        const std::size_t from = g_history.size() > 200
                                     ? g_history.size() - 200
                                     : 0;
        for (std::size_t i = from; i < g_history.size(); ++i) {
            std::fprintf(stderr, "  %s\n", g_history[i].c_str());
        }
    }
}

#define FCHECK(cond)                                       \
    do {                                                   \
        if (!(cond)) fail_here(__LINE__, #cond);           \
    } while (0)

#define FCHECK_MSG(cond, msg)                              \
    do {                                                   \
        if (!(cond)) fail_here(__LINE__, (msg));           \
    } while (0)

std::string scratch_path(const char* name) {
    return "/tmp/jomodb-fuzzops-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    jomodb_test::remove_db_files(base);
    ::unlink((base + ".conf").c_str());
    ::unlink((base + ".test.conf").c_str());
}

std::span<const std::byte> bytes_of(const std::string& s) {
    return {reinterpret_cast<const std::byte*>(s.data()), s.size()};
}

std::string string_of(const std::vector<std::byte>& v) {
    return {reinterpret_cast<const char*>(v.data()), v.size()};
}

void write_text_file(const std::string& path, const std::string& text) {
    FILE* f = std::fopen(path.c_str(), "w");
    if (!f) return;
    std::fwrite(text.data(), 1, text.size(), f);
    std::fclose(f);
}

std::vector<std::byte> read_whole_file(const std::string& path) {
    FILE* f = std::fopen(path.c_str(), "rb");
    if (!f) return {};
    std::vector<std::byte> bytes;
    std::byte buf[8192];
    std::size_t n;
    while ((n = std::fread(buf, 1, sizeof buf, f)) > 0) {
        bytes.insert(bytes.end(), buf, buf + n);
    }
    std::fclose(f);
    return bytes;
}

void write_whole_file(const std::string& path,
                      const std::vector<std::byte>& bytes) {
    FILE* f = std::fopen(path.c_str(), "wb");
    if (!f) return;
    if (!bytes.empty()) {
        std::fwrite(bytes.data(), 1, bytes.size(), f);
    }
    std::fclose(f);
}

// The segment files of the database at `base`, as (index,
// path) pairs. The directory is scanned rather than counting
// up from 1: checkpoint truncation unlinks whole segments, so
// the retained set need not start at index 1 (and the copy
// must preserve each segment's index — the meta page and the
// LSN arithmetic name segments by it).
std::vector<std::pair<int, std::string>> segment_files(
    const std::string& base) {
    std::vector<std::pair<int, std::string>> out;
    const std::filesystem::path db_path(base);
    const std::string prefix = db_path.filename().string() + ".wal.";
    const std::filesystem::path dir = db_path.parent_path().empty()
                                          ? std::filesystem::path(".")
                                          : db_path.parent_path();
    std::error_code ec;
    for (const auto& entry : std::filesystem::directory_iterator(dir, ec)) {
        const std::string name = entry.path().filename().string();
        if (name.size() == prefix.size() + 10 &&
            name.compare(0, prefix.size(), prefix) == 0) {
            out.emplace_back(std::atoi(name.c_str() + prefix.size()),
                             entry.path().string());
        }
    }
    std::sort(out.begin(), out.end());
    return out;
}

// Copies the database file, every WAL segment (index
// preserved), and the config file from `base` to `copy` (the
// crash_test.cpp frozen copy).
void copy_db_files(const std::string& base, const std::string& copy) {
    write_whole_file(copy, read_whole_file(base));
    for (const auto& [index, segment] : segment_files(base)) {
        char suffix[32];
        std::snprintf(suffix, sizeof suffix, ".wal.%010d", index);
        write_whole_file(copy + suffix, read_whole_file(segment));
    }
    write_whole_file(copy + ".test.conf",
                     read_whole_file(base + ".test.conf"));
}

// ----------------------------------------------------------------
// Key and value generation.
// ----------------------------------------------------------------

std::vector<std::string> build_key_universe() {
    std::vector<std::string> keys;
    for (int i = 0; i < 48; ++i) {
        char buf[8];
        std::snprintf(buf, sizeof buf, "k%02d", i);
        keys.emplace_back(buf);
    }
    keys.emplace_back("p/a");
    keys.emplace_back("p/b");
    keys.emplace_back("p/c");
    keys.emplace_back("hot-1");
    keys.emplace_back("hot-2");
    // Long keys: past the 1,024-byte inline limit, so they live
    // in key overflow chains; two share a long common prefix.
    keys.push_back(std::string(1100, 'x') + "A");
    keys.push_back(std::string(1100, 'x') + "B");
    keys.push_back(std::string(2500, 'y'));
    return keys;
}

bool is_hot(const std::string& key) {
    return key == "hot-1" || key == "hot-2";
}
bool is_long(const std::string& key) { return key.size() > 100; }

// A deterministic value: the first bytes encode a global
// counter (so values are distinguishable in failure output),
// the rest is a counter-derived pattern.
std::string make_value(std::mt19937_64& rng, std::uint64_t counter,
                       std::size_t size) {
    std::string v(size, '\0');
    for (std::size_t i = 0; i < size; ++i) {
        v[i] = static_cast<char>((counter * 131 + i * 7 + (i >> 3)) &
                                 0xFF);
    }
    if (size >= 8) {
        std::memcpy(v.data(), &counter, 8);
    }
    (void)rng;
    return v;
}

std::size_t pick_value_size(std::mt19937_64& rng, bool big_key_ok) {
    const unsigned roll = static_cast<unsigned>(rng() % 100);
    if (roll < 55) return rng() % 81;                    // 0..80
    if (roll < 70) {                                    // near inline max
        static constexpr std::size_t kSizes[] = {900, 1000, 1023, 1024,
                                                 1025, 1200};
        return kSizes[rng() % 6];
    }
    if (roll < 86) {                                    // chained values
        static constexpr std::size_t kSizes[] = {2000, 4032, 5000, 9000};
        return kSizes[rng() % 4];
    }
    if (roll < 96) return 20000 + rng() % 25000;        // multi-page chains
    return big_key_ok ? 100000 : 9000;                  // rare, bounded
}

// ----------------------------------------------------------------
// The driver.
// ----------------------------------------------------------------

struct Slot {
    std::optional<Tx> tx;
    Model snapshot;
    // Staged writes: value = staged put, nullopt = staged delete.
    std::map<std::string, std::optional<std::string>> writes;
    // Keys this transaction write-locks without staging
    // anything (a delete_ that returned NotFound). Tracked
    // separately from `writes`: they carry no snapshot-view
    // semantics, only ownership to release when the slot ends.
    std::set<std::string> lock_only_keys;
    std::size_t staged_bytes = 0;
    bool active() const { return tx.has_value(); }
};

struct InstanceConfig {
    std::size_t frame_count = 128;
    std::uint64_t segment_size = 65536;
    std::uint64_t vacuum_max_pages = 64;
    std::uint64_t vacuum_max_ms = 10000;
};

struct Driver {
    std::mt19937_64 rng;
    InstanceConfig cfg;
    std::string live;             // current database path
    std::string copy;             // crash-copy path
    std::optional<Db> db;
    Model committed;
    std::array<Slot, 3> slots;
    std::map<std::string, int> owner;  // key -> slot index
    std::vector<std::string> keys;
    std::uint64_t value_counter = 0;
    long ops_until_event = 0;

    Options options() const {
        Options o;
        o.frame_count = cfg.frame_count;
        o.config_path = live + ".test.conf";
        return o;
    }

    void write_conf(const std::string& base) const {
        write_text_file(base + ".test.conf",
                        "wal.segment_size_bytes = " +
                            std::to_string(cfg.segment_size) + "\n" +
                            "checkpoint.interval_seconds = 0\n"
                            "checkpoint.wal_threshold_bytes = 0\n"
                            "vacuum.interval_seconds = 0\n"
                            "vacuum.dead_percent_threshold = 0\n"
                            "vacuum.delete_threshold = 0\n"
                            "tx.lock_wait_timeout_ms = 2000\n");
    }

    internal::LoadedConfig inner_config() const {
        internal::LoadedConfig loaded;
        loaded.config.frame_count = cfg.frame_count;
        loaded.config.checkpoint_interval_seconds = 0;
        loaded.config.checkpoint_wal_threshold_bytes = 0;
        loaded.config.vacuum_interval_seconds = 0;
        loaded.config.vacuum_dead_percent_threshold = 0;
        loaded.config.vacuum_delete_threshold = 0;
        loaded.config.vacuum_max_pages = cfg.vacuum_max_pages;
        loaded.config.vacuum_max_ms = cfg.vacuum_max_ms;
        return loaded;
    }

    void open_public() {
        auto opened = Db::open_with_options(live, options());
        if (!opened) {
            fail_here(__LINE__, "Db::open failed with error " +
                      std::to_string(static_cast<int>(
                          opened.error().error)));
            return;
        }
        db = std::move(opened).value();
    }

    // ---- model bookkeeping ----

    void release_ownership(int slot_index) {
        Slot& s = slots[slot_index];
        for (const auto& [key, _] : s.writes) owner.erase(key);
        for (const auto& key : s.lock_only_keys) owner.erase(key);
        s.writes.clear();
        s.lock_only_keys.clear();
        s.staged_bytes = 0;
    }

    void apply_commit(int slot_index) {
        Slot& s = slots[slot_index];
        for (const auto& [key, value] : s.writes) {
            if (value) {
                committed[key] = *value;
            } else {
                committed.erase(key);
            }
        }
        release_ownership(slot_index);
        ++g_commits;
    }

    void mirror_abort(int slot_index) {
        // The library rolled the transaction back (the
        // TxAborted contract); the model does the same.
        slots[slot_index].tx.reset();
        release_ownership(slot_index);
        ++g_mirrored_aborts;
    }

    // Handles an error from a write operation or a commit.
    // Returns true when the error has been dealt with and the
    // slot is inactive again: a contractual TxAborted (mirrored
    // above), or a BufferFull — which is not contractual here
    // (see the file header) and fails the run on the spot.
    bool write_error(int slot_index, const ErrorState& error) {
        if (error.error == Error::TxAborted) {
            mirror_abort(slot_index);
            return true;
        }
        if (error.error == Error::BufferFull) {
            ++g_buffer_full_failures;
            fail_here(__LINE__,
                      "unexpected BufferFull (buffer-pool "
                      "exhaustion) at seed " +
                          std::to_string(g_seed) + ", op index " +
                          std::to_string(g_op_index) +
                          ", frame_count " +
                          std::to_string(cfg.frame_count));
            slots[slot_index].tx.reset();
            release_ownership(slot_index);
            return true;
        }
        return false;
    }

    // ---- verification helpers ----

    // A full scan through a fresh transaction must equal the
    // committed model exactly.
    void verify_full_scan(Db& on, const char* where) {
        g_op_desc = where;
        auto tx = on.begin();
        FCHECK_MSG(tx.has_value(), "verify: begin failed");
        if (!tx) return;
        auto entries = tx.value().scan_range("", "");
        FCHECK_MSG(entries.has_value(), "verify: scan failed");
        if (entries) {
            std::vector<std::pair<std::string, std::string>> got;
            for (const auto& e : entries.value()) {
                got.emplace_back(e.key, string_of(e.value));
            }
            std::vector<std::pair<std::string, std::string>> want(
                committed.begin(), committed.end());
            if (got != want) {
                std::string detail = "verify: scan != model: got " +
                    std::to_string(got.size()) + " want " +
                    std::to_string(want.size());
                for (std::size_t i = 0;
                     i < std::min(got.size(), want.size()); ++i) {
                    if (got[i] != want[i]) {
                        detail += "; first diff at index " +
                                  std::to_string(i) + ": got key len " +
                                  std::to_string(got[i].first.size()) +
                                  " want key len " +
                                  std::to_string(want[i].first.size());
                        break;
                    }
                }
                fail_here(__LINE__, detail);
            }
        }
        FCHECK_MSG(tx.value().commit().has_value(),
                   "verify: commit failed");
    }

    // Opens the database at `live` as a DbInner, runs the tree
    // invariant checker, and shuts it down. The public Db must
    // already be closed.
    void check_tree(const char* where) {
        g_op_desc = where;
        auto inner = DbInner::open_existing(live, Options{}, inner_config());
        FCHECK_MSG(inner.has_value(), "checker: DbInner open failed");
        if (!inner) return;
        jomodb_test::InvariantChecker checker(*inner.value());
        if (!checker.run()) {
            fail_here(__LINE__,
                      std::string("invariant checker: ") + checker.why);
        }
        FCHECK_MSG(inner.value()->shutdown().has_value(),
                   "checker: inner shutdown failed");
    }

    // ---- operations ----

    int pick_slot(bool need_active) {
        std::vector<int> candidates;
        for (int i = 0; i < static_cast<int>(slots.size()); ++i) {
            if (slots[i].active() == need_active) candidates.push_back(i);
        }
        if (candidates.empty()) return -1;
        return candidates[rng() % candidates.size()];
    }

    std::string pick_key() {
        const unsigned roll = static_cast<unsigned>(rng() % 100);
        if (roll < 55) return keys[rng() % 48];          // small keys
        if (roll < 65) return keys[51 + rng() % 2];      // hot keys
        if (roll < 75) return keys[53 + rng() % 3];      // long keys
        return keys[rng() % keys.size()];
    }

    void op_begin() {
        const int idx = pick_slot(false);
        if (idx < 0) return;
        g_op_desc = "begin slot " + std::to_string(idx);
        auto tx = db->begin();
        if (!tx) {
            fail_here(__LINE__, "begin failed with error " + std::to_string(
                      static_cast<int>(tx.error().error)));
            return;
        }
        slots[idx].tx = std::move(tx).value();
        slots[idx].snapshot = committed;
        note_op("ok");
    }

    void op_put() {
        const int idx = pick_slot(true);
        if (idx < 0) return op_begin();
        Slot& s = slots[idx];
        // A key owned by another open transaction would block on
        // its lock; the construction forbids picking one.
        std::string key;
        for (int tries = 0; tries < 8; ++tries) {
            key = pick_key();
            const auto it = owner.find(key);
            if (it == owner.end() || it->second == idx) break;
            key.clear();
        }
        if (key.empty()) return;
        const std::size_t size = pick_value_size(rng, true);
        if (s.staged_bytes + size > 512 * 1024) return;  // stay memory-staged
        const std::string value = make_value(rng, ++value_counter, size);
        g_op_desc = "put slot " + std::to_string(idx) + " key-len " +
                    std::to_string(key.size()) + " value " +
                    std::to_string(size);
        auto put = s.tx->put(key, bytes_of(value));
        if (!put) {
            if (write_error(idx, put.error())) {
                note_op("aborted(mirrored)");
                return;
            }
            fail_here(__LINE__, "put failed with error " +
                      std::to_string(static_cast<int>(put.error().error)));
            mirror_abort(idx);
            return;
        }
        std::size_t old_size = 0;
        if (auto it = s.writes.find(key);
            it != s.writes.end() && it->second) {
            old_size = it->second->size();
        }
        if (!s.writes.count(key)) owner[key] = idx;
        s.lock_only_keys.erase(key);  // now tracked by `writes`
        s.staged_bytes = s.staged_bytes - old_size + size;
        s.writes[key] = value;
        note_op("ok");
    }

    void op_get() {
        const int idx = pick_slot(true);
        if (idx < 0) return;
        Slot& s = slots[idx];
        const std::string key = pick_key();
        g_op_desc = "get slot " + std::to_string(idx) + " key-len " +
                    std::to_string(key.size());
        // Expected: own staged write wins, else the snapshot.
        std::optional<std::string> want;
        if (auto it = s.writes.find(key); it != s.writes.end()) {
            want = it->second;
        } else if (auto it = s.snapshot.find(key);
                   it != s.snapshot.end()) {
            want = it->second;
        }
        auto got = s.tx->get(key);
        if (!got) {
            if (got.error().error == Error::NotFound) {
                FCHECK_MSG(!want.has_value(),
                           "get: NotFound but model has a value");
                note_op("NotFound");
                return;
            }
            if (write_error(idx, got.error())) return;
            fail_here(__LINE__, "get failed with error " +
                      std::to_string(static_cast<int>(got.error().error)));
            mirror_abort(idx);
            return;
        }
        FCHECK_MSG(want.has_value(), "get: value but model has none");
        if (want) {
            FCHECK_MSG(string_of(got.value()) == *want,
                       "get: value mismatch");
        }
        note_op("ok");
    }

    void op_delete() {
        const int idx = pick_slot(true);
        if (idx < 0) return;
        Slot& s = slots[idx];
        std::string key;
        for (int tries = 0; tries < 8; ++tries) {
            key = pick_key();
            const auto it = owner.find(key);
            if (it == owner.end() || it->second == idx) break;
            key.clear();
        }
        if (key.empty()) return;
        g_op_desc = "delete slot " + std::to_string(idx) + " key-len " +
                    std::to_string(key.size()) +
                    (key.size() <= 8 ? " key " + key : "");
        // The writer's-view existence rule (see the file header).
        bool exists;
        if (auto it = s.writes.find(key); it != s.writes.end()) {
            exists = it->second.has_value();
        } else {
            exists = committed.count(key) != 0;
        }
        auto deleted = s.tx->delete_(key);
        if (!deleted) {
            if (deleted.error().error == Error::NotFound) {
                FCHECK_MSG(!exists,
                           "delete: NotFound but model says it exists");
                // Nothing is staged, but the transaction took
                // the key's write lock on the way to its
                // NotFound verdict and holds it until it ends
                // (see the header): record ownership so no
                // other writer touches the key meanwhile.
                if (!s.writes.count(key)) {
                    owner[key] = idx;
                    s.lock_only_keys.insert(key);
                }
                note_op("NotFound");
                return;
            }
            if (write_error(idx, deleted.error())) return;
            fail_here(__LINE__, "delete failed with error " + std::to_string(
                      static_cast<int>(deleted.error().error)));
            mirror_abort(idx);
            return;
        }
        FCHECK_MSG(exists, "delete: succeeded but model says absent");
        if (!s.writes.count(key)) owner[key] = idx;
        s.lock_only_keys.erase(key);  // now tracked by `writes`
        s.writes[key] = std::nullopt;
        note_op("ok");
    }

    void op_scan() {
        const int idx = pick_slot(true);
        if (idx < 0) return;
        Slot& s = slots[idx];
        std::string start, end;
        switch (rng() % 6) {
            case 0: start = ""; end = ""; break;
            case 1: start = keys[rng() % 48]; end = ""; break;
            case 2: start = ""; end = keys[rng() % 48]; break;
            case 3: {
                std::size_t a = rng() % 48, b = rng() % 48;
                if (a > b) std::swap(a, b);
                start = keys[a];
                end = keys[b];
                break;
            }
            case 4: {  // reversed or equal bounds: empty result
                std::size_t a = rng() % 48, b = rng() % 48;
                if (a < b) std::swap(a, b);
                start = keys[a];
                end = keys[b];
                break;
            }
            default: {  // bounds outside the small-key range
                start = "k07x";
                end = "k09z";
                break;
            }
        }
        g_op_desc = "scan slot " + std::to_string(idx) + " [" + start +
                    ", " + end + ")";
        // Expected: snapshot overlaid with own writes, filtered.
        Model view = s.snapshot;
        for (const auto& [key, value] : s.writes) {
            if (value) {
                view[key] = *value;
            } else {
                view.erase(key);
            }
        }
        std::vector<std::pair<std::string, std::string>> want;
        for (const auto& [key, value] : view) {
            if (!start.empty() && key < start) continue;
            if (!end.empty() && key >= end) continue;
            want.emplace_back(key, value);
        }
        auto got = s.tx->scan_range(start, end);
        if (!got) {
            if (write_error(idx, got.error())) return;
            fail_here(__LINE__, "scan failed with error " + std::to_string(
                      static_cast<int>(got.error().error)));
            mirror_abort(idx);
            return;
        }
        std::vector<std::pair<std::string, std::string>> flat;
        for (const auto& e : got.value()) {
            flat.emplace_back(e.key, string_of(e.value));
        }
        note_op("ok " + std::to_string(flat.size()) + " entries");
        if (flat != want) {
            auto key_desc = [](const std::string& k) {
                return "len " + std::to_string(k.size()) + " '" +
                       k.substr(0, 12) + "'";
            };
            std::string detail = "scan: result != model: got " +
                std::to_string(flat.size()) + " want " +
                std::to_string(want.size());
            for (std::size_t i = 0;
                 i < std::min(flat.size(), want.size()); ++i) {
                if (flat[i] != want[i]) {
                    detail += "; first diff at index " +
                              std::to_string(i) + ": got key " +
                              key_desc(flat[i].first) + " want key " +
                              key_desc(want[i].first);
                    break;
                }
            }
            // If one is a prefix of the other, name the extra key.
            const bool got_longer = flat.size() > want.size();
            const auto& longer = got_longer ? flat : want;
            const auto& shorter = got_longer ? want : flat;
            bool prefix = true;
            for (std::size_t i = 0; i < shorter.size(); ++i) {
                if (shorter[i] != longer[i]) prefix = false;
            }
            if (prefix && !shorter.empty()) {
                detail += "; extra key in " +
                          std::string(got_longer ? "db" : "model") + ": " +
                          key_desc(longer[shorter.size()].first);
            }
            fail_here(__LINE__, detail);
        }
    }

    void op_commit() {
        const int idx = pick_slot(true);
        if (idx < 0) return;
        g_op_desc = "commit slot " + std::to_string(idx);
        auto committed_result = slots[idx].tx->commit();
        if (!committed_result) {
            if (write_error(idx, committed_result.error())) return;
            fail_here(__LINE__, "commit failed with error " + std::to_string(
                      static_cast<int>(committed_result.error().error)));
            mirror_abort(idx);
            return;
        }
        slots[idx].tx.reset();
        apply_commit(idx);
        note_op("ok");
    }

    void op_rollback() {
        const int idx = pick_slot(true);
        if (idx < 0) return;
        g_op_desc = "rollback slot " + std::to_string(idx);
        auto rolled = slots[idx].tx->rollback();
        FCHECK_MSG(rolled.has_value(), "rollback failed");
        slots[idx].tx.reset();
        release_ownership(idx);
        note_op("ok");
    }

    // A burst of short single-put transactions on one hot key:
    // hundreds of these across a seed are what push the key's
    // version chain through spill batch after spill batch.
    void op_hot_burst() {
        const std::string key = keys[51 + rng() % 2];
        if (owner.count(key)) return;  // owned by an open slot: skip
        const int burst = 1 + static_cast<int>(rng() % 5);
        for (int i = 0; i < burst; ++i) {
            g_op_desc = "hot burst " + key;
            auto tx = db->begin();
            FCHECK_MSG(tx.has_value(), "hot burst: begin failed");
            if (!tx) return;
            const std::string value =
                make_value(rng, ++value_counter, 16 + rng() % 49);
            auto put = tx.value().put(key, bytes_of(value));
            if (!put) {
                // No other transaction can hold this key (the
                // ownership check above, single-threaded driver),
                // so an abort here is not contractual weather.
                fail_here(__LINE__, "hot burst: put failed with error " +
                          std::to_string(static_cast<int>(
                              put.error().error)));
                return;
            }
            auto done = tx.value().commit();
            FCHECK_MSG(done.has_value(), "hot burst: commit failed");
            if (done) committed[key] = value;
        }
        note_op("ok");
    }

    void op_invalid() {
        const int idx = pick_slot(true);
        if (idx < 0) return;
        Slot& s = slots[idx];
        g_op_desc = "invalid op slot " + std::to_string(idx);
        switch (rng() % 3) {
            case 0: {
                auto put = s.tx->put("", bytes_of(std::string("v")));
                FCHECK_MSG(!put && put.error().error ==
                                       Error::InvalidArgument,
                           "put of empty key not InvalidArgument");
                break;
            }
            case 1: {
                auto got = s.tx->get("");
                FCHECK_MSG(!got && got.error().error ==
                                       Error::InvalidArgument,
                           "get of empty key not InvalidArgument");
                break;
            }
            default: {
                auto deleted = s.tx->delete_("");
                FCHECK_MSG(!deleted && deleted.error().error ==
                                           Error::InvalidArgument,
                           "delete of empty key not InvalidArgument");
                break;
            }
        }
    }

    // ---- phase events ----

    void resolve_all() {
        for (int i = 0; i < static_cast<int>(slots.size()); ++i) {
            if (!slots[i].active()) continue;
            if (rng() % 2 == 0) {
                g_op_desc = "resolve: commit slot " + std::to_string(i);
                auto done = slots[i].tx->commit();
                if (!done) {
                    if (write_error(i, done.error())) continue;
                    fail_here(__LINE__, "resolve commit failed");
                    mirror_abort(i);
                    continue;
                }
                slots[i].tx.reset();
                apply_commit(i);
            } else {
                g_op_desc = "resolve: rollback slot " + std::to_string(i);
                auto rolled = slots[i].tx->rollback();
                FCHECK_MSG(rolled.has_value(), "resolve rollback failed");
                slots[i].tx.reset();
                release_ownership(i);
            }
        }
    }

    void clear_slots() {
        for (auto& s : slots) {
            s.tx.reset();  // destructor rolls back on the original
            s.writes.clear();
            s.lock_only_keys.clear();
            s.staged_bytes = 0;
        }
        owner.clear();
    }

    void task_phase() {
        g_phase = "task";
        resolve_all();
        FCHECK_MSG(db->shutdown().has_value(), "task phase: shutdown");
        db.reset();
        {
            auto inner =
                DbInner::open_existing(live, Options{}, inner_config());
            FCHECK_MSG(inner.has_value(), "task phase: inner open");
            if (inner) {
                DbInner& in = *inner.value();
                g_op_desc = "run_task_now vacuum";
                auto vacuum = in.scheduler().run_task_now("vacuum");
                FCHECK_MSG(vacuum.has_value(),
                           "task phase: vacuum task failed");
                g_op_desc = "run_task_now checkpoint";
                auto ckpt = in.scheduler().run_task_now("checkpoint");
                FCHECK_MSG(ckpt.has_value(),
                           "task phase: checkpoint task failed");
                jomodb_test::InvariantChecker checker(in);
                if (!checker.run()) {
                    fail_here(__LINE__, std::string("invariant checker: ") +
                                            checker.why);
                }
                FCHECK_MSG(in.shutdown().has_value(),
                           "task phase: inner shutdown");
            }
        }
        open_public();
        if (db) verify_full_scan(*db, "post-task full scan");
        g_phase = "ops";
    }

    void crash_phase() {
        g_phase = "crash";
        // The copy is taken between operations, with transactions
        // possibly open: their writes are uncommitted, so the
        // copy must recover to exactly the committed model.
        cleanup(copy);
        copy_db_files(live, copy);
        {
            Options o = options();
            o.config_path = copy + ".test.conf";
            auto opened = Db::open_with_options(copy, o);
            if (!opened) {
                fail_here(__LINE__, "crash phase: copy open failed "
                          "with error " + std::to_string(static_cast<int>(
                              opened.error().error)));
            }
            if (opened) {
                verify_full_scan(opened.value(), "crash copy full scan");
                FCHECK_MSG(opened.value().shutdown().has_value(),
                           "crash phase: copy shutdown");
            }
        }
        // The invariant checker over the recovered copy.
        const std::string saved_live = live;
        live = copy;
        check_tree("crash copy checker");
        live = saved_live;
        // Abandon the original (its open transactions roll back
        // through their destructors; the internal close runs on
        // the original files only) and continue on the copy.
        clear_slots();
        db.reset();
        live = copy;
        copy = saved_live;  // the old path becomes the next scratch copy
        cleanup(copy);
        open_public();
        g_phase = "ops";
    }

    void reopen_phase() {
        g_phase = "reopen";
        resolve_all();
        FCHECK_MSG(db->shutdown().has_value(), "reopen phase: shutdown");
        db.reset();
        check_tree("reopen checker");
        open_public();
        if (db) verify_full_scan(*db, "post-reopen full scan");
        g_phase = "ops";
    }

    void phase_event() {
        g_op_desc = "phase event";
        note_op("start");
        const unsigned roll = static_cast<unsigned>(rng() % 100);
        if (roll < 45) {
            task_phase();
        } else if (roll < 75) {
            crash_phase();
        } else {
            reopen_phase();
        }
        ops_until_event = 50 + static_cast<long>(rng() % 120);
    }

    // ---- the campaign ----

    void run(long ops) {
        keys = build_key_universe();
        cleanup(live);
        cleanup(copy);
        write_conf(live);
        open_public();
        if (!db) return;
        ops_until_event = 50 + static_cast<long>(rng() % 120);
        for (long op = 0; op < ops; ++op) {
            ++g_op_index;
            if (failures > 20) return;  // fail fast, keep output sane
            if (--ops_until_event <= 0) {
                const int before = failures;
                phase_event();
                // A failed phase leaves the instance state
                // unknown; stop the seed rather than cascade.
                if (failures != before || !db) return;
                continue;
            }
            const unsigned roll = static_cast<unsigned>(rng() % 100);
            if (roll < 8) {
                op_begin();
            } else if (roll < 38) {
                op_put();
            } else if (roll < 58) {
                op_get();
            } else if (roll < 68) {
                op_delete();
            } else if (roll < 80) {
                op_scan();
            } else if (roll < 88) {
                op_commit();
            } else if (roll < 92) {
                op_rollback();
            } else if (roll < 97) {
                op_hot_burst();
            } else {
                op_invalid();
            }
        }
        // Wind down: resolve, verify, check, shut down.
        g_phase = "wind-down";
        resolve_all();
        if (db) verify_full_scan(*db, "final full scan");
        if (db) {
            FCHECK_MSG(db->shutdown().has_value(), "final shutdown");
            db.reset();
        }
        check_tree("final checker");
        cleanup(live);
        cleanup(copy);
    }
};

InstanceConfig config_for_seed(std::uint64_t seed) {
    InstanceConfig cfg;
    switch (seed % 4) {
        case 0:
            cfg.frame_count = 48;             // eviction pressure
            cfg.segment_size = 16384;         // many segments
            cfg.vacuum_max_pages = 3;         // partial vacuum rounds
            cfg.vacuum_max_ms = 5;
            break;
        case 1:
            cfg.frame_count = 128;
            cfg.segment_size = 65536;
            cfg.vacuum_max_pages = 64;
            cfg.vacuum_max_ms = 10000;
            break;
        case 2:
            cfg.frame_count = 1024;
            cfg.segment_size = 16777216;      // one big segment
            cfg.vacuum_max_pages = 100000;    // complete rounds
            cfg.vacuum_max_ms = 10000;
            break;
        default:
            cfg.frame_count = 37;             // odd, small
            cfg.segment_size = 262144;
            cfg.vacuum_max_pages = 8;
            cfg.vacuum_max_ms = 50;
            break;
    }
    return cfg;
}

std::string describe(const InstanceConfig& cfg) {
    return "frames=" + std::to_string(cfg.frame_count) +
           " segment=" + std::to_string(cfg.segment_size) +
           " vacuum_pages=" + std::to_string(cfg.vacuum_max_pages) +
           " vacuum_ms=" + std::to_string(cfg.vacuum_max_ms);
}

}  // namespace

int main(int argc, char** argv) {
    long seed_count = 12;
    long ops_per_seed = 900;
    std::uint64_t first_seed = 1;
    if (const char* env = std::getenv("JOMODB_FUZZ_OPS_SEED")) {
        first_seed = std::strtoull(env, nullptr, 10);
        seed_count = 1;
    }
    if (const char* env = std::getenv("JOMODB_FUZZ_OPS_OPS")) {
        ops_per_seed = std::strtol(env, nullptr, 10);
    }
    if (argc > 1) seed_count = std::strtol(argv[1], nullptr, 10);
    if (argc > 2) ops_per_seed = std::strtol(argv[2], nullptr, 10);
    if (argc > 3) first_seed = std::strtoull(argv[3], nullptr, 10);

    for (long s = 0; s < seed_count; ++s) {
        g_seed = first_seed + static_cast<std::uint64_t>(s);
        g_op_index = 0;
        g_phase = "prologue";
        Driver driver;
        driver.rng.seed(g_seed * 0x9E3779B97F4A7C15ull + 0xF022u);
        driver.cfg = config_for_seed(g_seed);
        g_config_desc = describe(driver.cfg);
        driver.live = scratch_path("live");
        driver.copy = scratch_path("copy");
        driver.run(ops_per_seed);
        std::printf("fuzz_ops seed %llu done (%ld commits, %ld "
                    "mirrored aborts)\n",
                    static_cast<unsigned long long>(g_seed), g_commits,
                    g_mirrored_aborts);
        g_commits = 0;
        if (failures > 20) break;
    }
    if (failures == 0) {
        std::printf("fuzz_ops_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "fuzz_ops_test: %d failure(s)\n", failures);
    return 1;
}
