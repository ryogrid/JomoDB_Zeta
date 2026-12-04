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
// The streaming API (design-mvcc/08) is driven by the same
// oracle. A finished stream_put is a put of the assembled
// bytes at the finish point; an unfinished one installs
// nothing, and destroying it (or committing over it) aborts
// the transaction, which the model mirrors as a rollback.
// stream_get binds at open to the value the model computes
// at that moment — a staged entry first (memory-resident,
// spill-resident, or the chain-resident entry a deferred
// finish leaves), else the snapshot version — and every byte
// it serves is compared against that binding. A
// stream_scan_range serves the scan result frozen at open;
// in-range writes under it, a put/delete_ of an open put
// stream's key, and any second stream open must be refused
// with InvalidArgument and change nothing, which the driver
// asserts rather than models. Spill-staged entries (the
// mechanism the deferred finish and the spill-resident read
// stand on) are made deterministic by the campaign config's
// small memory limit: a value at or above the 1 MiB spill
// granularity then always fails its budget try_charge and
// spills, so a dedicated op issues such puts, alone and as
// the first half of the staged-then-stream sequence.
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

// Streaming coverage counters, printed in the run summary:
// the evidence of which parts of design-mvcc/08 the campaign
// actually exercised.
long g_stream_put_opened = 0;
long g_stream_put_finished = 0;
long g_stream_deferred_finish = 0;
long g_stream_put_abandoned = 0;
long g_stream_put_multipage = 0;
long g_stream_get_opened = 0;
long g_stream_get_staged = 0;         // bound to an unapplied staged entry
long g_stream_get_spill = 0;          // ... a spill-resident one
long g_stream_get_chain_resident = 0; // ... a chain-resident one
long g_stream_get_chained = 0;        // bound to a snapshot chain
long g_stream_scan_opened = 0;
long g_stream_second_open_rejected = 0;
long g_stream_exclusion_rejected = 0;
long g_stream_commit_with_open = 0;
long g_crash_with_stream = 0;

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

// One open stream on a slot's transaction (design-mvcc/08:
// at most one per transaction), with the model state its
// oracle checks need. For a put stream, `assembled` is the
// full planned value — the model generates it up front and
// hands it over in chunks, exactly what the library never
// does — and `written` the bytes handed over so far. For a
// get stream, `expected` is the value bound at open and
// `served` the bytes verified so far. For a scan stream,
// `want` is the scan result frozen at open and `cursor`
// counts the entries next() has landed on; when
// `positioned`, the current entry is want[cursor - 1] and
// key_served/value_served track the incremental reads of it.
struct OpenStream {
    enum class Kind { kPut, kGet, kScan };
    Kind kind = Kind::kPut;
    std::optional<PutStream> put;
    std::string key;
    std::string assembled;
    std::size_t written = 0;
    std::optional<GetStream> get;
    std::string expected;
    std::size_t served = 0;
    std::optional<ScanStream> scan;
    std::string start, end;
    std::vector<std::pair<std::string, std::string>> want;
    std::size_t cursor = 0;
    bool positioned = false;
    bool exhausted = false;  // next() has returned false
    std::size_t key_served = 0;
    std::size_t value_served = 0;
};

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
    // The slot's open stream, if any (08's one-stream rule).
    std::optional<OpenStream> stream;
    // Per key: whether the latest staged entry is unapplied
    // (spill-staged, or deferred by the contagion rule of 07
    // section 4 — per key, deferral is sticky: once a key has
    // an unapplied entry, every later entry for it is
    // unapplied too). Drives the deferred-finish model.
    std::map<std::string, bool> key_deferred;
    // Per key: how the latest staged entry is resident, for
    // the coverage summary's stream_get classification only
    // (-1 applied, 0 memory, 1 spill, 2 chain-resident). Not
    // part of the oracle.
    std::map<std::string, int> staged_source;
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
                            "tx.lock_wait_timeout_ms = 2000\n"
                            // A limit below the 1 MiB spill
                            // granularity: a spill-granularity
                            // value's try_charge then always
                            // fails, so such values are
                            // deterministically spill-staged
                            // (07 section 5.2).
                            "memory.transaction_limit_bytes = "
                            "1000000\n");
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
        s.key_deferred.clear();
        s.staged_source.clear();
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
        // TxAborted contract); the model does the same. The
        // stream object goes first: destroying an unfinished
        // put stream runs the abort itself, and destroying
        // one whose transaction already ended is inert (08
        // section 1.2), so either order is safe — this one
        // keeps no stale stream on a recycled slot.
        slots[slot_index].stream.reset();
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
            slots[slot_index].stream.reset();
            slots[slot_index].tx.reset();
            release_ownership(slot_index);
            return true;
        }
        return false;
    }

    // Handles an error from a stream call, mirroring
    // write_error: a TxAborted is the contractual abort (the
    // stream dies with its transaction) and is mirrored; a
    // BufferFull is not contractual here and fails the run.
    // Anything else returns false and the caller fails.
    bool stream_error(int slot_index, const ErrorState& error) {
        if (error.error == Error::TxAborted) {
            mirror_abort(slot_index);
            note_op("aborted(mirrored)");
            return true;
        }
        if (error.error == Error::BufferFull) {
            ++g_buffer_full_failures;
            fail_here(__LINE__,
                      "unexpected BufferFull from a stream "
                      "operation");
            slots[slot_index].stream.reset();
            slots[slot_index].tx.reset();
            release_ownership(slot_index);
            return true;
        }
        return false;
    }

    // ---- model helpers ----

    // The value of `key` visible to the transaction: its own
    // latest staged entry when there is one (a staged delete
    // hides the key), else the snapshot. get's and
    // stream_get's resolution rule (08 section 4.1).
    std::optional<std::string> visible_value(
        const Slot& s, const std::string& key) const {
        if (auto it = s.writes.find(key); it != s.writes.end()) {
            return it->second;
        }
        if (auto it = s.snapshot.find(key); it != s.snapshot.end()) {
            return it->second;
        }
        return std::nullopt;
    }

    // The scan result over [start, end) against the
    // transaction's view (snapshot overlaid with its staged
    // writes), ascending. scan_range's result — and, computed
    // at open, a scan stream's frozen view (08 section 5.1).
    std::vector<std::pair<std::string, std::string>> scan_want(
        const Slot& s, const std::string& start,
        const std::string& end) const {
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
        return want;
    }

    // Records a staged put in the model after the caller has
    // performed the library call: ownership, the staged-byte
    // accounting of op_put, and the deferral bookkeeping.
    // `deferred` is the entry's unapplied verdict and `source`
    // its residency class for the coverage summary (-1
    // applied, 0 memory, 1 spill, 2 chain-resident).
    void model_stage_put(int idx, const std::string& key,
                         const std::string& value, bool deferred,
                         int source) {
        Slot& s = slots[idx];
        std::size_t old_size = 0;
        if (auto it = s.writes.find(key);
            it != s.writes.end() && it->second) {
            old_size = it->second->size();
        }
        if (!s.writes.count(key)) owner[key] = idx;
        s.lock_only_keys.erase(key);  // now tracked by `writes`
        s.staged_bytes = s.staged_bytes - old_size + value.size();
        s.writes[key] = value;
        s.key_deferred[key] = deferred;
        s.staged_source[key] = source;
    }

    // Whether the slot's open stream refuses a regular
    // put/delete_ of `key` (08 sections 1.2 and 5.1): the put
    // stream's own key, or any key inside a scan stream's
    // range. Read streams exclude nothing.
    bool stream_excludes(const Slot& s, const std::string& key) const {
        if (!s.stream) return false;
        if (s.stream->kind == OpenStream::Kind::kPut) {
            return s.stream->key == key;
        }
        if (s.stream->kind == OpenStream::Kind::kScan) {
            const std::string& start = s.stream->start;
            const std::string& end = s.stream->end;
            const bool empty_range =
                !start.empty() && !end.empty() && start >= end;
            return !empty_range && (start.empty() || key >= start) &&
                   (end.empty() || key < end);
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
        // An open stream may refuse this very call (08
        // sections 1.2/5.1): the refusal is asserted, never
        // modelled as a state change.
        const bool excluded = stream_excludes(s, key);
        auto put = s.tx->put(key, bytes_of(value));
        if (!put) {
            if (excluded &&
                put.error().error == Error::InvalidArgument) {
                ++g_stream_exclusion_rejected;
                note_op("refused(open stream)");
                return;
            }
            if (write_error(idx, put.error())) {
                note_op("aborted(mirrored)");
                return;
            }
            fail_here(__LINE__, "put failed with error " +
                      std::to_string(static_cast<int>(put.error().error)));
            mirror_abort(idx);
            return;
        }
        FCHECK_MSG(!excluded,
                   "put succeeded under an open stream that "
                   "should have refused it");
        // Below the spill granularity and keyed below it too,
        // this entry is memory-staged: unapplied only by the
        // contagion rule, when the key already has an
        // unapplied entry.
        const bool deferred = s.key_deferred[key];
        model_stage_put(idx, key, value, deferred, deferred ? 0 : -1);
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
        const std::optional<std::string> want = visible_value(s, key);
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
        // As in op_put: an open stream's refusal of this call
        // is asserted, never modelled.
        const bool excluded = stream_excludes(s, key);
        auto deleted = s.tx->delete_(key);
        if (excluded) {
            if (!deleted &&
                deleted.error().error == Error::InvalidArgument) {
                ++g_stream_exclusion_rejected;
                note_op("refused(open stream)");
                return;
            }
            fail_here(__LINE__,
                      "delete under an open stream was not "
                      "refused with InvalidArgument");
        }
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
        s.staged_source.erase(key);
        // key_deferred is unchanged: a staged delete is
        // unapplied exactly when the key already had an
        // unapplied entry (the contagion rule again), which
        // is the value already recorded.
        note_op("ok");
    }

    void pick_scan_bounds(std::string& start, std::string& end) {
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
    }

    void op_scan() {
        const int idx = pick_slot(true);
        if (idx < 0) return;
        Slot& s = slots[idx];
        std::string start, end;
        pick_scan_bounds(start, end);
        g_op_desc = "scan slot " + std::to_string(idx) + " [" + start +
                    ", " + end + ")";
        // Expected: snapshot overlaid with own writes, filtered.
        const std::vector<std::pair<std::string, std::string>> want =
            scan_want(s, start, end);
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
        Slot& s = slots[idx];
        g_op_desc = "commit slot " + std::to_string(idx);
        // The terminal rules for an open stream (08 section
        // 1.2): a put stream still open makes the commit an
        // abandonment — the transaction aborts and commit
        // reports TxAborted; a read stream is closed
        // implicitly and the commit proceeds.
        const bool put_open =
            s.stream && s.stream->kind == OpenStream::Kind::kPut;
        const bool read_open = s.stream && !put_open;
        auto committed_result = s.tx->commit();
        if (put_open) {
            ++g_stream_commit_with_open;
            FCHECK_MSG(!committed_result &&
                           committed_result.error().error ==
                               Error::TxAborted,
                       "commit with an open put stream did not "
                       "abort with TxAborted");
            mirror_abort(idx);
            note_op("aborted(open put stream)");
            return;
        }
        if (!committed_result) {
            if (write_error(idx, committed_result.error())) return;
            fail_here(__LINE__, "commit failed with error " + std::to_string(
                      static_cast<int>(committed_result.error().error)));
            mirror_abort(idx);
            return;
        }
        if (read_open) ++g_stream_commit_with_open;
        s.stream.reset();
        s.tx.reset();
        apply_commit(idx);
        note_op("ok");
    }

    void op_rollback() {
        const int idx = pick_slot(true);
        if (idx < 0) return;
        g_op_desc = "rollback slot " + std::to_string(idx);
        // Any open stream is discarded as part of the
        // rollback (08 section 1.2); the rollback proceeds.
        auto rolled = slots[idx].tx->rollback();
        FCHECK_MSG(rolled.has_value(), "rollback failed");
        slots[idx].stream.reset();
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

    // ---- streaming operations (design-mvcc/08) ----

    // Streamed totals straddle the representation boundaries:
    // empty, the 1,024-byte inline limit, one 4,032-byte page
    // payload, and multi-page chains up to the suite's
    // existing 100,000-byte discipline.
    std::size_t pick_stream_total() {
        const unsigned roll = static_cast<unsigned>(rng() % 100);
        if (roll < 8) return 0;
        if (roll < 28) return rng() % 101;
        if (roll < 48) {
            static constexpr std::size_t kSizes[] = {1000, 1023, 1024,
                                                     1025, 1050};
            return kSizes[rng() % 5];
        }
        if (roll < 63) {
            static constexpr std::size_t kSizes[] = {4030, 4031, 4032,
                                                     4033, 4034, 8064,
                                                     8065};
            return kSizes[rng() % 7];
        }
        if (roll < 85) return 2000 + rng() % 18001;
        return 20000 + rng() % 80001;
    }

    // One write/read chunk: from a single byte to past a page
    // payload, so chunk boundaries land everywhere relative
    // to the assembly's page boundaries.
    std::size_t pick_chunk(std::size_t remaining) {
        static constexpr std::size_t kChunks[] = {1,    3,    17,   100,
                                                  511,  1023, 1024, 1025,
                                                  4031, 4032, 4033, 7000};
        return std::min(kChunks[rng() % 12], remaining);
    }

    // An active slot for a stream operation, beginning a
    // transaction when none is active.
    int stream_slot() {
        const int idx = pick_slot(true);
        if (idx >= 0) return idx;
        op_begin();
        return pick_slot(true);
    }

    // A key no other open transaction owns (the stream_put
    // lock construction, as in op_put).
    std::string pick_stream_key(int idx) {
        std::string key;
        for (int tries = 0; tries < 8; ++tries) {
            key = pick_key();
            const auto it = owner.find(key);
            if (it == owner.end() || it->second == idx) break;
            key.clear();
        }
        return key;
    }

    void stream_put_open(int idx, const std::string& only_key = "") {
        Slot& s = slots[idx];
        const std::string key =
            only_key.empty() ? pick_stream_key(idx) : only_key;
        if (key.empty()) return;
        const std::size_t total = pick_stream_total();
        // op_put's staged-size cap; the deferred sequence
        // (which passes only_key) manages its own discipline
        // — its slot already holds a spill-sized entry by
        // construction.
        if (only_key.empty() && s.staged_bytes + total > 512 * 1024) {
            return;
        }
        g_op_desc = "stream_put slot " + std::to_string(idx) +
                    " key-len " + std::to_string(key.size()) +
                    " total " + std::to_string(total);
        auto opened = s.tx->stream_put(key);
        if (!opened) {
            if (stream_error(idx, opened.error())) return;
            fail_here(__LINE__, "stream_put failed with error " +
                      std::to_string(static_cast<int>(opened.error().error)));
            mirror_abort(idx);
            return;
        }
        OpenStream os;
        os.kind = OpenStream::Kind::kPut;
        os.key = key;
        os.assembled = make_value(rng, ++value_counter, total);
        os.put = std::move(opened).value();
        s.stream = std::move(os);
        // The key lock is taken at open (08 section 2.1): the
        // key belongs to this slot from here to the stream's
        // end, exactly as if it had staged a write. It is
        // recorded in lock_only_keys (op_delete's NotFound
        // pattern) so release_ownership frees it when the
        // slot ends without the key ever entering `writes` —
        // an abandoned, rolled-back, or commit-aborted stream
        // stages nothing.
        if (!s.writes.count(key)) {
            owner[key] = idx;
            s.lock_only_keys.insert(key);
        }
        ++g_stream_put_opened;
        if (total > 4032) ++g_stream_put_multipage;
        note_op("ok");
        stream_put_write_some(idx, 1 + static_cast<int>(rng() % 3));
    }

    // Writes up to `calls` more chunks of the slot's open put
    // stream. The caller sets g_op_desc.
    void stream_put_write_some(int idx, int calls) {
        Slot& s = slots[idx];
        if (!s.stream || s.stream->kind != OpenStream::Kind::kPut) return;
        OpenStream& os = *s.stream;
        for (int i = 0; i < calls; ++i) {
            if (os.written >= os.assembled.size()) return;
            const std::size_t n =
                pick_chunk(os.assembled.size() - os.written);
            auto written =
                os.put->write(bytes_of(os.assembled.substr(os.written, n)));
            if (!written) {
                if (stream_error(idx, written.error())) return;
                fail_here(__LINE__, "stream write failed with error " +
                          std::to_string(static_cast<int>(written.error().error)));
                mirror_abort(idx);
                return;
            }
            os.written += n;
            FCHECK_MSG(os.put->bytes_written() == os.written,
                       "stream_put: bytes_written mismatch");
        }
        note_op("ok " + std::to_string(os.written) + "/" +
                std::to_string(os.assembled.size()));
    }

    void stream_put_finish(int idx) {
        Slot& s = slots[idx];
        OpenStream& os = *s.stream;
        g_op_desc = "stream finish slot " + std::to_string(idx) +
                    " total " + std::to_string(os.assembled.size());
        // finish() ends the value: complete the assembly
        // first if the chunk draws left a remainder.
        if (os.written < os.assembled.size()) {
            stream_put_write_some(idx, 1 << 20);
            if (!s.stream) return;  // the write failed and mirrored
        }
        // The deferral verdict of 08 section 2.4, from the
        // model's per-key bookkeeping: an unapplied staged
        // entry for this key precedes the stream.
        const bool deferred = s.key_deferred[os.key];
        auto finished = os.put->finish();
        if (!finished) {
            if (stream_error(idx, finished.error())) return;
            fail_here(__LINE__, "stream finish failed with error " +
                      std::to_string(static_cast<int>(finished.error().error)));
            mirror_abort(idx);
            return;
        }
        ++g_stream_put_finished;
        if (deferred) ++g_stream_deferred_finish;
        // finish() is a put of the assembled bytes at this
        // point in the operation order (08 section 2.4): a
        // chain-resident staged entry when it deferred behind
        // an unapplied entry and overflowed, an ordinary
        // deferred entry when it deferred inline-sized, an
        // applied entry otherwise.
        const std::string key = os.key;
        const std::string value = os.assembled;
        const int source =
            deferred ? (value.size() > 1024 ? 2 : 0) : -1;
        s.stream.reset();
        model_stage_put(idx, key, value, deferred, source);
        note_op(deferred ? "ok (deferred)" : "ok");
    }

    void stream_abandon_put(int idx) {
        Slot& s = slots[idx];
        g_op_desc = "stream abandon slot " + std::to_string(idx);
        ++g_stream_put_abandoned;
        // Destroying the unfinished stream aborts the
        // transaction (08 section 1.2); a probe on the dead
        // transaction confirms the abort before the model
        // mirrors it as a rollback.
        s.stream.reset();
        auto probe = s.tx->get(keys[0]);
        FCHECK_MSG(!probe &&
                       probe.error().error == Error::TxNotActive,
                   "abandoned put stream did not abort the "
                   "transaction");
        s.tx.reset();
        release_ownership(idx);
        note_op("aborted(mirrored)");
    }

    // Opens a get stream (on `only_key` when given, else a
    // drawn key), verifies size() against the model's binding,
    // and reads the first chunks.
    void stream_get_open(int idx, const std::string& only_key = "") {
        Slot& s = slots[idx];
        const std::string key = only_key.empty() ? pick_key() : only_key;
        g_op_desc = "stream_get slot " + std::to_string(idx) +
                    " key-len " + std::to_string(key.size());
        const std::optional<std::string> want = visible_value(s, key);
        auto opened = s.tx->stream_get(key);
        if (!opened) {
            if (opened.error().error == Error::NotFound) {
                FCHECK_MSG(!want.has_value(),
                           "stream_get: NotFound but model has "
                           "a value");
                note_op("NotFound");
                return;
            }
            if (stream_error(idx, opened.error())) return;
            fail_here(__LINE__, "stream_get failed with error " +
                      std::to_string(static_cast<int>(opened.error().error)));
            mirror_abort(idx);
            return;
        }
        FCHECK_MSG(want.has_value(),
                   "stream_get: opened but model has no value");
        if (!want) {
            opened.value().close();
            return;
        }
        FCHECK_MSG(opened.value().size() == want->size(),
                   "stream_get: size() != the bound value's size");
        // Coverage classification of the bound source (08
        // section 4.1's four homes).
        ++g_stream_get_opened;
        if (auto it = s.writes.find(key);
            it != s.writes.end() && it->second && s.key_deferred[key]) {
            ++g_stream_get_staged;
            if (s.staged_source[key] == 1) ++g_stream_get_spill;
            if (s.staged_source[key] == 2) ++g_stream_get_chain_resident;
        } else if (want->size() > 1024) {
            ++g_stream_get_chained;
        }
        OpenStream os;
        os.kind = OpenStream::Kind::kGet;
        os.expected = *want;
        os.get = std::move(opened).value();
        s.stream = std::move(os);
        note_op("ok size " + std::to_string(want->size()));
        stream_get_read_some(idx, 1 + static_cast<int>(rng() % 3));
    }

    // Reads up to `calls` more chunks of the slot's open get
    // stream, verifying each against the bound value. The
    // caller sets g_op_desc.
    void stream_get_read_some(int idx, int calls) {
        Slot& s = slots[idx];
        if (!s.stream || s.stream->kind != OpenStream::Kind::kGet) return;
        OpenStream& os = *s.stream;
        std::vector<std::byte> buf(8192);
        for (int i = 0; i < calls; ++i) {
            const std::size_t want_n = 1 + rng() % buf.size();
            auto read =
                os.get->read(std::span<std::byte>(buf.data(), want_n));
            if (!read) {
                if (stream_error(idx, read.error())) return;
                fail_here(__LINE__, "stream read failed with error " +
                          std::to_string(static_cast<int>(read.error().error)));
                mirror_abort(idx);
                return;
            }
            const std::size_t n = read.value();
            const std::size_t remaining = os.expected.size() - os.served;
            FCHECK_MSG(n == std::min(want_n, remaining),
                       "stream_get: read size != min(request, "
                       "remaining)");
            if (n > remaining) return;
            FCHECK_MSG(std::memcmp(buf.data(),
                                   os.expected.data() + os.served,
                                   n) == 0,
                       "stream_get: bytes mismatch");
            os.served += n;
            if (n == 0) break;  // exhausted; later reads stay 0
        }
        note_op("ok " + std::to_string(os.served) + "/" +
                std::to_string(os.expected.size()));
    }

    void stream_scan_open(int idx) {
        Slot& s = slots[idx];
        std::string start, end;
        pick_scan_bounds(start, end);
        g_op_desc = "stream_scan slot " + std::to_string(idx) + " [" +
                    start + ", " + end + ")";
        auto opened = s.tx->stream_scan_range(start, end);
        if (!opened) {
            if (stream_error(idx, opened.error())) return;
            fail_here(__LINE__, "stream_scan_range failed with error " +
                      std::to_string(static_cast<int>(opened.error().error)));
            mirror_abort(idx);
            return;
        }
        // The view is frozen at open (08 section 5.1): the
        // model computes it now, and no later write can change
        // what the stream must serve — other transactions'
        // commits are outside the snapshot, and in-range own
        // writes are refused while the stream lives.
        OpenStream os;
        os.kind = OpenStream::Kind::kScan;
        os.start = start;
        os.end = end;
        os.want = scan_want(s, start, end);
        const std::size_t entries = os.want.size();
        os.scan = std::move(opened).value();
        s.stream = std::move(os);
        ++g_stream_scan_opened;
        // No current entry yet: the accessors must refuse.
        auto ks = s.stream->scan->key_size();
        FCHECK_MSG(!ks &&
                       ks.error().error == Error::InvalidArgument,
                   "scan key_size before the first next() not "
                   "InvalidArgument");
        note_op("ok " + std::to_string(entries) + " entries");
        stream_scan_advance(idx);
    }

    // Reads the scan stream's current entry in random chunks
    // (fully, or partly when `fully` is false — advancing
    // discards the rest). Errors are reported through
    // `failure` rather than handled here.
    void stream_scan_read_current(int idx, bool fully,
                                  std::optional<ErrorState>& failure) {
        OpenStream& os = *slots[idx].stream;
        const auto& entry = os.want[os.cursor - 1];
        std::vector<std::byte> buf(8192);
        for (int side = 0; side < 2 && !failure; ++side) {
            const std::string& want = side == 0 ? entry.first : entry.second;
            std::size_t& served = side == 0 ? os.key_served : os.value_served;
            const int calls = fully ? (1 << 20) : 1 + static_cast<int>(rng() % 2);
            for (int i = 0; i < calls; ++i) {
                if (served >= want.size()) {
                    // One past-the-end probe: must serve 0.
                    auto read = side == 0
                        ? os.scan->read_key(std::span<std::byte>(buf.data(), 16))
                        : os.scan->read_value(std::span<std::byte>(buf.data(), 16));
                    if (!read) {
                        failure = read.error();
                        return;
                    }
                    FCHECK_MSG(read.value() == 0,
                               "scan read past the end served bytes");
                    break;
                }
                const std::size_t want_n = 1 + rng() % buf.size();
                auto read = side == 0
                    ? os.scan->read_key(std::span<std::byte>(buf.data(), want_n))
                    : os.scan->read_value(std::span<std::byte>(buf.data(), want_n));
                if (!read) {
                    failure = read.error();
                    return;
                }
                const std::size_t n = read.value();
                const std::size_t remaining = want.size() - served;
                FCHECK_MSG(n == std::min(want_n, remaining),
                           "scan read size != min(request, "
                           "remaining)");
                if (n > remaining) return;
                FCHECK_MSG(std::memcmp(buf.data(), want.data() + served,
                                       n) == 0,
                           "scan streamed bytes mismatch");
                served += n;
                if (!fully) break;
            }
        }
    }

    void stream_scan_advance(int idx) {
        Slot& s = slots[idx];
        if (!s.stream || s.stream->kind != OpenStream::Kind::kScan) return;
        OpenStream& os = *s.stream;
        g_op_desc = "stream scan next slot " + std::to_string(idx);
        if (os.exhausted) {
            // next() at the end keeps returning false.
            auto again = os.scan->next();
            if (!again) {
                if (stream_error(idx, again.error())) return;
                fail_here(__LINE__, "scan next failed with error " +
                          std::to_string(static_cast<int>(again.error().error)));
                mirror_abort(idx);
                return;
            }
            FCHECK_MSG(!again.value(),
                       "scan next() past the end returned true");
            note_op("still exhausted");
            return;
        }
        auto advanced = os.scan->next();
        if (!advanced) {
            if (stream_error(idx, advanced.error())) return;
            fail_here(__LINE__, "scan next failed with error " +
                      std::to_string(static_cast<int>(advanced.error().error)));
            mirror_abort(idx);
            return;
        }
        if (!advanced.value()) {
            FCHECK_MSG(os.cursor == os.want.size(),
                       "scan stream ended before the model's "
                       "frozen view did");
            os.exhausted = true;
            os.positioned = false;
            note_op("end");
            return;
        }
        FCHECK_MSG(os.cursor < os.want.size(),
                   "scan stream returned an entry the model's "
                   "frozen view does not have");
        if (os.cursor >= os.want.size()) return;
        os.positioned = true;
        os.key_served = 0;
        os.value_served = 0;
        const auto& entry = os.want[os.cursor];
        ++os.cursor;
        auto ks = os.scan->key_size();
        auto vs = os.scan->value_size();
        FCHECK_MSG(ks && ks.value() == entry.first.size(),
                   "scan key_size mismatch");
        FCHECK_MSG(vs && vs.value() == entry.second.size(),
                   "scan value_size mismatch");
        if (!ks || !vs) return;
        std::optional<ErrorState> failure;
        stream_scan_read_current(idx, rng() % 4 != 0, failure);
        if (failure) {
            if (stream_error(idx, *failure)) return;
            fail_here(__LINE__, "scan read failed with error " +
                      std::to_string(static_cast<int>(failure->error)));
            mirror_abort(idx);
            return;
        }
        note_op("entry " + std::to_string(os.cursor) + "/" +
                std::to_string(os.want.size()));
    }

    void stream_close(int idx) {
        Slot& s = slots[idx];
        g_op_desc = "stream close slot " + std::to_string(idx);
        // Read streams close silently and leave the
        // transaction alive (08 sections 4.4/5.3); a put
        // stream is never closed this way — its endings are
        // finish() and abandonment.
        if (s.stream->kind == OpenStream::Kind::kGet) {
            s.stream->get->close();
        } else if (s.stream->kind == OpenStream::Kind::kScan) {
            s.stream->scan->close();
        }
        s.stream.reset();
        note_op("ok");
    }

    // The one-stream rule and the exclusions, forced (the
    // dispatcher also lands on them by chance through
    // op_put/op_delete): a second open of any kind is
    // InvalidArgument and changes nothing; so is a
    // put/delete_ of the put stream's key, or of an in-range
    // key under a scan stream (08 sections 1.2 and 5.1).
    void stream_probes(int idx) {
        Slot& s = slots[idx];
        OpenStream& os = *s.stream;
        g_op_desc = "stream probes slot " + std::to_string(idx);
        switch (rng() % 3) {
            case 0: {
                auto opened = s.tx->stream_get(pick_key());
                FCHECK_MSG(!opened &&
                               opened.error().error ==
                                   Error::InvalidArgument,
                           "second stream_get not refused");
                if (!opened &&
                    opened.error().error == Error::InvalidArgument) {
                    ++g_stream_second_open_rejected;
                }
                break;
            }
            case 1: {
                auto opened = s.tx->stream_scan_range("", "");
                FCHECK_MSG(!opened &&
                               opened.error().error ==
                                   Error::InvalidArgument,
                           "second stream_scan_range not refused");
                if (!opened &&
                    opened.error().error == Error::InvalidArgument) {
                    ++g_stream_second_open_rejected;
                }
                break;
            }
            default: {
                // Refused before any lock wait (08 section
                // 1.2), so even a key another slot owns is a
                // safe probe target.
                auto opened = s.tx->stream_put(pick_key());
                FCHECK_MSG(!opened &&
                               opened.error().error ==
                                   Error::InvalidArgument,
                           "second stream_put not refused");
                if (!opened &&
                    opened.error().error == Error::InvalidArgument) {
                    ++g_stream_second_open_rejected;
                }
                break;
            }
        }
        if (os.kind == OpenStream::Kind::kPut) {
            auto put = s.tx->put(os.key, bytes_of(std::string("probe")));
            FCHECK_MSG(!put &&
                           put.error().error == Error::InvalidArgument,
                       "put of the put stream's key not refused");
            if (!put && put.error().error == Error::InvalidArgument) {
                ++g_stream_exclusion_rejected;
            }
            auto del = s.tx->delete_(os.key);
            FCHECK_MSG(!del &&
                           del.error().error == Error::InvalidArgument,
                       "delete of the put stream's key not refused");
            if (!del && del.error().error == Error::InvalidArgument) {
                ++g_stream_exclusion_rejected;
            }
        } else if (os.kind == OpenStream::Kind::kScan) {
            for (const auto& key : keys) {
                if (!stream_excludes(s, key)) continue;
                if (owner.count(key) && owner[key] != idx) continue;
                auto put = s.tx->put(key, bytes_of(std::string("probe")));
                FCHECK_MSG(!put &&
                               put.error().error ==
                                   Error::InvalidArgument,
                           "in-range put under a scan stream not "
                           "refused");
                if (!put &&
                    put.error().error == Error::InvalidArgument) {
                    ++g_stream_exclusion_rejected;
                }
                break;
            }
        }
        note_op("ok");
    }

    // A put whose value is at/above the spill granularity:
    // under the campaign's memory limit its try_charge always
    // fails, so it is spill-staged and deferred (07 sections
    // 5.2/5.3) — the entry class the deferred finish and the
    // spill-resident stream_get stand on.
    void op_spill_put() {
        const int idx = pick_slot(true);
        if (idx < 0) return op_begin();
        Slot& s = slots[idx];
        if (s.staged_bytes > 65536) return;  // one big entry at a time
        const std::string key = pick_stream_key(idx);
        if (key.empty()) return;
        if (stream_excludes(s, key)) return;  // op_put's probes assert it
        const std::size_t size = 1100000 + rng() % 900001;
        const std::string value = make_value(rng, ++value_counter, size);
        g_op_desc = "spill put slot " + std::to_string(idx) +
                    " key-len " + std::to_string(key.size()) +
                    " value " + std::to_string(size);
        auto put = s.tx->put(key, bytes_of(value));
        if (!put) {
            if (write_error(idx, put.error())) {
                note_op("aborted(mirrored)");
                return;
            }
            fail_here(__LINE__, "spill put failed with error " +
                      std::to_string(static_cast<int>(put.error().error)));
            mirror_abort(idx);
            return;
        }
        model_stage_put(idx, key, value, /*deferred=*/true, /*source=*/1);
        note_op("ok");
        // Often, read the entry straight back through a
        // stream: it binds to the spill record (08 section
        // 4.1), the one binding the random key draw reaches
        // only rarely.
        if (rng() % 5 < 2 && !s.stream) stream_get_open(idx, key);
    }

    // The staged-then-stream sequence of 08 section 2.4: a
    // spill-staged put for a key (skipped when the key already
    // has an unapplied entry), then a stream_put of the same
    // key whose finish() must defer behind that entry and
    // stage chain-resident — followed, half the time, by a
    // stream_get of the key, which must serve the value from
    // that chain.
    void op_stream_deferred() {
        const int idx = stream_slot();
        if (idx < 0) return;
        Slot& s = slots[idx];
        if (s.stream) return;  // needs the slot's stream slot free
        const std::string key = pick_stream_key(idx);
        if (key.empty()) return;
        g_op_desc = "deferred stream sequence slot " +
                    std::to_string(idx);
        if (!s.key_deferred[key] && s.staged_bytes <= 65536) {
            const std::size_t size = 1100000 + rng() % 900001;
            const std::string big = make_value(rng, ++value_counter, size);
            auto put = s.tx->put(key, bytes_of(big));
            if (!put) {
                if (write_error(idx, put.error())) {
                    note_op("aborted(mirrored)");
                    return;
                }
                fail_here(__LINE__,
                          "deferred sequence: spill put failed "
                          "with error " +
                              std::to_string(static_cast<int>(
                                  put.error().error)));
                mirror_abort(idx);
                return;
            }
            model_stage_put(idx, key, big, /*deferred=*/true,
                            /*source=*/1);
        }
        if (!s.key_deferred[key]) return;  // nothing to defer behind
        stream_put_open(idx, key);
        if (!s.stream || s.stream->kind != OpenStream::Kind::kPut) {
            return;  // the open failed and mirrored, or was skipped
        }
        stream_put_write_some(idx, 1 << 20);
        if (!s.stream) return;  // a write failed and mirrored
        stream_put_finish(idx);
        if (!s.active() || s.stream) return;
        if (rng() % 2 == 0) stream_get_open(idx, key);
    }

    // The stream state machine: opens when the slot's stream
    // slot is free, otherwise drives the open stream forward
    // (writes/reads/advances, finishes, closes, abandons, and
    // the rule probes).
    void op_stream() {
        const int idx = stream_slot();
        if (idx < 0) return;
        Slot& s = slots[idx];
        if (!s.stream) {
            const unsigned roll = static_cast<unsigned>(rng() % 100);
            if (roll < 35) {
                stream_put_open(idx);
            } else if (roll < 60) {
                stream_get_open(idx);
            } else if (roll < 85) {
                stream_scan_open(idx);
            } else {
                op_stream_deferred();
            }
            return;
        }
        const unsigned roll = static_cast<unsigned>(rng() % 100);
        switch (s.stream->kind) {
            case OpenStream::Kind::kPut:
                if (roll < 45) {
                    g_op_desc = "stream write slot " + std::to_string(idx);
                    stream_put_write_some(idx, 1 + static_cast<int>(rng() % 3));
                } else if (roll < 75) {
                    stream_put_finish(idx);
                } else if (roll < 85) {
                    stream_abandon_put(idx);
                } else {
                    stream_probes(idx);
                }
                break;
            case OpenStream::Kind::kGet:
                if (roll < 55) {
                    g_op_desc = "stream read slot " + std::to_string(idx);
                    stream_get_read_some(idx, 1 + static_cast<int>(rng() % 3));
                } else if (roll < 80) {
                    stream_close(idx);
                } else {
                    stream_probes(idx);
                }
                break;
            case OpenStream::Kind::kScan:
                if (roll < 55) {
                    stream_scan_advance(idx);
                } else if (roll < 80) {
                    stream_close(idx);
                } else {
                    stream_probes(idx);
                }
                break;
        }
    }

    // ---- phase events ----

    // Ends one slot's transaction, honouring the stream
    // terminal rules of 08 section 1.2 when a stream is open:
    // an open put stream is sometimes abandoned outright
    // (destroyed, which aborts the transaction), and a commit
    // over one must report TxAborted; an open read stream is
    // closed implicitly by a commit or discarded by a
    // rollback.
    void resolve_slot(int i) {
        Slot& s = slots[i];
        if (!s.active()) return;
        if (s.stream && s.stream->kind == OpenStream::Kind::kPut &&
            rng() % 3 == 0) {
            g_op_desc = "resolve: abandon stream slot " +
                        std::to_string(i);
            ++g_stream_put_abandoned;
            s.stream.reset();  // destroying it aborts the tx
            s.tx.reset();
            release_ownership(i);
            return;
        }
        if (rng() % 2 == 0) {
            g_op_desc = "resolve: commit slot " + std::to_string(i);
            const bool put_open =
                s.stream && s.stream->kind == OpenStream::Kind::kPut;
            auto done = s.tx->commit();
            if (put_open) {
                FCHECK_MSG(!done &&
                               done.error().error == Error::TxAborted,
                           "resolve: commit with an open put "
                           "stream did not abort");
                mirror_abort(i);
                return;
            }
            if (!done) {
                if (write_error(i, done.error())) return;
                fail_here(__LINE__, "resolve commit failed");
                mirror_abort(i);
                return;
            }
            s.stream.reset();
            s.tx.reset();
            apply_commit(i);
        } else {
            g_op_desc = "resolve: rollback slot " + std::to_string(i);
            auto rolled = s.tx->rollback();
            FCHECK_MSG(rolled.has_value(), "resolve rollback failed");
            s.stream.reset();
            s.tx.reset();
            release_ownership(i);
        }
    }

    void resolve_all() {
        for (int i = 0; i < static_cast<int>(slots.size()); ++i) {
            resolve_slot(i);
        }
    }

    void clear_slots() {
        for (auto& s : slots) {
            // A put stream's destruction aborts its
            // transaction on the original; a read stream's
            // just closes it. Either way the Tx destructor
            // that follows has nothing left to decide.
            s.stream.reset();
            s.tx.reset();  // destructor rolls back on the original
            s.writes.clear();
            s.lock_only_keys.clear();
            s.key_deferred.clear();
            s.staged_source.clear();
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

    // Before a crash phase, half the time: leave a put
    // stream half-written on some slot — written past one
    // page payload, so its chain really is in the
    // publication-lag window of 08 section 3 (first page
    // published, successor allocated but not) — then flush
    // the WAL past its published pages with an unrelated
    // commit, so the frozen copy contains that window: a
    // published chain prefix whose transaction never
    // commits. Recovery on the copy must treat that
    // transaction as a loser: the key keeps its pre-stream
    // value, which the copy's full-scan verification then
    // checks like any other key.
    void arm_crash_stream() {
        if (rng() % 2 != 0) return;
        for (const auto& s : slots) {
            if (s.stream &&
                s.stream->kind == OpenStream::Kind::kPut) {
                return;  // a stream is already in flight
            }
        }
        const int idx = stream_slot();
        if (idx < 0) return;
        Slot& s = slots[idx];
        if (s.stream) return;
        const std::string key = pick_stream_key(idx);
        if (key.empty()) return;
        g_op_desc = "arm crash stream slot " + std::to_string(idx);
        auto opened = s.tx->stream_put(key);
        if (!opened) {
            if (stream_error(idx, opened.error())) return;
            fail_here(__LINE__, "arm: stream_put failed with error " +
                      std::to_string(static_cast<int>(opened.error().error)));
            mirror_abort(idx);
            return;
        }
        OpenStream os;
        os.kind = OpenStream::Kind::kPut;
        os.key = key;
        os.assembled =
            make_value(rng, ++value_counter, 20000 + rng() % 25001);
        os.put = std::move(opened).value();
        s.stream = std::move(os);
        if (!s.writes.count(key)) {
            owner[key] = idx;
            s.lock_only_keys.insert(key);
        }
        ++g_stream_put_opened;
        ++g_stream_put_multipage;
        note_op("ok");
        // Keep writing until the assembly crosses one page
        // payload: publication lags one page (08 section
        // 3.2), so only then is the first chain page
        // published with its successor allocated but
        // unpublished. Stopping at two chunks would leave
        // the whole chain unpublished in about half the
        // draws, and the frozen copy would contain no lag
        // window at all. The value (20,000+ bytes) stays
        // unfinished either way.
        while (s.stream && s.stream->written <= 4032) {
            stream_put_write_some(idx, 1);
        }
        if (!s.stream) return;
        FCHECK_MSG(s.stream->written > 4032,
                   "arm: stream did not reach the "
                   "publication-lag window");
        // An unrelated commit flushes the log past the
        // stream's published pages.
        for (const auto& candidate : keys) {
            if (owner.count(candidate)) continue;
            auto tx = db->begin();
            if (!tx) return;
            const std::string value = make_value(rng, ++value_counter, 8);
            if (!tx.value().put(candidate, bytes_of(value))) return;
            if (!tx.value().commit()) return;
            committed[candidate] = value;
            return;
        }
    }

    void crash_phase() {
        g_phase = "crash";
        // Coverage counts only a stream that truly reached
        // the publication-lag window — more than one page
        // payload written, so at least one chain page is
        // published and its successor is not (08 section
        // 3.2). A barely-started stream's chain is entirely
        // unpublished and says nothing about the window.
        for (const auto& s : slots) {
            if (s.stream &&
                s.stream->kind == OpenStream::Kind::kPut &&
                s.stream->written > 4032) {
                ++g_crash_with_stream;
                break;
            }
        }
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
            arm_crash_stream();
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
            } else if (roll < 34) {
                op_put();
            } else if (roll < 52) {
                op_get();
            } else if (roll < 61) {
                op_delete();
            } else if (roll < 71) {
                op_scan();
            } else if (roll < 78) {
                op_commit();
            } else if (roll < 82) {
                op_rollback();
            } else if (roll < 86) {
                op_hot_burst();
            } else if (roll < 88) {
                op_spill_put();
            } else if (roll < 90) {
                op_invalid();
            } else {
                op_stream();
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
    bool explicit_selection = false;
    if (const char* env = std::getenv("JOMODB_FUZZ_OPS_SEED")) {
        first_seed = std::strtoull(env, nullptr, 10);
        seed_count = 1;
        explicit_selection = true;
    }
    if (const char* env = std::getenv("JOMODB_FUZZ_OPS_OPS")) {
        ops_per_seed = std::strtol(env, nullptr, 10);
    }
    if (argc > 1) seed_count = std::strtol(argv[1], nullptr, 10);
    if (argc > 2) ops_per_seed = std::strtol(argv[2], nullptr, 10);
    if (argc > 3) first_seed = std::strtoull(argv[3], nullptr, 10);
    if (argc > 1) explicit_selection = true;

    auto run_one = [&](std::uint64_t seed) {
        g_seed = seed;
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
    };
    for (long s = 0; s < seed_count; ++s) {
        run_one(first_seed + static_cast<std::uint64_t>(s));
        if (failures > 20) break;
    }
    if (!explicit_selection && failures <= 20) {
        // Pinned regression seed, run as part of the default
        // (ctest) campaign only: seed 14's crash phase froze a
        // state whose recovery failed with Error::Corrupt — the
        // undo anchor replay materialised a historical leaf's
        // long-key descriptor through the CURRENT contents of
        // its chain page, which a runtime abort had freed and a
        // later commit had republished as a value chain. The
        // replay now groups by descriptor identity and reads a
        // chain only for a group the loser record changed.
        run_one(14);
    }
    std::printf(
        "fuzz_ops coverage: put streams %ld opened, %ld finished "
        "(%ld deferred), %ld abandoned, %ld multi-page; get "
        "streams %ld opened (%ld staged, %ld spill-resident, "
        "%ld chain-resident, %ld snapshot-chained); scan "
        "streams %ld opened; second opens refused %ld; stream "
        "exclusions refused %ld; commits over an open stream "
        "%ld; crash phases with a put stream in the "
        "publication-lag window %ld\n",
        g_stream_put_opened, g_stream_put_finished,
        g_stream_deferred_finish, g_stream_put_abandoned,
        g_stream_put_multipage, g_stream_get_opened,
        g_stream_get_staged, g_stream_get_spill,
        g_stream_get_chain_resident, g_stream_get_chained,
        g_stream_scan_opened, g_stream_second_open_rejected,
        g_stream_exclusion_rejected, g_stream_commit_with_open,
        g_crash_with_stream);
    if (failures == 0) {
        std::printf("fuzz_ops_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "fuzz_ops_test: %d failure(s)\n", failures);
    return 1;
}
