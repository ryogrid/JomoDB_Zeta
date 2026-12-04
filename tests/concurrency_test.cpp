// Phase 4 concurrency suite (09 Phase 4, decision D15). One
// binary, scenarios selected by argv (default: all):
//
//   stress     N threads run random versioned transactions over a
//              shared key space with abort retries. Snapshot
//              isolation (design-mvcc/01) is checked via per-key
//              version counters embedded in the values: every
//              committed write to a key carries counter = (counter
//              it read from its snapshot) + 1. Two writers that read
//              the same snapshot mint the same counter — that is
//              write skew at the application level, permitted by
//              the design — so counters are NOT expected to be
//              exactly {1..N}; the witnesses are: every observed
//              read names a (counter, writer) pair present in the
//              key's committed history (no dirty reads), every
//              committed write's read basis — the pair its counter
//              was computed from — is itself in the key's
//              committed history at an earlier put order (or is
//              (0, 0), the absent key), and the final content
//              equals the model derived from the committed
//              history alone (each key's value is its last
//              committed write in put order). The tree invariant
//              checker must pass afterwards.
//   contention A long-lived writer holding a hot key: readers
//              read past it from their snapshots without waiting
//              (wall-clock bounded), writers wait for its lock and
//              proceed once it commits, and disjoint keys proceed
//              throughout; then a hot-key hammering phase asserts
//              commits keep progressing across consecutive
//              batches (no livelock).
//   storm      Buffer-pool fetch storm: frame_count = 8 against a
//              working set of thousands of keys, many threads
//              fetching/evicting concurrently; final content must
//              equal the committed-history model.
//   logmt      The log manager under concurrent appenders and
//              flushers with a tiny buffer (constant spills and
//              claim writes): the watermark invariant
//              flushed <= written <= next is sampled throughout,
//              and the WAL file must end up exactly the
//              concatenation of the appended records in LSN order
//              (the Phase 3 claim-discipline leftover, closed here).
//
// Plain main() + checks, std only, in the style of the other
// suites. Worker threads never CHECK directly; they record
// failures through fail() and the main thread reports.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <mutex>
#include <optional>
#include <random>
#include <string>
#include <thread>
#include <utility>
#include <vector>

#include <fcntl.h>
#include <unistd.h>

#include "core/db_inner.hpp"
#include "storage/disk_manager.hpp"
#include "storage/file.hpp"
#include "jomodb/jomodb.hpp"
#include "wal/log_manager.hpp"
#include "tree/tree.hpp"
#include "tree_checker.hpp"
#include "test_cleanup.hpp"

namespace {

using namespace jomodb;

std::atomic<int> failures{0};
std::mutex print_mutex;

void fail(const std::string& msg) {
    std::lock_guard<std::mutex> lock(print_mutex);
    std::fprintf(stderr, "FAIL: %s\n", msg.c_str());
    failures.fetch_add(1);
}

#define CHECK(cond)                                                     \
    do {                                                                \
        if (!(cond)) {                                                  \
            fail(std::string(__FILE__) + ":" + std::to_string(__LINE__) \
                 + ": " #cond);                                         \
        }                                                               \
    } while (0)

std::string scratch_path(const char* name) {
    return "/tmp/jomodb-concurrency-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    jomodb_test::remove_db_files(base);
}

// ------------------------------------------------------------------
// Versioned values: 24 bytes — counter (u64 LE), writer (u64 LE),
// a tombstone flag byte, then payload bytes all equal to
// counter & 0xFF, so a torn or foreign value is recognisable on
// decode. A delete is executed as a real Tx::delete_ followed by
// a tombstone put in the same transaction: the tombstone carries
// the key's counter forward, so the per-key counter sequence
// survives deletion (a recreated key must not restart at 1 —
// that would mint a (counter, writer) pair indistinguishable
// from the deleted incarnation's). The model treats a tombstone
// as the key's physical value; "logically absent" is the flag.
// ------------------------------------------------------------------

constexpr std::size_t kValueSize = 24;

std::vector<std::byte> encode_value(std::uint64_t counter,
                                    std::uint64_t writer,
                                    bool deleted = false) {
    std::vector<std::byte> v(kValueSize);
    std::memcpy(v.data(), &counter, 8);
    std::memcpy(v.data() + 8, &writer, 8);
    v[16] = static_cast<std::byte>(deleted ? 1 : 0);
    for (std::size_t i = 17; i < kValueSize; ++i) {
        v[i] = static_cast<std::byte>(counter & 0xFF);
    }
    return v;
}

struct Decoded {
    std::uint64_t counter;
    std::uint64_t writer;
    bool deleted;
};

std::optional<Decoded> decode_value(const std::vector<std::byte>& v) {
    if (v.size() != kValueSize) return std::nullopt;
    Decoded d;
    std::memcpy(&d.counter, v.data(), 8);
    std::memcpy(&d.writer, v.data() + 8, 8);
    if (v[16] != static_cast<std::byte>(0) &&
        v[16] != static_cast<std::byte>(1)) {
        return std::nullopt;
    }
    d.deleted = v[16] == static_cast<std::byte>(1);
    for (std::size_t i = 17; i < kValueSize; ++i) {
        if (v[i] != static_cast<std::byte>(d.counter & 0xFF)) {
            return std::nullopt;
        }
    }
    return d;
}

// ------------------------------------------------------------------
// Committed history: the ground truth the final state is checked
// against. Workers append a transaction's writes and read
// observations only after its commit succeeds.
// ------------------------------------------------------------------

struct WriteRec {
    std::uint64_t counter;
    bool deleted;
    std::uint64_t writer;
    // Global order of the put that created this version,
    // assigned by the engine from a shared atomic counter the
    // moment the put succeeds. Same-key puts are serialised by
    // the key lock, so among a key's committed writes the
    // largest put_seq is the chain head — the value a fresh
    // reader sees. (Seed writes recorded outside the engine
    // keep the default 0: they precede every engine write.)
    std::uint64_t put_seq = 0;
    // Read basis: the (counter, writer) pair of the version
    // this write's counter was computed from — the version the
    // writer's snapshot showed it for the key, from the same
    // read that supplied the counter (the writer mints
    // counter = read_counter + 1). (0, 0) when the snapshot
    // showed the key absent. The engine fills these in from
    // its per-attempt read state; writes recorded outside the
    // engine (seeds, the contention part-1 history) keep the
    // (0, 0) default.
    std::uint64_t read_counter = 0;
    std::uint64_t read_writer = 0;
};

struct ReadRec {
    std::string key;
    std::uint64_t counter;  // 0 = the key was absent
    std::uint64_t writer;   // writer of the value read (the
                            // attempt's own id for a read served
                            // from its pending write); 0 = absent
};

struct History {
    std::mutex mutex;
    std::map<std::string, std::vector<WriteRec>> writes;
    std::vector<ReadRec> reads;

    void record_commit(std::vector<std::pair<std::string, WriteRec>> ws,
                       std::vector<ReadRec> rs) {
        std::lock_guard<std::mutex> lock(mutex);
        for (auto& [key, w] : ws) writes[key].push_back(w);
        for (auto& r : rs) reads.push_back(std::move(r));
    }
};

// Verifies the snapshot-isolation witnesses and derives the
// model. Per key: every counter lies in
// [1, number of committed writes to the key] — a counter is
// (a counter the writer's snapshot showed it) + 1, and the
// snapshot showed only committed writes. And every committed
// write's read basis — the (counter, writer) pair of the
// version its counter was computed from — appears in the
// key's committed history at a smaller put_seq, or is (0, 0),
// the read of an absent key: a write can only mint counter
// c + 1 from a version that was genuinely committed before
// the writer read it (no invented bases, and no bases taken
// from data that never committed).
//
// (counter, writer) pairs are NOT required to be unique per
// key, and deliberately so. Historically a Put acted on the
// latest state of the key, not on the writer's snapshot
// (the writer's-view table in section 5.3): a writer whose
// lock wait spanned another writer's commit superseded the
// new head with a value computed from its older snapshot —
// interposition — so the visible counter could move
// backwards and a (counter, writer) pair could repeat in a
// key's history. First-committer-wins (01 section 6; OD-5
// as decided 2026-12-04) has since removed interposition:
// such a writer now aborts and its retry re-reads the new
// head. The witnesses below are unchanged: they were chosen
// as the sound forms under the weaker semantics, and they
// remain sound — and sufficient — under the stronger one.
// Pair uniqueness would
// witness a stronger property than the design provides; the
// read-basis witness above is the sound per-write form.
// Counters may also repeat across writers: two writers that
// read the same snapshot both mint counter c + 1 (write
// skew at the application level, permitted by
// design-mvcc/01 section 2), so the old SS2PL exactness —
// committed counters exactly {1..N} — does NOT hold here
// and is not checked. Every read a committed
// transaction made that returned a value observed a (counter,
// writer) pair that is in the key's committed history — not
// merely a counter below the committed maximum, so a read of a
// value written by a transaction that never committed (or
// aborted) fails even when its counter coincidentally exists in
// the committed set under a different writer (no dirty reads).
// A read that observed absence (counter 0) has no pair to
// check: absence is the initial state, and under snapshot
// isolation it is also the correct observation for any key
// first committed after the reader's snapshot. The model value
// of a key is its committed write with the largest put_seq —
// the chain head (a tombstone if that write was a delete).
std::map<std::string, std::optional<std::vector<std::byte>>>
check_history_and_model(History& history, const char* where) {
    std::map<std::string, std::optional<std::vector<std::byte>>> model;
    for (auto& [key, ws] : history.writes) {
        const WriteRec* last = nullptr;
        for (const auto& w : ws) {
            if (w.counter < 1 || w.counter > ws.size()) {
                fail(std::string(where) + ": key " + key +
                     " committed counter " +
                     std::to_string(w.counter) + " outside [1, " +
                     std::to_string(ws.size()) + "]");
            }
            if (!last || w.put_seq > last->put_seq) last = &w;
            // Read-basis witness (see the header note for why
            // this replaces pair uniqueness): the version this
            // write's counter was computed from must itself be
            // a committed write to the key, put earlier. A
            // (0, 0) basis is the read of an absent key and
            // needs no history entry.
            if (w.read_counter == 0 && w.read_writer == 0) {
                continue;
            }
            bool basis_present = false;
            for (const auto& b : ws) {
                if (b.put_seq < w.put_seq &&
                    b.counter == w.read_counter &&
                    b.writer == w.read_writer) {
                    basis_present = true;
                    break;
                }
            }
            if (!basis_present) {
                fail(std::string(where) + ": key " + key +
                     " committed write (counter " +
                     std::to_string(w.counter) + ", writer " +
                     std::to_string(w.writer) +
                     ") has read basis (counter " +
                     std::to_string(w.read_counter) + ", writer " +
                     std::to_string(w.read_writer) +
                     ") that appears nowhere in the key's "
                     "committed history at a smaller put_seq");
            }
        }
        // The physical value is the last-put write's encoding —
        // a tombstone when that write was a delete (the key is
        // then logically absent but physically present).
        if (last) {
            model[key] =
                encode_value(last->counter, last->writer, last->deleted);
        } else {
            model[key] = std::nullopt;
        }
    }
    // The exact read witness: every value-returning read observed
    // a (counter, writer) pair present in the key's committed
    // history.
    std::map<std::string,
             std::vector<std::pair<std::uint64_t, std::uint64_t>>>
        committed_pairs;
    for (auto& [key, ws] : history.writes) {
        auto& pairs = committed_pairs[key];
        for (const auto& w : ws) pairs.emplace_back(w.counter, w.writer);
        std::sort(pairs.begin(), pairs.end());
    }
    for (const auto& r : history.reads) {
        if (r.counter == 0) continue;  // absence: see header note
        const auto it = committed_pairs.find(r.key);
        const std::pair<std::uint64_t, std::uint64_t> observed{
            r.counter, r.writer};
        if (it == committed_pairs.end() ||
            !std::binary_search(it->second.begin(), it->second.end(),
                                observed)) {
            fail(std::string(where) + ": read of " + r.key +
                 " observed (counter " + std::to_string(r.counter) +
                 ", writer " + std::to_string(r.writer) +
                 ") which is not in the key's committed history");
        }
    }
    return model;
}

// Compares a full scan (list of key/value pairs, ascending)
// against the model exactly.
void check_scan_equals_model(
    const std::vector<std::pair<std::string, std::vector<std::byte>>>& scan,
    const std::map<std::string, std::optional<std::vector<std::byte>>>&
        model,
    const char* where) {
    std::size_t present = 0;
    for (const auto& [key, value] : model) {
        if (value) ++present;
    }
    if (scan.size() != present) {
        fail(std::string(where) + ": scan returned " +
             std::to_string(scan.size()) + " entries, model has " +
             std::to_string(present));
        // Identify the divergence before returning.
        std::map<std::string, std::vector<std::byte>> scan_map;
        for (const auto& [k, v] : scan) scan_map[k] = v;
        for (const auto& [key, value] : model) {
            if (value && !scan_map.count(key)) {
                fail(std::string(where) + ": key missing from scan: " +
                     key);
            }
        }
        for (const auto& [key, value] : scan_map) {
            const auto it = model.find(key);
            if (it == model.end() || !it->second) {
                fail(std::string(where) + ": scan has extra key: " + key);
            }
        }
        return;
    }
    std::size_t i = 0;
    for (const auto& [key, value] : model) {
        if (!value) continue;
        if (scan[i].first != key) {
            fail(std::string(where) + ": scan key mismatch at " +
                 std::to_string(i) + ": got " + scan[i].first +
                 ", model " + key);
            return;
        }
        if (scan[i].second != *value) {
            auto got_d = decode_value(scan[i].second);
            auto want_d = decode_value(*value);
            fail(std::string(where) + ": value mismatch for " + key +
                 ": got counter " +
                 (got_d ? std::to_string(got_d->counter)
                        : std::string("?")) +
                 " writer " +
                 (got_d ? std::to_string(got_d->writer)
                        : std::string("?")) +
                 ", model counter " +
                 (want_d ? std::to_string(want_d->counter)
                         : std::string("?")) +
                 " writer " +
                 (want_d ? std::to_string(want_d->writer)
                         : std::string("?")));
            return;
        }
        ++i;
    }
}

// Runs the invariant checker against a reopened DbInner for the
// database at `path` (the Db must already be closed), and compares
// a raw tree scan against the model as well.
void check_tree_after_reopen(
    const std::string& path,
    const std::map<std::string, std::optional<std::vector<std::byte>>>&
        model,
    const char* where) {
    auto inner = DbInner::open_existing(path, Options{.frame_count = 64});
    CHECK(inner.has_value());
    if (!inner) return;
    jomodb_test::InvariantChecker checker(*inner.value());
    if (!checker.run()) {
        fail(std::string(where) + ": invariant checker: " + checker.why);
    }
    Tree tree(*inner.value());
    auto scanned = tree.scan_latest("", "");
    CHECK(scanned.has_value());
    if (scanned) {
        std::vector<std::pair<std::string, std::vector<std::byte>>> flat;
        for (auto& e : scanned.value()) {
            flat.emplace_back(e.key, e.value);
        }
        check_scan_equals_model(flat, model, where);
    }
    CHECK(inner.value()->shutdown().has_value());
}

// ------------------------------------------------------------------
// The versioned-transaction engine shared by the stress, storm
// and contention-hammer workloads.
// ------------------------------------------------------------------

struct Engine {
    Db& db;
    History& history;
    std::atomic<long> commits{0};
    std::atomic<long> aborts{0};
    // The global put order behind WriteRec::put_seq (see its
    // comment): fetch_add'ed the moment a version-creating put
    // succeeds.
    std::atomic<std::uint64_t> next_put_seq{1};

    // One transaction attempt. Returns true if it committed; false
    // if it aborted (TxAborted / BufferFull) and may be retried.
    // Any other error is a test failure. `pick_key` returns the
    // next key to touch; ops are 1..max_ops of get/put/delete/scan
    // in the given mix (percentages).
    bool attempt(std::mt19937_64& rng, std::uint64_t writer,
                 const std::function<std::string()>& pick_key,
                 int max_ops, int scan_pct, int del_pct, int put_pct,
                 const std::function<std::string()> & pick_scan_start,
                 int scan_span) {
        auto begun = db.begin();
        if (!begun) {
            fail("Db::begin failed");
            return false;
        }
        Tx tx = std::move(begun).value();
        // Per-attempt local state, published to the history only
        // if the commit succeeds. read_counter is the counter of
        // the value last seen for the key (0 = never existed);
        // read_writer is the writer of that value (0 = absent);
        // together they are the read basis a write to the key
        // mints its counter from. read_live says whether that
        // value is a live (non-tombstone) one.
        std::map<std::string, std::uint64_t> read_counter;
        std::map<std::string, std::uint64_t> read_writer;
        std::map<std::string, bool> read_live;
        std::map<std::string, WriteRec> pending;
        std::vector<ReadRec> my_reads;

        auto read_key = [&](const std::string& key) -> std::optional<bool> {
            // Returns nullopt on abort-worthy error.
            if (pending.count(key)) {
                read_counter[key] = pending[key].counter;
                read_writer[key] = writer;
                read_live[key] = !pending[key].deleted;
                my_reads.push_back(
                    ReadRec{key, read_counter[key], writer});
                return true;
            }
            auto got = tx.get(key);
            if (!got) {
                if (got.error().error == Error::NotFound) {
                    read_counter[key] = 0;
                    read_writer[key] = 0;
                    read_live[key] = false;
                    my_reads.push_back(ReadRec{key, 0, 0});
                    return true;
                }
                if (got.error().error != Error::TxAborted &&
                    got.error().error != Error::BufferFull) {
                    fail(std::string("get error: ") +
                         to_string(got.error().error));
                }
                return std::nullopt;  // aborted; the caller retries
            }
            auto decoded = decode_value(got.value());
            if (!decoded) {
                fail("undecodable value at " + key);
                return std::nullopt;
            }
            read_counter[key] = decoded->counter;
            read_writer[key] = decoded->writer;
            read_live[key] = !decoded->deleted;
            my_reads.push_back(
                ReadRec{key, decoded->counter, decoded->writer});
            return true;
        };

        const int ops = 1 + static_cast<int>(rng() % max_ops);
        for (int op = 0; op < ops; ++op) {
            const int roll = static_cast<int>(rng() % 100);
            if (roll < scan_pct) {
                const std::string start = pick_scan_start();
                // End bound: start's prefix with the last digit
                // bumped is workload-specific; the engine instead
                // scans [start, start + span) by constructing the
                // end from the numeric suffix when possible. The
                // workloads use fixed-width numeric keys, so:
                std::string end = start;
                // span is expressed in key-index units by the
                // workload's pick_scan_start companion; here we use
                // a plain string end supplied via scan_span as an
                // index delta on the trailing number.
                {
                    // Extract trailing number, add span, reformat.
                    std::size_t pos = end.size();
                    while (pos > 0 && end[pos - 1] >= '0' &&
                           end[pos - 1] <= '9') {
                        --pos;
                    }
                    if (pos < end.size()) {
                        const long idx = std::stol(end.substr(pos));
                        const std::string num =
                            std::to_string(idx + scan_span);
                        const std::size_t width = end.size() - pos;
                        end = end.substr(0, pos) +
                              std::string(width - std::min(width, num.size()),
                                          '0') +
                              num;
                    }
                }
                auto scanned = tx.scan_range(start, end);
                if (!scanned) {
                    if (scanned.error().error == Error::TxAborted ||
                        scanned.error().error == Error::BufferFull) {
                        return false;
                    }
                    fail(std::string("scan_range error: ") +
                         to_string(scanned.error().error));
                    return false;
                }
                std::string prev;
                for (auto& e : scanned.value()) {
                    if (e.key < start || (!end.empty() && e.key >= end)) {
                        fail("scan entry out of range: " + e.key);
                        return false;
                    }
                    if (!prev.empty() && !(prev < e.key)) {
                        fail("scan entries not ascending");
                        return false;
                    }
                    prev = e.key;
                    auto decoded = decode_value(e.value);
                    if (!decoded) {
                        fail("undecodable scan value at " + e.key);
                        return false;
                    }
                    my_reads.push_back(ReadRec{
                        e.key, decoded->counter, decoded->writer});
                }
                continue;
            }
            const std::string key = pick_key();
            if (roll < scan_pct + del_pct) {
                // Delete: only of a key this attempt has not
                // already written (one write per key per attempt
                // keeps the counter protocol exact), and only of a
                // live key. The delete itself is a real Tx::delete_;
                // a tombstone put in the same transaction carries
                // the counter forward (see the value-format note).
                if (pending.count(key)) continue;
                if (!read_counter.count(key)) {
                    auto r = read_key(key);
                    if (!r) return false;
                }
                if (!read_live[key]) continue;  // absent/tombstone: skip
                auto del = tx.delete_(key);
                if (!del) {
                    if (del.error().error == Error::TxAborted ||
                        del.error().error == Error::BufferFull) {
                        return false;
                    }
                    if (del.error().error == Error::NotFound) {
                        // The latest state's head is already
                        // deleted (a concurrent delete committed
                        // first): the delete's goal is met; skip
                        // the op without recording a write.
                        continue;
                    }
                    fail(std::string("delete_ error: ") +
                         to_string(del.error().error));
                    return false;
                }
                const std::uint64_t next = read_counter[key] + 1;
                auto tomb = tx.put(key, encode_value(next, writer,
                                                     /*deleted=*/true));
                if (!tomb) {
                    if (tomb.error().error == Error::TxAborted ||
                        tomb.error().error == Error::BufferFull) {
                        return false;
                    }
                    fail(std::string("tombstone put error: ") +
                         to_string(tomb.error().error));
                    return false;
                }
                pending[key] = WriteRec{next, true, writer,
                                        next_put_seq.fetch_add(1),
                                        read_counter[key],
                                        read_writer[key]};
            } else if (roll < scan_pct + del_pct + put_pct) {
                if (pending.count(key)) continue;  // one write per key
                if (!read_counter.count(key)) {
                    auto r = read_key(key);
                    if (!r) return false;
                }
                const std::uint64_t next = read_counter[key] + 1;
                auto put = tx.put(key, encode_value(next, writer));
                if (!put) {
                    if (put.error().error == Error::TxAborted ||
                        put.error().error == Error::BufferFull) {
                        return false;
                    }
                    fail(std::string("put error: ") +
                         to_string(put.error().error));
                    return false;
                }
                pending[key] = WriteRec{next, false, writer,
                                        next_put_seq.fetch_add(1),
                                        read_counter[key],
                                        read_writer[key]};
            } else {
                auto r = read_key(key);
                if (!r) return false;
            }
        }
        auto committed = tx.commit();
        if (!committed) {
            if (committed.error().error == Error::TxAborted ||
                committed.error().error == Error::BufferFull) {
                return false;
            }
            fail(std::string("commit error: ") +
                 to_string(committed.error().error));
            return false;
        }
        std::vector<std::pair<std::string, WriteRec>> ws;
        for (auto& [key, w] : pending) ws.emplace_back(key, w);
        history.record_commit(std::move(ws), std::move(my_reads));
        commits.fetch_add(1);
        return true;
    }

    // Runs `txs` transactions with retries; an attempt that aborts
    // (a deadlock victim or a lock-wait timeout under the waiting
    // lock manager of design-mvcc/02) is retried as a whole.
    // `max_tries` bounds the retries per transaction (a transaction
    // that exceeds it is reported starved); 0 means unbounded. The
    // stress and storm workloads keep the bound — with their wide
    // key spaces, starvation would signal a liveness bug. The
    // contention hammer passes 0: on a handful of hot keys every
    // attempt queues on the same key locks, so an unlucky thread
    // can legitimately lose many consecutive races (victim
    // selection, timeouts) while the system as a whole progresses
    // — and system progress, counted per window, is exactly what
    // the hammer asserts.
    void run_txs(std::mt19937_64& rng, std::uint64_t writer, int txs,
                 const std::function<std::string()>& pick_key, int max_ops,
                 int scan_pct, int del_pct, int put_pct,
                 const std::function<std::string()>& pick_scan_start,
                 int scan_span, int max_tries = 2000) {
        for (int i = 0; i < txs; ++i) {
            for (int tries = 0;; ++tries) {
                if (attempt(rng, writer, pick_key, max_ops, scan_pct,
                            del_pct, put_pct, pick_scan_start, scan_span)) {
                    break;
                }
                aborts.fetch_add(1);
                if (max_tries > 0 && tries > max_tries) {
                    fail("transaction starved after 2000 retries");
                    return;
                }
                if (tries % 64 == 63) std::this_thread::yield();
            }
        }
    }
};

std::string numbered_key(const char* prefix, long idx, int width) {
    char buf[64];
    std::snprintf(buf, sizeof buf, "%s%0*ld", prefix, width, idx);
    return buf;
}

// Opens a Db at a fresh scratch path (creating it).
Db open_fresh(const std::string& path, std::size_t frames) {
    cleanup(path);
    auto opened = Db::open_with_options(path, Options{.frame_count = frames});
    CHECK(opened.has_value());
    return std::move(opened).value();
}

// Validates the history and compares a full scan through the
// public API on the live Db against the derived model.
void check_live_scan(Db& db, History& history, const char* where) {
    auto model = check_history_and_model(history, where);
    auto begun = db.begin();
    CHECK(begun.has_value());
    if (!begun) return;
    Tx tx = std::move(begun).value();
    auto scanned = tx.scan_range("", "");
    CHECK(scanned.has_value());
    if (scanned) {
        std::vector<std::pair<std::string, std::vector<std::byte>>> flat;
        for (auto& e : scanned.value()) flat.emplace_back(e.key, e.value);
        check_scan_equals_model(flat, model, where);
    }
    CHECK(tx.rollback().has_value());
}

// ------------------------------------------------------------------
// Scenario: stress
// ------------------------------------------------------------------

int g_stress_txs_per_thread = 250;

void scenario_stress() {
    const std::string path = scratch_path("stress");
    constexpr int kThreads = 8;
    constexpr int kKeys = 96;
    History history;
    Db db = open_fresh(path, kDefaultFrameCount);
    Engine engine{db, history};

    std::vector<std::thread> threads;
    for (int t = 0; t < kThreads; ++t) {
        threads.emplace_back([&, t] {
            std::mt19937_64 rng(0x5eed + t * 7919);
            auto pick_key = [&] {
                return numbered_key("s-", static_cast<long>(rng() % kKeys),
                                    3);
            };
            auto pick_scan = [&] {
                return numbered_key(
                    "s-", static_cast<long>(rng() % (kKeys - 12)), 3);
            };
            engine.run_txs(rng, static_cast<std::uint64_t>(t + 1),
                           g_stress_txs_per_thread, pick_key,
                           /*max_ops=*/4, /*scan_pct=*/15, /*del_pct=*/10,
                           /*put_pct=*/35, pick_scan, /*scan_span=*/12);
        });
    }
    for (auto& th : threads) th.join();

    std::printf("stress: %ld commits, %ld aborted attempts\n",
                engine.commits.load(), engine.aborts.load());
    CHECK(engine.commits.load() ==
          static_cast<long>(kThreads) * g_stress_txs_per_thread);

    auto model = check_history_and_model(history, "stress");
    {
        auto begun = db.begin();
        CHECK(begun.has_value());
        Tx tx = std::move(begun).value();
        auto scanned = tx.scan_range("", "");
        CHECK(scanned.has_value());
        if (scanned) {
            std::vector<std::pair<std::string, std::vector<std::byte>>> flat;
            for (auto& e : scanned.value()) {
                flat.emplace_back(e.key, e.value);
            }
            check_scan_equals_model(flat, model, "stress live");
        }
        CHECK(tx.rollback().has_value());
    }
    CHECK(db.shutdown().has_value());
    check_tree_after_reopen(path, model, "stress reopened");
    cleanup(path);
}

// ------------------------------------------------------------------
// Scenario: contention
// ------------------------------------------------------------------

void scenario_contention() {
    const std::string path = scratch_path("contention");
    Db db = open_fresh(path, kDefaultFrameCount);
    History history;  // covers both parts; checked at the end

    // Part 1: a long-lived writer holds the hot key. Under the
    // MVCC read path (design-mvcc/01 section 6) readers never
    // wait for it — they read their snapshot, in which the
    // holder's uncommitted version does not exist — while
    // writers wait on its key lock (strict 2PL, design-mvcc/02)
    // and proceed in turn once it commits: the first waiter's
    // snapshot predates the holder's commit, so
    // first-committer-wins aborts its first attempt and it
    // retries under a fresh snapshot (the pattern 01 section
    // 6 prescribes); later writers begin after the previous
    // commit and proceed directly. Disjoint keys proceed
    // throughout.
    auto holder_begin = db.begin();
    CHECK(holder_begin.has_value());
    Tx holder = std::move(holder_begin).value();
    CHECK(holder.put("hot", encode_value(1, 999)).has_value());

    std::atomic<long> max_read_us{0};
    std::atomic<int> prompt_reads{0};
    std::atomic<int> ready{0};
    std::atomic<int> turn{0};
    std::atomic<int> hot_done{0};
    {
        std::vector<std::thread> workers;
        for (int t = 0; t < 4; ++t) {
            workers.emplace_back([&, t] {
                const std::string cold =
                    numbered_key("cold-", t, 1);
                for (int i = 0; i < 25; ++i) {
                    const auto t0 = std::chrono::steady_clock::now();
                    auto begun = db.begin();
                    if (!begun) {
                        fail("contention: begin failed");
                        return;
                    }
                    Tx tx = std::move(begun).value();
                    // The holder's version is uncommitted: the
                    // snapshot read answers NotFound, promptly —
                    // it takes no lock and never waits.
                    auto got = tx.get("hot");
                    if (got || got.error().error != Error::NotFound) {
                        fail("contention: hot-key read did not "
                             "answer NotFound from its snapshot");
                        return;
                    }
                    const auto t1 = std::chrono::steady_clock::now();
                    const long us =
                        std::chrono::duration_cast<
                            std::chrono::microseconds>(t1 - t0)
                            .count();
                    long prev = max_read_us.load();
                    while (prev < us &&
                           !max_read_us.compare_exchange_weak(prev, us)) {
                    }
                    prompt_reads.fetch_add(1);
                    if (!tx.commit()) {
                        fail("contention: reader commit failed");
                        return;
                    }
                    // Disjoint key: proceeds immediately.
                    auto begun2 = db.begin();
                    if (!begun2) {
                        fail("contention: begin (cold) failed");
                        return;
                    }
                    Tx tx2 = std::move(begun2).value();
                    auto cold_got = tx2.get(cold);
                    if (cold_got && cold_got.error().error != Error::NotFound) {
                        fail("contention: cold-key get failed");
                        return;
                    }
                    if (!tx2.commit()) {
                        fail("contention: cold-key commit failed");
                        return;
                    }
                }
                // The hot write, in turn order so the committed
                // history's put order is deterministic: it waits
                // on the holder's lock (and then on each earlier
                // worker's) before it can proceed, and the first
                // writer's first attempt aborts under
                // first-committer-wins — its snapshot predates
                // the holder's commit — so it retries under a
                // fresh snapshot, in turn, until it lands.
                ready.fetch_add(1);
                while (turn.load() != t) std::this_thread::yield();
                bool wrote = false;
                for (int attempt = 0; attempt < 100 && !wrote;
                     ++attempt) {
                    auto begun3 = db.begin();
                    if (!begun3) {
                        fail("contention: begin (hot write) failed");
                        return;
                    }
                    Tx tx3 = std::move(begun3).value();
                    auto put = tx3.put(
                        "hot",
                        encode_value(1, static_cast<std::uint64_t>(
                                            t + 1)));
                    if (!put) {
                        if (put.error().error == Error::TxAborted) {
                            continue;  // FCW abort: retry fresh
                        }
                        fail("contention: hot-key put failed");
                        return;
                    }
                    auto done = tx3.commit();
                    if (!done) {
                        if (done.error().error == Error::TxAborted) {
                            continue;
                        }
                        fail("contention: hot-key commit failed");
                        return;
                    }
                    wrote = true;
                }
                if (!wrote) {
                    fail("contention: hot-key write never landed");
                    return;
                }
                history.record_commit(
                    {{"hot",
                      WriteRec{1, false,
                               static_cast<std::uint64_t>(t + 1),
                               static_cast<std::uint64_t>(t + 2)}}},
                    {});
                hot_done.fetch_add(1);
                turn.fetch_add(1);
            });
        }
        // All four writers have queued (in turn order, worker 0
        // at the head of the lock's wait queue): none can
        // complete while the holder holds the lock.
        while (ready.load() != 4) std::this_thread::yield();
        std::this_thread::sleep_for(std::chrono::milliseconds(200));
        CHECK(hot_done.load() == 0);
        CHECK(holder.commit().has_value());
        history.record_commit({{"hot", WriteRec{1, false, 999, 1}}},
                              {});
        for (auto& th : workers) th.join();
    }
    std::printf("contention: %d prompt snapshot reads, max read "
                "latency %ld us\n",
                prompt_reads.load(), max_read_us.load());
    CHECK(prompt_reads.load() == 4 * 25);
    // The bound: a snapshot read is a latch-held chain walk plus
    // a status-table probe — no lock wait. 100 ms is generous
    // for this VM yet far below the 5 s lock-wait timeout, so
    // passing it proves the reads did not queue on the lock.
    CHECK(max_read_us.load() < 100'000);
    CHECK(hot_done.load() == 4);
    {
        auto begun = db.begin();
        CHECK(begun.has_value());
        Tx tx = std::move(begun).value();
        auto got = tx.get("hot");
        CHECK(got.has_value());
        if (got) {
            auto d = decode_value(got.value());
            // The last writer in turn order owns the chain head.
            CHECK(d && d->counter == 1 && d->writer == 4);
        }
        CHECK(tx.commit().has_value());
    }

    // Part 2: hammering a set of hot keys — commits must keep
    // progressing across consecutive batches (no livelock).
    // The batches are bounded in count rather than wall-clock:
    // under MVCC every committed put adds a version to its
    // key's chain (design-mvcc/01 section 3.1), and until
    // Phase 3's vacuum reclaims old versions, a chain that
    // outgrows one page rejects further versions — an
    // unbounded time-windowed hammer would run into that
    // format limit by design, not by livelock. Sixteen keys
    // and two batches of ten transactions per thread keep
    // every chain near ten versions. Livelock shows up as a
    // starved transaction (run_txs bounds its retries and
    // fails) or as a batch with no commits.
    {
        auto begun = db.begin();
        CHECK(begun.has_value());
        Tx seed = std::move(begun).value();
        std::vector<std::pair<std::string, WriteRec>> ws;
        for (int k = 0; k < 16; ++k) {
            const std::string key = numbered_key("hot-", k, 2);
            CHECK(seed.put(key, encode_value(1, 0)).has_value());
            ws.emplace_back(key, WriteRec{1, false, 0});
        }
        CHECK(seed.commit().has_value());
        history.record_commit(std::move(ws), {});
    }
    Engine engine{db, history};
    for (int batch = 0; batch < 2; ++batch) {
        const long commits_before = engine.commits.load();
        std::vector<std::thread> threads;
        for (int t = 0; t < 8; ++t) {
            threads.emplace_back([&, t] {
                std::mt19937_64 rng(0xbeef + t * 131 + batch * 17);
                auto pick_key = [&] {
                    return numbered_key(
                        "hot-", static_cast<long>(rng() % 16), 2);
                };
                auto no_scan = [] { return std::string(); };
                engine.run_txs(rng, static_cast<std::uint64_t>(t + 1),
                               /*txs=*/10, pick_key, /*max_ops=*/1,
                               /*scan_pct=*/0, /*del_pct=*/0,
                               /*put_pct=*/100, no_scan, 0,
                               /*max_tries=*/500);
            });
        }
        for (auto& th : threads) th.join();
        std::printf("contention hammer batch %d: %ld commits, "
                    "%ld aborted attempts\n",
                    batch, engine.commits.load() - commits_before,
                    engine.aborts.load());
        CHECK(engine.commits.load() > commits_before);
    }
    check_live_scan(db, history, "contention");
    CHECK(db.shutdown().has_value());
    cleanup(path);
}

// ------------------------------------------------------------------
// Scenario: FCW race (design-mvcc/01 section 6)
// Two writers race one key from the same snapshot: exactly
// one commits; the loser's write aborts with TxAborted
// (first-committer-wins) instead of silently superseding a
// version its snapshot never saw. Repeated over many
// rounds; after each round the committed value is the
// winner's.
// ------------------------------------------------------------------
void scenario_fcw_race() {
    const std::string path = scratch_path("fcwrace");
    Db db = open_fresh(path, kDefaultFrameCount);
    {
        auto begun = db.begin();
        CHECK(begun.has_value());
        Tx seed = std::move(begun).value();
        CHECK(seed.put("race", encode_value(1, 0)).has_value());
        CHECK(seed.commit().has_value());
    }
    constexpr int kRounds = 60;
    for (int round = 0; round < kRounds; ++round) {
        std::atomic<int> begun_count{0};
        std::atomic<int> winner{-1};
        std::atomic<int> loser_aborted{0};
        auto racer = [&](int me) {
            auto begun = db.begin();
            if (!begun) {
                fail("fcw race: begin failed");
                return;
            }
            Tx tx = std::move(begun).value();
            begun_count.fetch_add(1);
            while (begun_count.load() < 2) std::this_thread::yield();
            const std::uint64_t value =
                static_cast<std::uint64_t>(round * 2 + me + 1);
            auto put = tx.put("race", encode_value(1, value));
            if (!put) {
                if (put.error().error == Error::TxAborted) {
                    loser_aborted.fetch_add(1);
                    return;
                }
                fail("fcw race: put failed unexpectedly");
                return;
            }
            auto done = tx.commit();
            if (!done) {
                if (done.error().error == Error::TxAborted) {
                    loser_aborted.fetch_add(1);
                    return;
                }
                fail("fcw race: commit failed unexpectedly");
                return;
            }
            winner.store(me);
        };
        std::thread a(racer, 0);
        std::thread b(racer, 1);
        a.join();
        b.join();
        CHECK(winner.load() != -1);
        CHECK(loser_aborted.load() == 1);
        auto begun = db.begin();
        CHECK(begun.has_value());
        Tx tx = std::move(begun).value();
        auto got = tx.get("race");
        CHECK(got.has_value());
        if (got && winner.load() != -1) {
            auto d = decode_value(got.value());
            CHECK(d && d->counter == 1 &&
                  d->writer == static_cast<std::uint64_t>(
                                   round * 2 + winner.load() + 1));
        }
        CHECK(tx.commit().has_value());
    }
    CHECK(db.shutdown().has_value());
    cleanup(path);
}

// ------------------------------------------------------------------
// Scenario: chainfree (deferred chain frees, 06 section 5.3)
// ------------------------------------------------------------------
// Regression scenario for the chain-free race the FCW round
// exposed: long-lived snapshot readers resolve a committed
// version whose inline value a concurrent writer converts
// into an overflow chain; the writer then rolls back (undo
// restores the inline cell) while a churn thread reallocates
// pages for other keys' chains. A reader that materialises
// the chain after an immediate free would read freed/reused
// pages — Corrupt, or another key's bytes. The writer never
// commits, so every read must return the seeded value exactly;
// any error or byte mismatch is a failure. Abort cleanup's
// deferred-free rule (06 section 5.3) is what makes the
// readers' liveness the pin: no chain a reader can hold is
// freed while its transaction is active.

void scenario_chainfree() {
    const std::string path = scratch_path("chainfree");
    constexpr int kKeys = 64;
    constexpr int kRounds = 300;
    Db db = open_fresh(path, kDefaultFrameCount);

    const std::string v0(1000, 'A');
    const std::string v1(1000, 'B');
    const std::string churn_value(5000, 'C');
    auto bytes_of = [](const std::string& s) {
        return std::as_bytes(std::span<const char>(s.data(), s.size()));
    };
    auto key_of = [](int i) {
        char buf[32];
        std::snprintf(buf, sizeof buf, "victim-%03d", i);
        return std::string(buf);
    };
    {
        auto begun = db.begin();
        CHECK(begun.has_value());
        Tx tx = std::move(begun).value();
        for (int i = 0; i < kKeys; ++i) {
            CHECK(tx.put(key_of(i), bytes_of(v0)).has_value());
        }
        CHECK(tx.commit().has_value());
    }

    std::atomic<bool> stop{false};
    std::atomic<long> bad{0};
    std::atomic<long> reads{0};

    std::vector<std::thread> readers;
    for (int r = 0; r < 4; ++r) {
        readers.emplace_back([&] {
            auto begun = db.begin();
            if (!begun) return;
            Tx tx = std::move(begun).value();
            int i = 0;
            while (!stop.load() && bad.load() == 0) {
                auto got = tx.get(key_of(i++ % kKeys));
                if (!got) {
                    fail("chainfree: reader get failed");
                    bad.fetch_add(1);
                    break;
                }
                reads.fetch_add(1);
                const auto& v = got.value();
                if (v.size() != v0.size() ||
                    std::memcmp(v.data(), v0.data(), v0.size()) != 0) {
                    fail("chainfree: reader saw foreign bytes");
                    bad.fetch_add(1);
                    break;
                }
            }
            if (!tx.rollback()) fail("chainfree: reader rollback failed");
        });
    }
    std::thread churn([&] {
        int n = 0;
        while (!stop.load() && bad.load() == 0) {
            auto begun = db.begin();
            if (!begun) break;
            Tx tx = std::move(begun).value();
            char buf[32];
            std::snprintf(buf, sizeof buf, "churn-%d", n++ % 8);
            if (!tx.put(buf, bytes_of(churn_value))) break;
            if (!tx.commit()) break;
        }
    });

    for (int round = 0; round < kRounds && bad.load() == 0; ++round) {
        auto begun = db.begin();
        CHECK(begun.has_value());
        Tx tx = std::move(begun).value();
        bool ok = true;
        for (int k = 0; k < kKeys; ++k) {
            if (!tx.put(key_of(k), bytes_of(v1))) { ok = false; break; }
        }
        CHECK(ok);
        CHECK(tx.rollback().has_value());
    }
    stop.store(true);
    for (auto& t : readers) t.join();
    churn.join();

    std::printf("chainfree: %ld reads, %ld bad\n", reads.load(),
                bad.load());
    CHECK(bad.load() == 0);
    CHECK(reads.load() > 0);
    {
        auto begun = db.begin();
        CHECK(begun.has_value());
        Tx tx = std::move(begun).value();
        for (int i = 0; i < kKeys; ++i) {
            auto got = tx.get(key_of(i));
            CHECK(got.has_value());
            if (got) {
                CHECK(got.value().size() == v0.size() &&
                      std::memcmp(got.value().data(), v0.data(),
                                  v0.size()) == 0);
            }
        }
        CHECK(tx.rollback().has_value());
    }
    CHECK(db.shutdown().has_value());
    cleanup(path);
}

// ------------------------------------------------------------------
// Scenario: storm (buffer-pool fetch storm)
// ------------------------------------------------------------------

void scenario_storm() {
    const std::string path = scratch_path("storm");
    constexpr int kKeys = 3000;
    constexpr int kThreads = 8;
    constexpr int kTxsPerThread = 120;
    History history;
    Db db = open_fresh(path, /*frames=*/8);

    // Pre-seed every key with counter 1 so the working set spans
    // far more pages than the pool has frames.
    {
        std::vector<std::pair<std::string, WriteRec>> ws;
        for (long base = 0; base < kKeys; base += 100) {
            auto begun = db.begin();
            CHECK(begun.has_value());
            Tx tx = std::move(begun).value();
            for (long i = base; i < std::min<long>(base + 100, kKeys);
                 ++i) {
                const std::string key = numbered_key("storm-", i, 5);
                CHECK(tx.put(key, encode_value(1, 0)).has_value());
                ws.emplace_back(key, WriteRec{1, false, 0});
            }
            CHECK(tx.commit().has_value());
        }
        history.record_commit(std::move(ws), {});
    }

    Engine engine{db, history};
    std::vector<std::thread> threads;
    for (int t = 0; t < kThreads; ++t) {
        threads.emplace_back([&, t] {
            std::mt19937_64 rng(0xf00d + t * 6151);
            auto pick_key = [&] {
                return numbered_key(
                    "storm-", static_cast<long>(rng() % kKeys), 5);
            };
            auto no_scan = [] { return std::string(); };
            engine.run_txs(rng, static_cast<std::uint64_t>(t + 1),
                           kTxsPerThread, pick_key, /*max_ops=*/3,
                           /*scan_pct=*/0, /*del_pct=*/15, /*put_pct=*/40,
                           no_scan, 0);
        });
    }
    for (auto& th : threads) th.join();
    std::printf("storm: %ld commits, %ld aborted attempts\n",
                engine.commits.load(), engine.aborts.load());
    CHECK(engine.commits.load() ==
          static_cast<long>(kThreads) * kTxsPerThread);

    auto model = check_history_and_model(history, "storm");
    {
        auto begun = db.begin();
        CHECK(begun.has_value());
        Tx tx = std::move(begun).value();
        auto scanned = tx.scan_range("", "");
        CHECK(scanned.has_value());
        if (scanned) {
            std::vector<std::pair<std::string, std::vector<std::byte>>> flat;
            for (auto& e : scanned.value()) {
                flat.emplace_back(e.key, e.value);
            }
            check_scan_equals_model(flat, model, "storm live");
        }
        CHECK(tx.rollback().has_value());
    }
    CHECK(db.shutdown().has_value());
    check_tree_after_reopen(path, model, "storm reopened");
    cleanup(path);
}

// ------------------------------------------------------------------
// Scenario: logmt (concurrent log manager)
// ------------------------------------------------------------------

int env_int(const char* name, int fallback) {
    const char* v = std::getenv(name);
    if (!v) return fallback;
    const int parsed = std::atoi(v);
    return parsed > 0 ? parsed : fallback;
}

void scenario_logmt() {
    const std::string base = scratch_path("logmt");
    cleanup(base);
    // The segmented log manager (design-mvcc/03 section 5). The
    // segment is sized so nothing rolls over: within one segment
    // the stream is exactly the concatenation of the appended
    // byte strings, which the read-back check at the end relies
    // on. A 512-byte buffer against 64-byte records: spills and
    // claim writes are constant, and oversized records take the
    // direct path. (Buffer size, thread counts and record counts
    // can be overridden from the environment for soak runs; the
    // defaults are the CTest configuration.)
    const std::size_t buffer_capacity = static_cast<std::size_t>(
        env_int("JOMODB_LOGMT_BUFFER", 512));
    LogManager log(base, /*segment_size=*/4 * 1024 * 1024, /*start_lsn=*/0,
                   buffer_capacity);

    const int kAppenders = env_int("JOMODB_LOGMT_APPENDERS", 6);
    const int kFlushers = env_int("JOMODB_LOGMT_FLUSHERS", 2);
    const int kRecordsPerThread = env_int("JOMODB_LOGMT_RECORDS", 300);
    struct Sent {
        Lsn lsn;
        std::vector<std::byte> bytes;
    };
    std::vector<std::vector<Sent>> sent(kAppenders);
    std::atomic<bool> appenders_done{false};
    std::atomic<long> samples{0};
    std::atomic<long> snapshot_samples{0};
    std::atomic<bool> invariant_ok{true};
    std::atomic<bool> snapshot_invariant_ok{true};
    std::atomic<int> violations_printed{0};

    auto make_record = [](int tid, int seq, std::size_t size) {
        std::vector<std::byte> rec(size);
        const std::uint32_t t = static_cast<std::uint32_t>(tid);
        const std::uint32_t s = static_cast<std::uint32_t>(seq);
        std::memcpy(rec.data(), &t, 4);
        std::memcpy(rec.data() + 4, &s, 4);
        for (std::size_t i = 8; i < size; ++i) {
            rec[i] = static_cast<std::byte>((tid * 31 + seq * 7 + i) &
                                            0xFF);
        }
        return rec;
    };

    // Reports one violating sample with the full position state,
    // captured immediately after the offending reads. Only the
    // first few violations are printed; the flags above record
    // that one occurred at all.
    auto report_violation = [&](const char* sampler, Lsn f, Lsn w,
                                Lsn n, long sample_index) {
        if (violations_printed.fetch_add(1) >= 3) return;
        const auto wm = log.watermarks();
        std::lock_guard<std::mutex> lock(print_mutex);
        std::fprintf(
            stderr,
            "logmt VIOLATION (%s) at sample %ld: flushed=%llu "
            "written=%llu next=%llu | immediate snapshot: "
            "flushed=%llu written=%llu next=%llu log_start=%llu "
            "sticky=%d\n",
            sampler, sample_index,
            static_cast<unsigned long long>(f),
            static_cast<unsigned long long>(w),
            static_cast<unsigned long long>(n),
            static_cast<unsigned long long>(wm.flushed),
            static_cast<unsigned long long>(wm.written),
            static_cast<unsigned long long>(wm.next),
            static_cast<unsigned long long>(wm.log_start),
            log.sticky_error().has_value() ? 1 : 0);
    };

    std::thread monitor([&] {
        while (!appenders_done.load() || samples.load() < 10) {
            // Two samplers. Sampler 1 reads the three counters
            // through separate accessor calls — flushed, then
            // written, then next; that is sound because every
            // counter is monotone (each update in the log manager
            // advances with a max), so an earlier-read counter can
            // only be smaller than the state a later read sees.
            // Sampler 2 takes one consistent snapshot under a
            // single lock hold, so a violation it reports is
            // unambiguously a state the manager itself produced,
            // never a sampling artefact. Both must hold.
            const Lsn f = log.flushed_lsn();
            const Lsn w = log.written_lsn();
            const Lsn n = log.next_lsn();
            const long index = samples.fetch_add(1);
            if (!(f <= w && w <= n)) {
                invariant_ok.store(false);
                report_violation("separate-reads", f, w, n, index);
            }
            const auto wm = log.watermarks();
            snapshot_samples.fetch_add(1);
            if (!(wm.flushed <= wm.written && wm.written <= wm.next)) {
                snapshot_invariant_ok.store(false);
                report_violation("snapshot", wm.flushed, wm.written,
                                 wm.next, index);
            }
            std::this_thread::yield();
        }
    });

    std::vector<std::thread> flushers;
    for (int i = 0; i < kFlushers; ++i) {
        flushers.emplace_back([&] {
            while (!appenders_done.load()) {
                auto flushed = log.flush_up_to(log.next_lsn());
                if (!flushed) {
                    fail("logmt: flush_up_to failed");
                    return;
                }
                std::this_thread::yield();
            }
        });
    }

    std::vector<std::thread> appenders;
    for (int t = 0; t < kAppenders; ++t) {
        appenders.emplace_back([&, t] {
            for (int seq = 0; seq < kRecordsPerThread; ++seq) {
                const std::size_t size =
                    (t == 0 && seq % 50 == 49) ? 1500 : 64;
                auto rec = make_record(t, seq, size);
                auto appended = log.append(rec);
                if (!appended) {
                    fail("logmt: append failed");
                    return;
                }
                sent[t].push_back(Sent{appended.value(), std::move(rec)});
            }
        });
    }
    for (auto& th : appenders) th.join();
    appenders_done.store(true);
    for (auto& th : flushers) th.join();
    monitor.join();

    std::printf("logmt: %ld watermark samples, invariant %s; "
                "%ld snapshot samples, invariant %s\n",
                samples.load(), invariant_ok.load() ? "held" : "BROKEN",
                snapshot_samples.load(),
                snapshot_invariant_ok.load() ? "held" : "BROKEN");
    CHECK(invariant_ok.load());
    CHECK(snapshot_invariant_ok.load());
    CHECK(samples.load() > 0);
    CHECK(!log.sticky_error().has_value());

    const Lsn total = log.next_lsn();
    auto flushed = log.flush_up_to(total);
    CHECK(flushed.has_value());
    CHECK(log.flushed_lsn() == total);
    CHECK(log.written_lsn() == total);

    // The file must be exactly the concatenation of the records in
    // LSN order: sort every sent record by its assigned LSN and
    // compare byte for byte.
    std::vector<Sent> all;
    for (auto& v : sent) {
        for (auto& s : v) all.push_back(std::move(s));
    }
    CHECK(all.size() ==
          static_cast<std::size_t>(kAppenders) * kRecordsPerThread);
    std::sort(all.begin(), all.end(),
              [](const Sent& a, const Sent& b) { return a.lsn < b.lsn; });
    std::vector<std::byte> expected;
    Lsn expect_lsn = 0;
    bool tiles = true;
    for (const auto& s : all) {
        if (s.lsn != expect_lsn) tiles = false;
        expect_lsn += s.bytes.size();
        expected.insert(expected.end(), s.bytes.begin(), s.bytes.end());
    }
    CHECK(tiles);
    CHECK(expect_lsn == total);
    // No rollover happened, so the stream is segment 1's content:
    // read it back from the segment file directly.
    std::vector<std::byte> actual(expected.size());
    auto segment = File::open(base + ".wal.0000000001", O_RDONLY);
    CHECK(segment.has_value());
    if (segment) {
        auto read = segment.value().read_at(0, actual);
        CHECK(read.has_value());
        if (read) CHECK(actual == expected);
    }
    cleanup(base);
}

}  // namespace

int main(int argc, char** argv) {
    std::string scenario = argc > 1 ? argv[1] : "all";
    if (argc > 2) g_stress_txs_per_thread = std::atoi(argv[2]);
    const bool all = scenario == "all";
    if (all || scenario == "stress") scenario_stress();
    if (all || scenario == "contention") scenario_contention();
    if (all || scenario == "fcwrace") scenario_fcw_race();
    if (all || scenario == "chainfree") scenario_chainfree();
    if (all || scenario == "storm") scenario_storm();
    if (all || scenario == "logmt") scenario_logmt();
    if (!all && scenario != "stress" && scenario != "contention" &&
        scenario != "fcwrace" && scenario != "chainfree" &&
        scenario != "storm" && scenario != "logmt") {
        std::fprintf(stderr, "unknown scenario: %s\n", scenario.c_str());
        return 2;
    }
    if (failures.load() > 0) {
        std::fprintf(stderr, "%d check(s) failed\n", failures.load());
        return 1;
    }
    std::printf("concurrency suite (%s): all checks passed\n",
                scenario.c_str());
    return 0;
}
