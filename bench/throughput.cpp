// Phase 4 throughput benchmark (decision D15): committed
// operations per second at 1/2/4/8 threads for three workloads:
//
//   disjoint-write  each thread transacts only on its own key
//                   partition (single-key read-modify-write
//                   transactions); the D15 scaling workload —
//                   disjoint keys must not be serialized by
//                   locks, latches, the pool mutex, or the WAL.
//   disjoint-read   same partitions, read-only transactions
//                   (no WAL append, no commit sync): the control
//                   that separates the commit-sync cost from the
//                   lock/latch/pool path.
//   shared-write    all threads transact over one small common
//                   key set with retries; reports committed
//                   ops/sec under maximal lock contention.
//
// Fixed transaction count per thread, a warm-up phase per thread
// that is not timed, three repetitions per configuration; the
// driver prints every run and the median. Not a CTest test.
// Results and their attribution live in bench/RESULTS.md.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <thread>
#include <vector>

#include <sys/resource.h>
#include <unistd.h>

#include "jomodb/jomodb.hpp"

namespace {

using namespace jomodb;

std::string scratch_path(const std::string& name) {
    return "/tmp/jomodb-bench-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    ::unlink(base.c_str());
    ::unlink((base + ".wal").c_str());
    // The WAL is a segment family ("<db>.wal.NNNNNNNNNN") since
    // the ARIES redesign; the two unlinks above are the original
    // two-file layout. The segment files must go too: with the
    // base file unlinked but segments left behind, the next open
    // of the same path refuses the database (a log with no meta
    // page is not a fresh database). Checkpoint truncation
    // deletes the segment prefix, so the surviving indices start
    // at an arbitrary offset; scan a range far beyond anything
    // this benchmark can produce (4096 segments = 64 GiB of log)
    // and unlink whatever exists.
    for (int i = 0; i < 4096; ++i) {
        char seg[320];
        std::snprintf(seg, sizeof seg, "%s.wal.%010d", base.c_str(), i);
        ::unlink(seg);
    }
}

// Result-recording support (bench/RESULTS.md): when the
// environment variable JOMODB_BENCH_LOG_DIR names a directory,
// write a "<db>.conf" next to each benchmark database enabling
// the text log for that database alone (log.file points at
// "<db basename>.log" inside the directory; the config discovery
// rule reads the file at open). The config sets nothing else,
// so every checkpoint / vacuum / scheduler setting stays at its
// compiled-in default and the measured behaviour is the stock
// behaviour — only the operations log is switched on, so the
// recorded run can report which background events fired while
// it ran. With the variable unset, no config file is written
// and the benchmark behaves exactly as before.
//
// A second variable, JOMODB_BENCH_CONF_EXTRA, appends its value
// verbatim as extra config lines after the log.file line. It
// exists for diagnostic variant runs (recorded as such in
// bench/RESULTS.md — e.g. a shortened vacuum interval to test
// whether a failure is vacuum-cadence-sensitive); the stock
// recorded runs never set it.
void maybe_enable_text_log(const std::string& db_path) {
    const char* dir = std::getenv("JOMODB_BENCH_LOG_DIR");
    if (dir == nullptr || *dir == '\0') return;
    FILE* f = std::fopen((db_path + ".conf").c_str(), "w");
    if (f == nullptr) return;
    const std::string base =
        db_path.substr(db_path.find_last_of('/') + 1);
    std::fprintf(f, "log.file = %s/%s.log\n", dir, base.c_str());
    if (const char* extra = std::getenv("JOMODB_BENCH_CONF_EXTRA")) {
        if (*extra != '\0') std::fprintf(f, "%s\n", extra);
    }
    std::fclose(f);
}

std::vector<std::byte> make_value(std::uint64_t n) {
    std::vector<std::byte> v(64);
    std::memcpy(v.data(), &n, 8);
    for (std::size_t i = 8; i < v.size(); ++i) {
        v[i] = static_cast<std::byte>((n + i) & 0xFF);
    }
    return v;
}

std::string key_of(const char* prefix, long a, long b) {
    char buf[64];
    std::snprintf(buf, sizeof buf, "%s%02ld-%04ld", prefix, a, b);
    return buf;
}

double cpu_seconds() {
    struct rusage ru {};
    ::getrusage(RUSAGE_SELF, &ru);
    const double user = ru.ru_utime.tv_sec + ru.ru_utime.tv_usec / 1e6;
    const double sys = ru.ru_stime.tv_sec + ru.ru_stime.tv_usec / 1e6;
    return user + sys;
}

struct RunResult {
    double wall_seconds;
    double cpu_seconds;
    long commits;
    long aborts;
};

// Runs `body` on `threads` threads released simultaneously;
// returns wall/CPU time for the whole phase.
template <typename F>
RunResult run_phase(int threads, F body) {
    std::atomic<bool> go{false};
    std::atomic<long> commits{0};
    std::atomic<long> aborts{0};
    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) {
        pool.emplace_back([&, t] {
            while (!go.load(std::memory_order_acquire)) {
                std::this_thread::yield();
            }
            body(t, commits, aborts);
        });
    }
    const double cpu0 = cpu_seconds();
    const auto t0 = std::chrono::steady_clock::now();
    go.store(true, std::memory_order_release);
    for (auto& th : pool) th.join();
    const auto t1 = std::chrono::steady_clock::now();
    RunResult r;
    r.wall_seconds = std::chrono::duration<double>(t1 - t0).count();
    r.cpu_seconds = cpu_seconds() - cpu0;
    r.commits = commits.load();
    r.aborts = aborts.load();
    return r;
}

// One read-modify-write transaction on `key`; returns false on a
// no-wait abort (the caller retries or counts it).
bool rmw_once(Db& db, const std::string& key, std::uint64_t salt) {
    auto begun = db.begin();
    if (!begun) return false;
    Tx tx = std::move(begun).value();
    auto got = tx.get(key);
    if (!got && got.error().error != Error::NotFound) return false;
    std::uint64_t n = salt;
    if (got) std::memcpy(&n, got.value().data(), 8);
    auto put = tx.put(key, make_value(n + 1));
    if (!put) return false;
    return tx.commit().has_value();
}

bool read_once(Db& db, const std::string& key) {
    auto begun = db.begin();
    if (!begun) return false;
    Tx tx = std::move(begun).value();
    auto got = tx.get(key);
    if (!got && got.error().error != Error::NotFound) return false;
    return tx.commit().has_value();
}

constexpr int kPartitionKeys = 256;
constexpr int kSharedKeys = 16;

void populate(Db& db, int threads, bool shared) {
    auto begun = db.begin();
    Tx tx = std::move(begun).value();
    if (shared) {
        for (long k = 0; k < kSharedKeys; ++k) {
            auto r = tx.put(key_of("shared-", 0, k), make_value(k));
            if (!r) std::fprintf(stderr, "populate failed\n");
        }
    } else {
        for (int t = 0; t < threads; ++t) {
            for (long k = 0; k < kPartitionKeys; ++k) {
                auto r = tx.put(key_of("part-", t, k), make_value(k));
                if (!r) std::fprintf(stderr, "populate failed\n");
            }
        }
    }
    auto committed = tx.commit();
    if (!committed) std::fprintf(stderr, "populate commit failed\n");
}

RunResult bench_disjoint(int threads, bool read_only, long txs_per_thread) {
    const std::string path =
        scratch_path(read_only ? "disjoint-read" : "disjoint-write");
    cleanup(path);
    maybe_enable_text_log(path);
    auto opened = Db::open(path);
    if (!opened) {
        std::fprintf(stderr, "open failed\n");
        return {};
    }
    Db db = std::move(opened).value();
    populate(db, threads, /*shared=*/false);
    // Warm-up (not timed): 300 transactions per thread.
    run_phase(threads, [&](int t, std::atomic<long>&, std::atomic<long>&) {
        for (long i = 0; i < 300; ++i) {
            const std::string key = key_of("part-", t, i % kPartitionKeys);
            if (read_only) {
                read_once(db, key);
            } else {
                rmw_once(db, key, static_cast<std::uint64_t>(i));
            }
        }
    });
    RunResult r = run_phase(
        threads,
        [&](int t, std::atomic<long>& commits, std::atomic<long>& aborts) {
            for (long i = 0; i < txs_per_thread; ++i) {
                const std::string key = key_of("part-", t, i % kPartitionKeys);
                const bool ok =
                    read_only
                        ? read_once(db, key)
                        : rmw_once(db, key, static_cast<std::uint64_t>(i));
                if (ok) {
                    commits.fetch_add(1);
                } else {
                    aborts.fetch_add(1);
                }
            }
        });
    auto shut = db.shutdown();
    if (!shut) std::fprintf(stderr, "shutdown failed\n");
    cleanup(path);
    return r;
}

RunResult bench_shared(int threads, long commits_per_thread) {
    const std::string path = scratch_path("shared-write");
    cleanup(path);
    maybe_enable_text_log(path);
    auto opened = Db::open(path);
    if (!opened) {
        std::fprintf(stderr, "open failed\n");
        return {};
    }
    Db db = std::move(opened).value();
    populate(db, threads, /*shared=*/true);
    run_phase(threads, [&](int t, std::atomic<long>&, std::atomic<long>&) {
        std::mt19937_64 rng(1234 + t);
        for (long i = 0; i < 100; ++i) {
            rmw_once(db, key_of("shared-", 0, rng() % kSharedKeys),
                     static_cast<std::uint64_t>(i));
        }
    });
    RunResult r = run_phase(
        threads,
        [&](int t, std::atomic<long>& commits, std::atomic<long>& aborts) {
            std::mt19937_64 rng(987 + t * 17);
            long done = 0;
            while (done < commits_per_thread) {
                const std::string key =
                    key_of("shared-", 0, rng() % kSharedKeys);
                if (rmw_once(db, key, static_cast<std::uint64_t>(done))) {
                    ++done;
                    commits.fetch_add(1);
                } else {
                    aborts.fetch_add(1);
                }
            }
        });
    auto shut = db.shutdown();
    if (!shut) std::fprintf(stderr, "shutdown failed\n");
    cleanup(path);
    return r;
}

void report(const char* workload, int threads,
            const std::vector<RunResult>& runs) {
    std::vector<double> rates;
    for (const auto& r : runs) {
        const double rate = r.commits / r.wall_seconds;
        rates.push_back(rate);
        std::printf("%s threads=%d commits=%ld wall=%.3fs cpu=%.3fs "
                    "ops/sec=%.0f aborts=%ld\n",
                    workload, threads, r.commits, r.wall_seconds,
                    r.cpu_seconds, rate, r.aborts);
    }
    std::sort(rates.begin(), rates.end());
    std::printf("MEDIAN %s threads=%d ops/sec=%.0f\n", workload, threads,
                rates[runs.size() / 2]);
}

}  // namespace

int main() {
    std::printf("hardware_concurrency=%u\n",
                std::thread::hardware_concurrency());
    for (int threads : {1, 2, 4, 8}) {
        std::vector<RunResult> runs;
        for (int rep = 0; rep < 3; ++rep) {
            runs.push_back(bench_disjoint(threads, /*read_only=*/false,
                                          /*txs_per_thread=*/4000));
        }
        report("disjoint-write", threads, runs);
    }
    for (int threads : {1, 2, 4, 8}) {
        std::vector<RunResult> runs;
        for (int rep = 0; rep < 3; ++rep) {
            runs.push_back(bench_disjoint(threads, /*read_only=*/true,
                                          /*txs_per_thread=*/4000));
        }
        report("disjoint-read", threads, runs);
    }
    for (int threads : {1, 2, 4, 8}) {
        std::vector<RunResult> runs;
        for (int rep = 0; rep < 3; ++rep) {
            runs.push_back(bench_shared(threads,
                                        /*commits_per_thread=*/1500));
        }
        report("shared-write", threads, runs);
    }
    return 0;
}
