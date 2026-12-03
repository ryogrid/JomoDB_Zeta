// Scheduler tests (design-mvcc/00 section 6):
//
//   - the checkpoint task fires on its interval alone (no
//     commit-path trigger remains): a database that commits one
//     key and then sits idle still gets a checkpoint, and the
//     text log names the interval trigger;
//   - the deadlock sweep resolves a real two-transaction
//     deadlock by itself, both when driven synchronously
//     through run_task_now and when left to its interval —
//     with the lock manager's on-wait check disabled, so the
//     sweep is provably the resolver. These two scenarios run
//     at the lock-manager level, registering the sweep with
//     the scheduler exactly as DbInner does: this codebase's
//     tests cannot hold a live Db and its DbInner at the same
//     time (transactions exist only behind Db, and Db does not
//     expose its inner), so the DbInner-level registration is
//     covered by construction and by the checkpoint scenarios
//     below, which drive DbInner's own scheduler directly;
//   - a configuration that disables every trigger starts no
//     thread and takes no checkpoints, while run_task_now
//     still runs tasks synchronously on the caller's thread;
//   - shutdown during a long interval returns promptly (the
//     thread sleeps on a condition variable, not a poll), and
//     destroying an unshutdown DbInner joins the same way;
//   - a failing task is logged, backed off, and never kills
//     the scheduler: sibling tasks keep running. At the Db
//     level, a WAL-poisoned instance's scheduler suspends its
//     WAL-dependent tasks — one ERROR line, logged once —
//     while shutdown still reports the poison;
//   - a task that overruns its interval does not queue up
//     duplicate runs.
//
// Plain main() + checks, in the style of the other suites.

#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <future>
#include <optional>
#include <sstream>
#include <string>
#include <thread>

#include <csignal>
#include <sys/resource.h>
#include <unistd.h>

#include "common/config.hpp"
#include "common/text_log.hpp"
#include "core/db_inner.hpp"
#include "jomodb/jomodb.hpp"
#include "scheduler/scheduler.hpp"
#include "test_cleanup.hpp"
#include "tx/lock_manager.hpp"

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
using namespace std::chrono_literals;

std::string scratch_path(const char* name) {
    return "/tmp/jomodb-scheduler-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    jomodb_test::remove_db_files(base);
    ::unlink((base + ".log").c_str());
    ::unlink((base + ".test.conf").c_str());
}

std::span<const std::byte> bytes_of(std::string_view s) {
    return std::as_bytes(std::span<const char>(s.data(), s.size()));
}

void write_text_file(const std::string& path, const std::string& text) {
    std::ofstream out(path, std::ios::trunc);
    out << text;
}

std::string read_text_file(const std::string& path) {
    std::ifstream in(path);
    if (!in) return {};
    std::ostringstream out;
    out << in.rdbuf();
    return out.str();
}

int count_occurrences(const std::string& text, const std::string& needle) {
    int count = 0;
    std::size_t pos = 0;
    while ((pos = text.find(needle, pos)) != std::string::npos) {
        ++count;
        pos += needle.size();
    }
    return count;
}

// Opens a database through the public API with the given
// configuration text (written to a scratch config file).
std::expected<Db, ErrorState> open_db(const std::string& base,
                                      const std::string& conf_text) {
    const std::string conf = base + ".test.conf";
    write_text_file(conf, conf_text);
    return Db::open_with_options(base, Options{.config_path = conf});
}

// Creates (or opens) a DbInner with the given configuration
// text, for the scenarios that drive the scheduler through the
// internal entry points and need no transactions.
std::expected<std::shared_ptr<DbInner>, ErrorState> create_inner(
    const std::string& base, const std::string& conf_text) {
    auto parsed = internal::parse_config_text(conf_text, "scheduler-test");
    CHECK(parsed.has_value());
    if (!parsed) return std::unexpected(ErrorState{Error::InvalidArgument});
    internal::LoadedConfig loaded{std::move(parsed).value(),
                                  "scheduler-test"};
    return std::filesystem::exists(base)
               ? DbInner::open_existing(base, Options{}, loaded)
               : DbInner::create(base, Options{}, loaded);
}

void commit_kv(Db& db, const std::string& key, const std::string& val) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return;
    CHECK(tx.value().put(key, bytes_of(val)).has_value());
    CHECK(tx.value().commit().has_value());
}

// Polls `probe` until it holds or the deadline passes; returns
// the final value. Every timing assertion in this suite goes
// through a generous deadline like this one rather than a
// fixed sleep, so a loaded machine fails slowly, not falsely.
template <typename Probe>
bool poll_until(Probe&& probe, std::chrono::milliseconds deadline) {
    const auto end = std::chrono::steady_clock::now() + deadline;
    while (std::chrono::steady_clock::now() < end) {
        if (probe()) return true;
        std::this_thread::sleep_for(10ms);
    }
    return probe();
}

template <typename T>
bool finished_within(std::future<T>& future, int ms) {
    return future.wait_for(std::chrono::milliseconds(ms)) ==
           std::future_status::ready;
}

// ----------------------------------------------------------------
// The interval trigger alone takes checkpoints: with the WAL
// threshold disabled and nothing committing after the first
// key, a checkpoint still runs, and the text log names the
// trigger that fired.
// ----------------------------------------------------------------
void interval_checkpoint() {
    const std::string base = scratch_path("interval");
    cleanup(base);
    const std::string log_path = base + ".log";
    auto db = open_db(base,
                      "checkpoint.interval_seconds = 1\n"
                      "checkpoint.wal_threshold_bytes = 0\n"
                      "vacuum.interval_seconds = 0\n"
                      "deadlock.detection_interval_ms = 0\n"
                      "log.file = " +
                          log_path + "\n");
    CHECK(db.has_value());
    if (!db) return;
    commit_kv(db.value(), "k", "v");
    const bool fired = poll_until(
        [&] {
            return read_text_file(log_path).find("trigger=interval") !=
                   std::string::npos;
        },
        10s);
    CHECK(fired);
    CHECK(db.value().shutdown().has_value());
    // The interval checkpoint completed (a done line follows
    // its start line), it was not merely attempted.
    const std::string log_text = read_text_file(log_path);
    const auto start_pos = log_text.find("trigger=interval");
    CHECK(start_pos != std::string::npos);
    if (start_pos != std::string::npos) {
        CHECK(log_text.find("[checkpoint] done", start_pos) !=
              std::string::npos);
    }
    cleanup(base);
}

// ----------------------------------------------------------------
// The sweep rig: a lock manager and a scheduler with the
// deadlock task registered exactly as DbInner registers it
// (00 section 6.1: the sweep's body is detect_deadlocks, work
// iff a victim was flagged). The on-wait targeted check is
// disabled, so a cycle can only be resolved by the sweep.
// ----------------------------------------------------------------
struct SweepRig {
    TextLog log{TextLogSettings{}};
    LockManager locks;
    Scheduler scheduler{log, 3600s};

    explicit SweepRig(std::chrono::milliseconds sweep_interval) {
        // The waiters below must outwait the test's own
        // choreography, never their timeout.
        locks.set_lock_wait_timeout_ms(30000);
        locks.set_on_wait_check_enabled(false);
        TaskSpec sweep;
        sweep.name = "deadlock";
        sweep.interval = sweep_interval;
        sweep.priority = 2;
        sweep.wal_dependent = false;
        sweep.run = [this](TaskTrigger)
            -> std::expected<TaskOutcome, ErrorState> {
            return locks.detect_deadlocks() > 0 ? TaskOutcome::kDidWork
                                                : TaskOutcome::kIdle;
        };
        scheduler.register_task(std::move(sweep));
        scheduler.start();
    }
};

// Stages the two-transaction cycle on the rig's lock manager:
// tx 1 holds "a", tx 2 holds "b", then each blocks on the
// other's key. With no update-count function wired, both
// transactions tie on the work criteria and the youngest
// (tx 2) is the victim (02 section 5.1).
struct SweepStage {
    std::future<LockResult> f1;
    std::future<LockResult> f2;
};

SweepStage stage_cycle(SweepRig& rig) {
    CHECK(rig.locks.acquire(1, "a", LockMode::kExclusive) == LockResult::kGranted);
    CHECK(rig.locks.acquire(2, "b", LockMode::kExclusive) == LockResult::kGranted);
    SweepStage stage;
    stage.f1 = std::async(std::launch::async, [&rig] {
        return rig.locks.acquire(1, "b", LockMode::kExclusive);
    });
    CHECK(!finished_within(stage.f1, 200));
    stage.f2 = std::async(std::launch::async, [&rig] {
        return rig.locks.acquire(2, "a", LockMode::kExclusive);
    });
    return stage;
}

void check_cycle_resolved(SweepRig& rig, SweepStage& stage) {
    CHECK(stage.f2.get() == LockResult::kDeadlockVictim);
    // The detector only flags the victim; the victim
    // transaction's own abort releases its locks (in the full
    // system that is tx.cpp's abort path), and only then is
    // the other party's wait granted.
    rig.locks.release_all(2, {"b"});
    CHECK(stage.f1.get() == LockResult::kGranted);
}

// The sweep driven synchronously through run_task_now: both
// waiters are provably still blocked (300 ms with no resolver
// armed) until the hook runs the sweep.
void sweep_via_run_task_now() {
    SweepRig rig(3600000ms);
    CHECK(rig.scheduler.thread_running());
    SweepStage stage = stage_cycle(rig);
    CHECK(!finished_within(stage.f2, 300));  // still blocked
    auto swept = rig.scheduler.run_task_now("deadlock");
    CHECK(swept.has_value());
    if (swept) CHECK(swept.value() == TaskOutcome::kDidWork);
    check_cycle_resolved(rig, stage);
    rig.scheduler.stop();
}

// The sweep left to its interval: no hook call at all — the
// periodic sweep alone resolves the cycle.
void sweep_via_interval() {
    SweepRig rig(50ms);
    SweepStage stage = stage_cycle(rig);
    // The victim's acquire returns once a sweep flags it (the
    // idle backoff can stretch the 50 ms cadence to at most
    // 400 ms).
    CHECK(finished_within(stage.f2, 10000));
    check_cycle_resolved(rig, stage);
    rig.scheduler.stop();
}

// ----------------------------------------------------------------
// Every trigger disabled: no thread, no background checkpoint —
// and run_task_now still works, running the task synchronously
// on this thread.
// ----------------------------------------------------------------
void disabled_no_thread() {
    const std::string base = scratch_path("disabled");
    cleanup(base);
    auto inner = create_inner(base,
                              "checkpoint.interval_seconds = 0\n"
                              "checkpoint.wal_threshold_bytes = 0\n"
                              "vacuum.interval_seconds = 0\n"
                              "vacuum.dead_percent_threshold = 0\n"
                              "vacuum.delete_threshold = 0\n"
                              "deadlock.detection_interval_ms = 0\n");
    CHECK(inner.has_value());
    if (!inner) return;
    Scheduler& scheduler = inner.value()->scheduler();
    CHECK(!scheduler.thread_running());
    const Lsn at_open = inner.value()->meta_snapshot().last_checkpoint_lsn;
    CHECK(at_open != 0);
    std::this_thread::sleep_for(300ms);
    // Nothing ran in the background.
    CHECK(inner.value()->meta_snapshot().last_checkpoint_lsn == at_open);
    CHECK(!scheduler.thread_running());
    // The hook runs the checkpoint inline, synchronously.
    auto ran = scheduler.run_task_now("checkpoint");
    CHECK(ran.has_value());
    CHECK(inner.value()->meta_snapshot().last_checkpoint_lsn != at_open);
    // The vacuum task answers kIdle on an empty database; an
    // unknown name is an InvalidArgument, not a hang or a
    // crash.
    auto vacuum = scheduler.run_task_now("vacuum");
    CHECK(vacuum.has_value());
    if (vacuum) CHECK(vacuum.value() == TaskOutcome::kIdle);
    auto unknown = scheduler.run_task_now("nonexistent");
    CHECK(!unknown.has_value());
    if (!unknown) {
        CHECK(unknown.error().error == Error::InvalidArgument);
    }
    CHECK(inner.value()->shutdown().has_value());
    cleanup(base);
}

// ----------------------------------------------------------------
// A synchronous checkpoint through the hook, with a thread
// running (the deadlock interval keeps one alive): the meta
// page has advanced by the time the call returns.
// ----------------------------------------------------------------
void run_task_now_checkpoint() {
    const std::string base = scratch_path("now");
    cleanup(base);
    auto inner = create_inner(base,
                              "checkpoint.interval_seconds = 0\n"
                              "checkpoint.wal_threshold_bytes = 0\n"
                              "vacuum.interval_seconds = 0\n"
                              "deadlock.detection_interval_ms = 100\n");
    CHECK(inner.has_value());
    if (!inner) return;
    CHECK(inner.value()->scheduler().thread_running());
    const Lsn at_open = inner.value()->meta_snapshot().last_checkpoint_lsn;
    auto ran = inner.value()->scheduler().run_task_now("checkpoint");
    CHECK(ran.has_value());
    CHECK(inner.value()->meta_snapshot().last_checkpoint_lsn != at_open);
    CHECK(inner.value()->shutdown().has_value());
    cleanup(base);
}

// ----------------------------------------------------------------
// Shutdown during a long interval returns promptly: the thread
// is parked on the condition variable, and stop wakes it. The
// destructor path (no shutdown at all) joins the same way.
// ----------------------------------------------------------------
void shutdown_during_interval_prompt() {
    const std::string conf_text =
        "checkpoint.interval_seconds = 3600\n"
        "checkpoint.wal_threshold_bytes = 0\n"
        "vacuum.interval_seconds = 0\n"
        "deadlock.detection_interval_ms = 0\n";
    const std::string base = scratch_path("prompt");
    cleanup(base);
    {
        auto inner = create_inner(base, conf_text);
        CHECK(inner.has_value());
        if (!inner) return;
        CHECK(inner.value()->scheduler().thread_running());
        const auto start = std::chrono::steady_clock::now();
        CHECK(inner.value()->shutdown().has_value());
        CHECK(std::chrono::steady_clock::now() - start < 2s);
    }
    cleanup(base);
    // Scope exit without shutdown: the DbInner destructor's
    // internal close stops and joins the thread first.
    const std::string base2 = scratch_path("prompt-drop");
    cleanup(base2);
    const auto start = std::chrono::steady_clock::now();
    {
        auto inner = create_inner(base2, conf_text);
        CHECK(inner.has_value());
        if (inner) CHECK(inner.value()->scheduler().thread_running());
    }  // the DbInner is destroyed here
    CHECK(std::chrono::steady_clock::now() - start < 2s);
    cleanup(base2);
}

// ----------------------------------------------------------------
// A permanently failing task: logged at ERROR, backed off (its
// attempts grow sparse), and the scheduler keeps running its
// sibling tasks and stays stoppable.
// ----------------------------------------------------------------
void failing_task_keeps_scheduler_alive() {
    const std::string log_path = scratch_path("standalone.log");
    ::unlink(log_path.c_str());
    TextLogSettings settings;
    settings.file = log_path;
    settings.min_level = TextLogLevel::kDebug;
    TextLog log(settings);
    Scheduler scheduler(log, 3600s);
    std::atomic<int> flaky_attempts{0};
    std::atomic<int> healthy_runs{0};
    TaskSpec flaky;
    flaky.name = "flaky";
    flaky.interval = 100ms;
    flaky.run = [&flaky_attempts](TaskTrigger)
        -> std::expected<TaskOutcome, ErrorState> {
        ++flaky_attempts;
        return std::unexpected(ErrorState{Error::Io});
    };
    scheduler.register_task(std::move(flaky));
    TaskSpec healthy;
    healthy.name = "healthy";
    healthy.interval = 100ms;
    healthy.priority = 1;
    healthy.run = [&healthy_runs](TaskTrigger)
        -> std::expected<TaskOutcome, ErrorState> {
        ++healthy_runs;
        return TaskOutcome::kDidWork;
    };
    scheduler.register_task(std::move(healthy));
    scheduler.start();
    CHECK(scheduler.thread_running());
    const bool progressed = poll_until(
        [&] { return healthy_runs.load() >= 2 && flaky_attempts.load() >= 1; },
        5s);
    CHECK(progressed);
    CHECK(scheduler.thread_running());
    // The failure is in the log, naming the task.
    const bool logged = poll_until(
        [&] {
            return read_text_file(log_path).find("task flaky failed") !=
                   std::string::npos;
        },
        5s);
    CHECK(logged);
    // Backoff sparsity: over the next second the failing task
    // is retried strictly less often than the healthy one runs
    // (its effective interval has doubled at least twice by
    // now, while a working task's resets to 100 ms).
    const int flaky_before = flaky_attempts.load();
    const int healthy_before = healthy_runs.load();
    std::this_thread::sleep_for(1s);
    const int flaky_delta = flaky_attempts.load() - flaky_before;
    const int healthy_delta = healthy_runs.load() - healthy_before;
    CHECK(flaky_delta < healthy_delta);
    const auto start = std::chrono::steady_clock::now();
    scheduler.stop();
    CHECK(std::chrono::steady_clock::now() - start < 2s);
    ::unlink(log_path.c_str());
}

// ----------------------------------------------------------------
// A task that overruns its interval does not queue duplicate
// runs: bodies never overlap, and the run count over a window
// reflects coalescing (interval measured from completion), not
// one queued run per missed deadline.
// ----------------------------------------------------------------
void overrun_coalescing() {
    const std::string log_path = scratch_path("overrun.log");
    ::unlink(log_path.c_str());
    TextLogSettings settings;
    settings.file = log_path;
    TextLog log(settings);
    Scheduler scheduler(log, 3600s);
    std::atomic<int> in_flight{0};
    std::atomic<int> max_in_flight{0};
    std::atomic<int> runs{0};
    TaskSpec slow;
    slow.name = "slow";
    slow.interval = 100ms;
    slow.run = [&](TaskTrigger) -> std::expected<TaskOutcome, ErrorState> {
        const int now = ++in_flight;
        int seen = max_in_flight.load();
        while (now > seen &&
               !max_in_flight.compare_exchange_weak(seen, now)) {
        }
        std::this_thread::sleep_for(350ms);
        --in_flight;
        ++runs;
        return TaskOutcome::kDidWork;
    };
    scheduler.register_task(std::move(slow));
    scheduler.start();
    std::this_thread::sleep_for(1200ms);
    scheduler.stop();
    CHECK(max_in_flight.load() == 1);
    CHECK(runs.load() >= 2);
    CHECK(runs.load() <= 5);
    ::unlink(log_path.c_str());
}

// ----------------------------------------------------------------
// WAL poison at the Db level (the RLIMIT_FSIZE technique of
// the shutdown suite): the interval checkpoint fails against
// the poisoned WAL, the scheduler logs the suspension of
// WAL-dependent tasks once at ERROR and stops attempting them,
// and shutdown reports the poison.
// ----------------------------------------------------------------
void wal_poison_suspends_wal_tasks() {
    const std::string base = scratch_path("poison");
    cleanup(base);
    const std::string log_path = base + ".log";
    auto db = open_db(base,
                      "checkpoint.interval_seconds = 1\n"
                      "checkpoint.wal_threshold_bytes = 0\n"
                      "vacuum.interval_seconds = 0\n"
                      "deadlock.detection_interval_ms = 0\n"
                      "log.file = " +
                          log_path + "\n");
    CHECK(db.has_value());
    if (!db) return;
    commit_kv(db.value(), "base", "1");
    // Poison the WAL: cap the file size at its current length
    // so the phantom commit's flush fails and latches the
    // sticky error.
    const auto wal_size =
        std::filesystem::file_size(base + ".wal.0000000001");
    {
        auto tx = db.value().begin();
        CHECK(tx.has_value());
        if (!tx) return;
        CHECK(tx.value().put("phantom", bytes_of("evil")).has_value());
        struct rlimit saved {};
        CHECK(::getrlimit(RLIMIT_FSIZE, &saved) == 0);
        const auto old_handler = std::signal(SIGXFSZ, SIG_IGN);
        struct rlimit capped = saved;
        capped.rlim_cur = static_cast<rlim_t>(wal_size);
        CHECK(::setrlimit(RLIMIT_FSIZE, &capped) == 0);
        auto committed = tx.value().commit();
        CHECK(::setrlimit(RLIMIT_FSIZE, &saved) == 0);
        std::signal(SIGXFSZ, old_handler);
        CHECK(!committed.has_value());
        if (!committed) CHECK(committed.error().error == Error::Io);
    }
    // The scheduler notices: an interval checkpoint attempt
    // fails against the poisoned WAL, and the suspension line
    // is logged at ERROR.
    const bool suspended = poll_until(
        [&] {
            return read_text_file(log_path).find("suspended") !=
                   std::string::npos;
        },
        10s);
    CHECK(suspended);
    // ... and exactly once, however long the scheduler idles
    // afterwards (00 section 6.3: logged once, then it stops
    // attempting WAL-dependent tasks until shutdown).
    std::this_thread::sleep_for(1500ms);
    CHECK(count_occurrences(read_text_file(log_path), "suspended") == 1);
    // Shutdown on a poisoned database reports the error.
    auto shut = db.value().shutdown();
    CHECK(!shut.has_value());
    if (!shut) CHECK(shut.error().error == Error::Io);
    cleanup(base);
}

}  // namespace

int main() {
    interval_checkpoint();
    sweep_via_run_task_now();
    sweep_via_interval();
    disabled_no_thread();
    run_task_now_checkpoint();
    shutdown_during_interval_prompt();
    failing_task_keeps_scheduler_alive();
    overrun_coalescing();
    wal_poison_suspends_wal_tasks();
    if (failures == 0) {
        std::printf("scheduler_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "scheduler_test: %d failure(s)\n", failures);
    return 1;
}
