// Lock manager tests for the WAITING lock manager and its
// deadlock detector (design-mvcc/02): the grant rule, strict
// FIFO queues with no barging, upgrades at the queue head,
// deadlock victim selection (02 section 5.1), lock-wait
// timeouts, shutdown interruption, and a many-thread stress
// with a global invariant. Two scenarios run end-to-end through
// the public Db API: a deadlock victim's failed commit, and a
// shutdown that must not hang behind a blocked waiter. Plain
// main() + checks, in the style of the other suites. Worker
// threads never CHECK directly; they record failures through
// atomics and the main thread reports.

#include <array>
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <future>
#include <random>
#include <string>
#include <thread>
#include <vector>

#include <unistd.h>

#include "jomodb/jomodb.hpp"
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

constexpr LockMode kS = LockMode::kShared;
constexpr LockMode kX = LockMode::kExclusive;
constexpr LockResult kGranted = LockResult::kGranted;

// Runs one acquire on its own thread; the future carries its
// result. Tests use finished_within to distinguish "still
// blocked" from "completed" without ever blocking the main
// thread on a request that is supposed to wait.
std::future<LockResult> acquire_async(LockManager& locks, TxId tx,
                                      std::string key, LockMode mode) {
    return std::async(std::launch::async,
                      [&locks, tx, key = std::move(key), mode] {
                          return locks.acquire(tx, key, mode);
                      });
}

template <typename T>
bool finished_within(std::future<T>& future, int ms) {
    return future.wait_for(std::chrono::milliseconds(ms)) ==
           std::future_status::ready;
}

void sleep_ms(int ms) {
    std::this_thread::sleep_for(std::chrono::milliseconds(ms));
}

// ------------------------------------------------------------------
// The grant rule, for requests that never have to wait
// ------------------------------------------------------------------

void grant_matrix() {
    LockManager locks;
    // S/S coexist.
    CHECK(locks.acquire(1, "a", kS) == kGranted);
    CHECK(locks.acquire(2, "a", kS) == kGranted);
    // Re-requesting what you hold succeeds trivially, either mode
    // (an S holder asking S again; then, once it is the only
    // holder, the upgrade is granted on the spot).
    CHECK(locks.acquire(1, "a", kS) == kGranted);
    locks.release_all(2, {"a"});
    CHECK(locks.acquire(1, "a", kX) == kGranted);
    CHECK(locks.acquire(1, "a", kS) == kGranted);
    CHECK(locks.acquire(1, "a", kX) == kGranted);
    locks.release_all(1, {"a"});
    // After release, the key is free again.
    CHECK(locks.acquire(2, "a", kX) == kGranted);
    locks.release_all(2, {"a"});
}

void disjoint_keys_do_not_interfere() {
    LockManager locks;
    CHECK(locks.acquire(1, "alpha", kX) == kGranted);
    CHECK(locks.acquire(2, "beta", kX) == kGranted);
    CHECK(locks.acquire(3, "gamma", kS) == kGranted);
    // The same key in another case is a different key (byte-exact).
    CHECK(locks.acquire(2, "Alpha", kX) == kGranted);
    locks.release_all(1, {"alpha"});
    locks.release_all(2, {"beta", "Alpha"});
    locks.release_all(3, {"gamma"});
}

void release_only_own_locks() {
    LockManager locks;
    CHECK(locks.acquire(1, "k", kS) == kGranted);
    CHECK(locks.acquire(2, "k", kS) == kGranted);
    // Releasing tx 1's hold leaves tx 2's intact: an X request
    // still has to wait for tx 2...
    locks.release_all(1, {"k"});
    auto blocked = acquire_async(locks, 3, "k", kX);
    CHECK(!finished_within(blocked, 150));
    // ...and is granted the moment tx 2 releases.
    locks.release_all(2, {"k"});
    CHECK(finished_within(blocked, 5000));
    CHECK(blocked.get() == kGranted);
    locks.release_all(3, {"k"});
    // Releasing a lock the transaction does not hold is a no-op.
    locks.release_all(9, {"k", "never-held"});
    CHECK(locks.acquire(9, "k", kX) == kGranted);
    locks.release_all(9, {"k"});
}

void many_keys_release_all() {
    LockManager locks;
    std::vector<std::string> keys;
    for (int i = 0; i < 200; ++i) {
        keys.push_back("key-" + std::to_string(i));
    }
    for (const auto& key : keys) {
        CHECK(locks.acquire(5, key, kX) == kGranted);
    }
    // The held keys block another transaction (spot-checked: a
    // waiting request, not an immediate denial, is the point).
    auto blocked = acquire_async(locks, 6, keys[123], kS);
    CHECK(!finished_within(blocked, 150));
    locks.release_all(5, keys);
    CHECK(finished_within(blocked, 5000));
    CHECK(blocked.get() == kGranted);
    locks.release_all(6, {keys[123]});
    // And with everything released, every key is free again.
    for (const auto& key : keys) {
        CHECK(locks.acquire(6, key, kX) == kGranted);
        locks.release_all(6, {key});
    }
}

// ------------------------------------------------------------------
// Waiting, FIFO, upgrades (02 sections 1.1–1.3)
// ------------------------------------------------------------------

void blocking_acquire_unblocks_on_release() {
    LockManager locks;
    CHECK(locks.acquire(1, "a", kX) == kGranted);
    auto waiter = acquire_async(locks, 2, "a", kX);
    CHECK(!finished_within(waiter, 150));  // genuinely blocked
    locks.release_all(1, {"a"});
    CHECK(finished_within(waiter, 5000));
    CHECK(waiter.get() == kGranted);
    locks.release_all(2, {"a"});
    // A shared request likewise waits behind an exclusive holder.
    CHECK(locks.acquire(1, "a", kX) == kGranted);
    auto reader = acquire_async(locks, 2, "a", kS);
    CHECK(!finished_within(reader, 150));
    locks.release_all(1, {"a"});
    CHECK(finished_within(reader, 5000));
    CHECK(reader.get() == kGranted);
    locks.release_all(2, {"a"});
}

void fifo_no_barging() {
    LockManager locks;
    // Tx 1 holds Shared. Tx 2's Exclusive queues behind it. Tx 3's
    // Shared is compatible with tx 1's holding but must NOT barge
    // ahead of the queued writer (02 section 1.2): it waits too.
    CHECK(locks.acquire(1, "k", kS) == kGranted);
    auto writer = acquire_async(locks, 2, "k", kX);
    CHECK(!finished_within(writer, 150));
    auto reader = acquire_async(locks, 3, "k", kS);
    CHECK(!finished_within(reader, 150));  // no barging
    // Releasing the holder grants the writer first (FIFO head);
    // the reader still waits, now on the writer's Exclusive.
    locks.release_all(1, {"k"});
    CHECK(finished_within(writer, 5000));
    CHECK(writer.get() == kGranted);
    CHECK(!finished_within(reader, 150));
    locks.release_all(2, {"k"});
    CHECK(finished_within(reader, 5000));
    CHECK(reader.get() == kGranted);
    locks.release_all(3, {"k"});
}

void upgrade_jumps_the_queue() {
    LockManager locks;
    CHECK(locks.acquire(1, "k", kS) == kGranted);
    CHECK(locks.acquire(2, "k", kS) == kGranted);
    // A fresh writer queues at the tail.
    auto writer = acquire_async(locks, 3, "k", kX);
    CHECK(!finished_within(writer, 150));
    // Tx 1's upgrade goes to the HEAD of the queue (02 section
    // 1.3), ahead of the waiting writer, and waits only for the
    // other holder.
    auto upgrade = acquire_async(locks, 1, "k", kX);
    CHECK(!finished_within(upgrade, 150));
    locks.release_all(2, {"k"});
    CHECK(finished_within(upgrade, 5000));
    CHECK(upgrade.get() == kGranted);
    // The writer still waits — now on tx 1's Exclusive.
    CHECK(!finished_within(writer, 150));
    locks.release_all(1, {"k"});
    CHECK(finished_within(writer, 5000));
    CHECK(writer.get() == kGranted);
    locks.release_all(3, {"k"});
}

// ------------------------------------------------------------------
// Deadlock detection (02 sections 3–5)
// ------------------------------------------------------------------

// Collects the lock manager's text-log events for inspection.
struct EventSink {
    std::mutex mutex;
    std::vector<std::string> messages;
    LockManager::EventFn fn() {
        return [this](std::string_view message) {
            std::lock_guard<std::mutex> lock(mutex);
            messages.emplace_back(message);
        };
    }
    bool saw(std::string_view needle) {
        std::lock_guard<std::mutex> lock(mutex);
        for (const std::string& m : messages) {
            if (m.find(needle) != std::string::npos) return true;
        }
        return false;
    }
};

void deadlock_two_transactions() {
    LockManager locks;
    EventSink events;
    locks.set_event_fn(events.fn());
    CHECK(locks.acquire(1, "a", kX) == kGranted);
    CHECK(locks.acquire(2, "b", kX) == kGranted);
    // Tx 1 waits for "b"; with nobody else waiting there is no
    // cycle yet, so it simply blocks.
    auto blocked = acquire_async(locks, 1, "b", kX);
    CHECK(!finished_within(blocked, 200));
    // Tx 2 asking for "a" closes the cycle. Equal work (no
    // provider wired), equal locks held: the youngest — tx 2,
    // the requester itself — is the victim (02 section 5.1), and
    // its acquire fails as a deadlock victim at once.
    CHECK(locks.acquire(2, "a", kX) == LockResult::kDeadlockVictim);
    CHECK(events.saw("deadlock"));
    // The victim's abort (release) unblocks the other party,
    // which completes normally.
    locks.release_all(2, {"b"});
    CHECK(finished_within(blocked, 5000));
    CHECK(blocked.get() == kGranted);
    locks.release_all(1, {"a", "b"});
    // No phantom cycle remains for a later sweep.
    CHECK(locks.detect_deadlocks() == 0);
}

void deadlock_three_cycle() {
    LockManager locks;
    CHECK(locks.acquire(1, "a", kX) == kGranted);
    CHECK(locks.acquire(2, "b", kX) == kGranted);
    CHECK(locks.acquire(3, "c", kX) == kGranted);
    auto first = acquire_async(locks, 1, "b", kX);   // 1 -> 2
    CHECK(!finished_within(first, 150));
    auto second = acquire_async(locks, 2, "c", kX);  // 2 -> 3
    CHECK(!finished_within(second, 150));
    // Tx 3 asking for "a" closes 1 -> 2 -> 3 -> 1. All criteria
    // tie, so the youngest (tx 3) is the victim; the other two
    // are unaffected and proceed in turn as locks are released.
    CHECK(locks.acquire(3, "a", kX) == LockResult::kDeadlockVictim);
    locks.release_all(3, {"c"});
    CHECK(finished_within(second, 5000));
    CHECK(second.get() == kGranted);
    locks.release_all(2, {"b"});
    CHECK(finished_within(first, 5000));
    CHECK(first.get() == kGranted);
    locks.release_all(1, {"a", "b"});
    locks.release_all(2, {"c"});
}

void deadlock_victim_is_least_work() {
    LockManager locks;
    // Criterion 1 dominates youth (02 section 5.1): tx 1 is the
    // OLDER transaction but has written less, so tx 1 — not the
    // younger tx 2 — is the victim, even though tx 1 is also the
    // requester whose check found the cycle.
    locks.set_update_count_fn([](TxId tx) -> std::uint64_t {
        if (tx == 1) return 1;
        if (tx == 2) return 5;
        return 0;
    });
    CHECK(locks.acquire(1, "a", kX) == kGranted);
    CHECK(locks.acquire(2, "b", kX) == kGranted);
    auto blocked = acquire_async(locks, 2, "a", kX);  // 2 -> 1
    CHECK(!finished_within(blocked, 200));
    CHECK(locks.acquire(1, "b", kX) == LockResult::kDeadlockVictim);
    locks.release_all(1, {"a"});
    CHECK(finished_within(blocked, 5000));
    CHECK(blocked.get() == kGranted);
    locks.release_all(2, {"a", "b"});
}

void deadlock_victim_fewest_locks_tiebreak() {
    LockManager locks;
    // Equal work (no provider): criterion 2 picks the cycle
    // member holding fewer locks — tx 2 (one lock) over tx 1
    // (two locks).
    CHECK(locks.acquire(1, "a", kX) == kGranted);
    CHECK(locks.acquire(1, "a2", kX) == kGranted);
    CHECK(locks.acquire(2, "b", kX) == kGranted);
    auto blocked = acquire_async(locks, 1, "b", kX);  // 1 -> 2
    CHECK(!finished_within(blocked, 200));
    CHECK(locks.acquire(2, "a", kX) == LockResult::kDeadlockVictim);
    locks.release_all(2, {"b"});
    CHECK(finished_within(blocked, 5000));
    CHECK(blocked.get() == kGranted);
    locks.release_all(1, {"a", "a2", "b"});
}

// ------------------------------------------------------------------
// Timeout and interruption (02 section 5.3)
// ------------------------------------------------------------------

void lock_wait_timeout() {
    LockManager locks;
    EventSink events;
    locks.set_event_fn(events.fn());
    locks.set_lock_wait_timeout_ms(150);
    CHECK(locks.acquire(1, "k", kX) == kGranted);
    const auto started = std::chrono::steady_clock::now();
    const LockResult result = locks.acquire(2, "k", kX);
    const auto elapsed =
        std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now() - started);
    CHECK(result == LockResult::kTimeout);
    // It waited out its per-request budget — neither failed fast
    // nor waited for the 5 s default.
    CHECK(elapsed.count() >= 140);
    CHECK(elapsed.count() < 3000);
    CHECK(events.saw("timeout"));
    // The timed-out transaction can still abort cleanly: its
    // waiter removed itself, the grant pass ran, and once the
    // holder releases, the same transaction acquires afresh.
    locks.release_all(2, {});  // the abort's (empty) release
    locks.release_all(1, {"k"});
    CHECK(locks.acquire(2, "k", kX) == kGranted);
    locks.release_all(2, {"k"});
    // The budget is per-request: an uncontended acquire never
    // waits at all, whatever the budget.
    CHECK(locks.acquire(2, "other", kX) == kGranted);
    locks.release_all(2, {"other"});
}

void interrupt_wakes_waiters() {
    LockManager locks;
    locks.set_lock_wait_timeout_ms(0);  // wait indefinitely
    CHECK(locks.acquire(1, "k", kX) == kGranted);
    auto blocked = acquire_async(locks, 2, "k", kX);
    CHECK(!finished_within(blocked, 150));
    // Shutdown's interrupt (02 section 5.3): the waiter wakes
    // with kInterrupted instead of sleeping forever, and later
    // acquires fail fast.
    locks.interrupt_all_waits();
    CHECK(finished_within(blocked, 5000));
    CHECK(blocked.get() == LockResult::kInterrupted);
    CHECK(locks.acquire(3, "k", kS) == LockResult::kInterrupted);
    locks.release_all(1, {"k"});
}

// ------------------------------------------------------------------
// Stress: no lost wakeup, exclusion invariant (02 section 7)
// ------------------------------------------------------------------

void stress_no_lost_wakeup() {
    LockManager locks;
    locks.set_lock_wait_timeout_ms(2000);
    constexpr int kThreads = 8;
    constexpr int kIterations = 120;
    constexpr int kKeys = 4;
    std::array<std::atomic<bool>, kKeys> held{};
    for (auto& h : held) h.store(false);
    std::atomic<int> violations{0};
    std::atomic<int> thread_failures{0};
    std::atomic<long> retries{0};
    std::atomic<bool> stop_sweeper{false};

    // The background scheduler's role (00 section 6): a periodic
    // sweep alongside the workers' own on-wait checks.
    std::thread sweeper([&] {
        while (!stop_sweeper.load()) {
            locks.detect_deadlocks();
            sleep_ms(5);
        }
    });

    auto worker = [&](int t) {
        const TxId tx = static_cast<TxId>(100 + t);
        std::mt19937 rng(static_cast<unsigned>(1234 + t));
        int completed = 0;
        long attempts = 0;
        while (completed < kIterations && attempts < 20000) {
            ++attempts;
            int a = static_cast<int>(rng() % kKeys);
            int b = static_cast<int>(rng() % kKeys);
            if (a == b) b = (b + 1) % kKeys;
            const std::string ka = "stress-" + std::to_string(a);
            const std::string kb = "stress-" + std::to_string(b);
            // Two keys per iteration, in per-thread random
            // order: opposite orders across threads make real
            // deadlocks, which detection must break. A victim or
            // timeout outcome aborts and retries the iteration —
            // the application's contract (02 section 5.2).
            if (locks.acquire(tx, ka, kX) != kGranted) {
                ++retries;
                locks.release_all(tx, {ka, kb});
                continue;
            }
            // Global invariant: an exclusive key has exactly one
            // holder at a time. The flag is exchanged under the
            // lock; a double grant would find it already set.
            if (held[a].exchange(true)) ++violations;
            if (locks.acquire(tx, kb, kX) != kGranted) {
                ++retries;
                held[a].store(false);
                locks.release_all(tx, {ka, kb});
                continue;
            }
            if (held[b].exchange(true)) ++violations;
            held[b].store(false);
            held[a].store(false);
            locks.release_all(tx, {ka, kb});
            ++completed;
        }
        if (completed != kIterations) ++thread_failures;
    };

    std::vector<std::future<void>> futures;
    for (int t = 0; t < kThreads; ++t) {
        futures.push_back(std::async(std::launch::async, worker, t));
    }
    for (auto& future : futures) {
        if (!finished_within(future, 60000)) {
            // A lost wakeup would hang a worker forever; fail
            // loudly instead of hanging the suite.
            std::fprintf(stderr,
                         "FAIL: stress worker did not finish "
                         "(lost wakeup?)\n");
            std::exit(1);
        }
        future.get();
    }
    stop_sweeper.store(true);
    sweeper.join();

    CHECK(violations.load() == 0);
    CHECK(thread_failures.load() == 0);
    // The table drained completely: no phantom holders or
    // waiters remain on any key.
    for (int k = 0; k < kKeys; ++k) {
        const std::string key = "stress-" + std::to_string(k);
        CHECK(locks.acquire(999, key, kX) == kGranted);
        locks.release_all(999, {key});
    }
    CHECK(locks.detect_deadlocks() == 0);
}

// ------------------------------------------------------------------
// End-to-end, through the public Db API
// ------------------------------------------------------------------

std::string scratch_path(const char* name) {
    return "/tmp/jomodb-lock-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

std::vector<std::byte> bytes_of(std::string_view text) {
    std::vector<std::byte> out;
    for (const char c : text) out.push_back(static_cast<std::byte>(c));
    return out;
}

std::string string_of(const std::vector<std::byte>& bytes) {
    std::string out;
    for (const std::byte b : bytes) out.push_back(static_cast<char>(b));
    return out;
}

void db_deadlock_victim_aborts_and_commit_fails() {
    const std::string path = scratch_path("db-deadlock");
    jomodb_test::remove_db_files(path);
    auto opened = Db::open(path);
    CHECK(opened.has_value());
    if (!opened) return;
    Db db = opened.value();
    auto t1 = db.begin();
    auto t2 = db.begin();
    CHECK(t1.has_value() && t2.has_value());
    if (!t1 || !t2) return;
    CHECK(t1->put("a", bytes_of("1")).has_value());
    CHECK(t2->put("b", bytes_of("2")).has_value());
    // Tx 1 blocks writing "b": tx 2 holds its lock.
    auto blocked = std::async(std::launch::async, [&] {
        return t1->put("b", bytes_of("3"));
    });
    CHECK(!finished_within(blocked, 200));
    // Tx 2 writing "a" closes the cycle. Victim selection (the
    // DbInner registry supplies equal write counts; one lock
    // each) falls to the youngest: tx 2. Its put reports
    // TxAborted — the public taxonomy of 02 section 5.2 — and
    // the transaction is finished, so its commit fails.
    const auto victim_put = t2->put("a", bytes_of("9"));
    CHECK(!victim_put.has_value());
    CHECK(victim_put.error().error == Error::TxAborted);
    CHECK(!t2->commit().has_value());
    // Tx 1's blocked put proceeds against the restored state
    // (tx 2's "b" was rolled back) and commits.
    const auto unblocked = blocked.get();
    CHECK(unblocked.has_value());
    CHECK(t1->commit().has_value());
    auto t3 = db.begin();
    CHECK(t3.has_value());
    if (t3) {
        const auto a = t3->get("a");
        const auto b = t3->get("b");
        CHECK(a.has_value() && string_of(a.value()) == "1");
        CHECK(b.has_value() && string_of(b.value()) == "3");
        CHECK(t3->commit().has_value());
    }
    CHECK(db.shutdown().has_value());
    jomodb_test::remove_db_files(path);
}

void db_shutdown_with_blocked_waiter() {
    const std::string path = scratch_path("db-shutdown-waiter");
    jomodb_test::remove_db_files(path);
    auto opened = Db::open(path);
    CHECK(opened.has_value());
    if (!opened) return;
    Db db = opened.value();
    auto t1 = db.begin();
    auto t2 = db.begin();
    CHECK(t1.has_value() && t2.has_value());
    if (!t1 || !t2) return;
    CHECK(t1->put("a", bytes_of("1")).has_value());  // tx 1 holds "a"
    // Tx 2 blocks on the same key, indefinitely (the default
    // wait budget is 5 s; shutdown must not wait for it).
    auto blocked = std::async(std::launch::async, [&] {
        return t2->put("a", bytes_of("2"));
    });
    CHECK(!finished_within(blocked, 200));
    const auto started = std::chrono::steady_clock::now();
    const auto shut = db.shutdown();
    const auto elapsed =
        std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now() - started);
    CHECK(shut.has_value());
    CHECK(elapsed.count() < 10000);  // returned, did not hang
    // The blocked operation failed with DbClosed (the interrupt
    // path of 02 section 5.3), and tx 1 — aborted by the
    // shutdown — cannot commit either.
    const auto result = blocked.get();
    CHECK(!result.has_value());
    CHECK(result.error().error == Error::DbClosed);
    CHECK(!t1->commit().has_value());
    jomodb_test::remove_db_files(path);
}

}  // namespace

int main() {
    grant_matrix();
    disjoint_keys_do_not_interfere();
    release_only_own_locks();
    many_keys_release_all();
    blocking_acquire_unblocks_on_release();
    fifo_no_barging();
    upgrade_jumps_the_queue();
    deadlock_two_transactions();
    deadlock_three_cycle();
    deadlock_victim_is_least_work();
    deadlock_victim_fewest_locks_tiebreak();
    lock_wait_timeout();
    interrupt_wakes_waiters();
    stress_no_lost_wakeup();
    db_deadlock_victim_aborts_and_commit_fails();
    db_shutdown_with_blocked_waiter();
    if (failures == 0) {
        std::printf("lock_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "lock_test: %d failure(s)\n", failures);
    return 1;
}
