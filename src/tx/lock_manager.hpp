#pragma once

// Lock manager (design-mvcc/02-deadlock-detection.md): strict
// two-phase locking over per-key entries, with WAITING requests —
// the no-wait rule of the original design is retired (01 section
// 1). A request that cannot be granted joins a per-key FIFO wait
// queue and sleeps on its own condition variable; waiting makes
// deadlock possible, so the manager also carries the wait-for
// graph machinery of 02: an on-wait targeted check when a request
// is about to block, and a full sweep entry point the background
// scheduler calls periodically.
//
// The table is striped (decision D15): 64 stripes, one mutex per
// stripe, one entry per key, so transactions locking disjoint
// keys do not serialize on lock-manager internals. The
// granularity is the entry — one key — and there are no coarser
// modes (no page, range, or table locks) at all. Page latches
// are NOT part of this system and are never waited on here (02
// section 6 gives the exclusion argument; its load-bearing
// clause is that no thread waits for a key lock while holding a
// page latch, and the transaction layer upholds it by acquiring
// key locks before descending into the tree).

#include <array>
#include <atomic>
#include <condition_variable>
#include <cstddef>
#include <cstdint>
#include <deque>
#include <functional>
#include <mutex>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "storage/page.hpp"

namespace jomodb {

enum class LockMode { kShared, kExclusive };

// The outcome of a LockManager::acquire call (02 section 5).
// Only kGranted means the lock is now held. Every other outcome
// ends the requesting transaction: its thread runs the ordinary
// abort procedure itself (the detector never aborts another
// transaction directly, 02 section 5.2) and the blocked
// operation reports through the public API — Error::TxAborted
// for a deadlock victim or a timeout, Error::DbClosed for an
// interruption — so the public error taxonomy is unchanged and
// the distinction lives only here and in the text log.
enum class LockResult {
    kGranted,         // the lock is held by the requesting transaction
    kDeadlockVictim,  // the deadlock detector chose this transaction
    kTimeout,         // the per-request wait budget expired (02 5.3)
    kInterrupted,     // interrupt_all_waits() (shutdown) or teardown
};

inline constexpr std::size_t kLockStripes = 64;  // tunable (LOCK_STRIPES)

class LockManager {
  public:
    LockManager() = default;
    LockManager(const LockManager&) = delete;
    LockManager& operator=(const LockManager&) = delete;

    // ---- Configuration and hooks --------------------------------
    // Wired by DbInner once, before the first transaction begins;
    // none of these is safe to change while waits are in flight.

    // The per-request wait budget (config tx.lock_wait_timeout_ms,
    // default 5000; 0 = wait indefinitely — deadlock detection
    // still applies). Each acquire call gets a fresh budget (02
    // section 5.3, OD-5).
    void set_lock_wait_timeout_ms(std::uint64_t ms) {
        lock_wait_timeout_ms_.store(ms);
    }

    // Victim selection's first input (02 section 5.1): how many
    // Update records a transaction has written, read from the
    // transaction registry by whoever owns it (DbInner wires its
    // registry here). An unset provider — or a transaction the
    // provider reports 0 for — counts as no work done; the
    // remaining criteria (fewest locks held, counted from the
    // lock table itself; then youngest) still apply in order.
    using UpdateCountFn = std::function<std::uint64_t(TxId)>;
    void set_update_count_fn(UpdateCountFn fn) {
        update_count_fn_ = std::move(fn);
    }

    // Event sink for the text log (00 section 5 lists "each
    // deadlock detection that aborts a victim" as a WARN event;
    // timeouts are logged the same way so the log distinguishes
    // what the API deliberately does not). Called with a complete
    // message and with no lock-manager mutex held. Messages never
    // contain key bytes: keys are user data.
    using EventFn = std::function<void(std::string_view message)>;
    void set_event_fn(EventFn fn) { event_fn_ = std::move(fn); }

    // Test hook: enables/disables the on-wait targeted check
    // (02 section 3, trigger 2). The check is a latency
    // optimisation, not a correctness requirement — the
    // periodic sweep is the mechanism of record — so a test
    // that needs a deadlock to survive until the SWEEP
    // resolves it turns the check off here; with it on, the
    // request that closes a cycle resolves the cycle itself
    // and no sweep-only resolution can ever be staged.
    // DbInner never calls this (production keeps the check);
    // unlike the setters above it may be flipped while waits
    // are in flight, since it only gates whether a check runs.
    void set_on_wait_check_enabled(bool enabled) {
        on_wait_check_enabled_.store(enabled);
    }

    // ---- The lock operations ------------------------------------

    // Acquires `mode` on `key` for `tx`, waiting if necessary
    // (02 section 1.1). Re-acquisition by a holder in an equal or
    // stronger mode succeeds immediately and never queues; a
    // shared-to-exclusive upgrade queues at the HEAD of the wait
    // queue (02 section 1.3). A request that is about to block
    // first runs the targeted deadlock check of 02 section 3, so
    // a cycle this request closes is resolved without waiting
    // for the sweep. Held locks are released only by release_all
    // at the transaction's terminal transition (strict 2PL).
    LockResult acquire(TxId tx, std::string_view key, LockMode mode);

    // Releases every lock in `keys` held by `tx` (the
    // transaction's lock list). One stripe mutex is taken at a
    // time, never two (02 section 1.4); each affected entry's
    // grant pass runs, and an entry left with no holders and no
    // waiters is erased, so the table's memory tracks live
    // contention only.
    void release_all(TxId tx, const std::vector<std::string>& keys);

    // Shutdown (02 section 5.3): sets the manager-wide interrupt
    // flag and wakes every waiter. Woken waiters return
    // kInterrupted and unwind through their own abort path; every
    // later acquire fails fast with kInterrupted. DbInner calls
    // this before its shutdown abort pass so the pass never waits
    // behind a blocked lock request.
    void interrupt_all_waits();

    // Blocks until every acquire that entered its wait has left
    // it. DbInner calls this immediately after
    // interrupt_all_waits(): 02 section 5.3's contract is that
    // the shutdown abort pass "finds no transaction still inside
    // the lock manager", and the interrupt alone only starts the
    // waiters unwinding — this is what waits for the unwinding
    // to finish. (What a woken transaction does after leaving
    // the lock manager — its own abort — is the transaction
    // layer's ordinary business, exactly as for any in-flight
    // operation during shutdown.)
    void wait_for_waits_to_drain();

    // One full deadlock-detection sweep (02 sections 3 and 4):
    // builds the wait-for graph from a stripe-by-stripe snapshot
    // of the table, resolves every cycle it contains (each cycle
    // re-verified against the live table before its victim is
    // flagged, 02 section 4.3), and returns how many victims it
    // flagged. The background scheduler of 00 section 6 calls
    // this every deadlock.detection_interval_ms; tests call it
    // directly. Safe to call concurrently with acquire/release.
    std::size_t detect_deadlocks();

  private:
    struct Waiter;
    struct LockEntry {
        std::vector<std::pair<TxId, LockMode>> holders;
        // FIFO wait queue; upgrades sit at the head (02 1.3).
        // shared_ptr because three parties touch a waiter — the
        // waiting thread, the grant pass, and the detector — and
        // its lifetime must not depend on which acts last (02 1).
        std::deque<std::shared_ptr<Waiter>> waiters;
    };
    struct Stripe {
        std::mutex mutex;
        std::unordered_map<std::string, LockEntry> entries;
    };

    static std::size_t stripe_index(std::string_view key);

    // The grant rule of 06 section 2.3, unchanged: two modes
    // conflict iff at least one of them is exclusive.
    static bool conflicts(LockMode a, LockMode b) {
        return a == LockMode::kExclusive || b == LockMode::kExclusive;
    }

    // Runs `entry`'s grant pass (02 section 1.2): grants from the
    // head of the queue while the head is grantable, never
    // skipping a blocked head (strict FIFO, no barging — the
    // anti-starvation rule). Granted waiters move to holders and
    // are notified. The stripe mutex must be held.
    static void run_grant_pass(LockEntry& entry);

    // Removes `waiter` from the queue of `key`'s entry in
    // `stripe`, runs that entry's grant pass (a departure may
    // unblock the queue behind it, 02 section 1.1 step 4), and
    // erases the entry if it is now empty. The stripe mutex must
    // be held. A no-op if the entry or the waiter is already
    // gone (release_all removes waiters defensively too).
    void remove_waiter_locked(Stripe& stripe, const std::string& key,
                              const Waiter& waiter);

    // Detection (02 sections 2–5), shared by the sweep and the
    // on-wait check. With `only_through` set, only a cycle
    // through that transaction is looked for (the on-wait
    // targeted check); otherwise every cycle in the graph is
    // resolved. Returns the number of victims flagged.
    std::size_t run_detection(const std::optional<TxId>& only_through);

    // The wait-for graph of 02 section 2, built from a snapshot
    // of the table; defined in lock_manager.cpp.
    struct DetectionGraph;
    // Snapshots the whole table (one stripe mutex at a time,
    // never two — 02 section 2.2) and derives the graph, the
    // per-edge witnesses re-verification needs, each waiter's
    // location for flagging, and per-transaction lock counts.
    DetectionGraph build_graph();
    // The victim of one cycle, by 02 section 5.1's ordered
    // criteria: fewest Update records written, then fewest locks
    // held (from the graph's counts), then youngest (largest ID).
    TxId pick_victim(const DetectionGraph& graph,
                     const std::vector<TxId>& cycle) const;
    // Re-checks every edge of a snapshot cycle against the live
    // table (02 section 4.3): the snapshot is a composite of
    // per-stripe instants, so an edge may never have coexisted
    // with the others. True iff every edge still exists.
    bool reverify_cycle(const DetectionGraph& graph,
                        const std::vector<TxId>& cycle);
    // Flags `victim` in the live table (02 section 5.2): sets
    // the victim flag on its still-queued, still-ungranted
    // waiter and notifies it. False if the waiter is gone or was
    // granted in the meantime — the cycle has already dissolved.
    bool flag_victim(const DetectionGraph& graph, TxId victim);

    void emit_event(std::string_view message) const {
        if (event_fn_) event_fn_(message);
    }

    std::array<Stripe, kLockStripes> stripes_;

    // Manager-wide interrupt flag (02 section 5.3). Atomic
    // because acquire reads it on its fast path before taking
    // any stripe mutex; all other accesses happen under a
    // stripe mutex, which is also where waiters re-check it.
    std::atomic<bool> interrupted_{false};
    std::atomic<std::uint64_t> lock_wait_timeout_ms_{5000};
    // The on-wait targeted check's enable (see
    // set_on_wait_check_enabled): atomic for the same reason
    // as interrupted_ — read on acquire's path to the wait.
    std::atomic<bool> on_wait_check_enabled_{true};

    // The drain counter behind wait_for_waits_to_drain(): how
    // many acquire calls are between entering and leaving their
    // wait. Its mutex is a leaf in the lock order — it is never
    // held while a stripe mutex is taken, and stripe-mutex
    // holders never wait on it.
    std::mutex drain_mutex_;
    std::condition_variable drain_cv_;
    std::size_t active_waits_ = 0;  // under drain_mutex_

    UpdateCountFn update_count_fn_;  // set once, before first use
    EventFn event_fn_;               // set once, before first use
};

}  // namespace jomodb
