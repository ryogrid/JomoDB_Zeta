#include "tx/lock_manager.hpp"

#include <algorithm>
#include <chrono>
#include <condition_variable>
#include <map>
#include <string>
#include <unordered_set>
#include <utility>

namespace jomodb {

// One queued lock request (02 section 1). The waiting thread
// sleeps on `cv`; the grant pass, the deadlock detector, and
// interrupt_all_waits signal it by setting one of the flags and
// notifying — always under the stripe mutex of the entry the
// waiter is queued in, so the wait loop can re-check the flags
// under that same mutex and no wakeup is ever lost (a flag set
// before the thread starts waiting is seen by the loop's first
// check, before any wait).
struct LockManager::Waiter {
    TxId tx = 0;
    LockMode mode = LockMode::kShared;
    bool upgrade = false;  // requester already holds Shared (02 1.3)
    bool granted = false;  // set by the grant pass
    bool victim = false;   // set by the deadlock detector (02 5.2)
    // Set by release_all when it removes this waiter defensively
    // (a cross-thread teardown — shutdown interrupts first, so
    // this is the belt-and-braces path): the wait loop reports
    // the wait as interrupted.
    bool removed = false;
    std::condition_variable cv;
};

std::size_t LockManager::stripe_index(std::string_view key) {
    // FNV-1a over the key bytes (06 section 2.2): offset basis
    // 0xcbf29ce484222325, prime 0x100000001b3.
    std::uint64_t hash = 14695981039346656037ull;
    for (const char c : key) {
        hash ^= static_cast<unsigned char>(c);
        hash *= 1099511628211ull;
    }
    return static_cast<std::size_t>(hash % kLockStripes);
}

// ------------------------------------------------------------------
// Grant pass (02 section 1.2)
// ------------------------------------------------------------------

void LockManager::run_grant_pass(LockEntry& entry) {
    // Can `waiter` be granted against the entry's current
    // holders? The grant rule of 06 section 2.3: no OTHER
    // transaction may hold a conflicting mode. The requester's
    // own holding never conflicts with itself, which is also
    // exactly the upgrade rule: an upgrade (which asks
    // Exclusive, conflicting with everything) is grantable iff
    // the requester is the only holder.
    const auto grantable = [](const LockEntry& e, const Waiter& w) {
        for (const auto& [holder, held] : e.holders) {
            if (holder == w.tx) continue;
            if (conflicts(w.mode, held)) return false;
        }
        return true;
    };

    // Strict FIFO, no skipping (02 section 1.2): examine the
    // head; grant it if grantable — counting waiters granted
    // earlier in this same pass as holders, which the holders
    // vector does naturally as they are moved into it — and
    // repeat with the new head. The first non-grantable head
    // stops the pass: a compatible request queued behind an
    // incompatible one waits (no barging), so a stream of
    // readers can never starve a queued writer.
    while (!entry.waiters.empty()) {
        Waiter& head = *entry.waiters.front();
        if (!grantable(entry, head)) break;
        bool replaced = false;
        for (auto& [holder, held] : entry.holders) {
            if (holder == head.tx) {
                held = head.mode;  // an upgrade replaces the mode
                replaced = true;
            }
        }
        if (!replaced) entry.holders.emplace_back(head.tx, head.mode);
        head.granted = true;
        entry.waiters.pop_front();
        head.cv.notify_one();
    }
}

void LockManager::remove_waiter_locked(Stripe& stripe,
                                       const std::string& key,
                                       const Waiter& waiter) {
    auto it = stripe.entries.find(key);
    if (it == stripe.entries.end()) return;
    LockEntry& entry = it->second;
    auto& queue = entry.waiters;
    queue.erase(std::remove_if(queue.begin(), queue.end(),
                               [&waiter](const std::shared_ptr<Waiter>& w) {
                                   return w.get() == &waiter;
                               }),
                queue.end());
    run_grant_pass(entry);
    if (entry.holders.empty() && entry.waiters.empty()) {
        stripe.entries.erase(it);
    }
}

// ------------------------------------------------------------------
// Acquire / release / interrupt (02 sections 1, 5.3)
// ------------------------------------------------------------------

LockResult LockManager::acquire(TxId tx, std::string_view key,
                                LockMode mode) {
    // An interrupted manager fails every request fast (02 5.3).
    if (interrupted_.load()) return LockResult::kInterrupted;

    Stripe& stripe = stripes_[stripe_index(key)];
    const std::string owned_key(key);
    auto waiter = std::make_shared<Waiter>();
    waiter->tx = tx;
    waiter->mode = mode;

    // The per-request wait budget (02 section 5.3): the deadline
    // is taken from the enqueue, and every acquire call gets a
    // fresh one. 0 = no deadline.
    const std::uint64_t timeout_ms = lock_wait_timeout_ms_.load();
    const bool has_deadline = timeout_ms != 0;
    const auto deadline =
        std::chrono::steady_clock::now() +
        std::chrono::milliseconds(timeout_ms);

    {
        std::unique_lock<std::mutex> lock(stripe.mutex);
        if (interrupted_.load()) return LockResult::kInterrupted;
        auto it = stripe.entries.find(owned_key);
        if (it != stripe.entries.end()) {
            // Step 2 of 02 section 1.1: re-acquisition by a
            // holder in an equal or stronger mode succeeds at
            // once and never queues — the holder is already
            // counted among the holders the grant rule checks,
            // so this neither jumps the queue nor starves anyone
            // (02 section 1.2). Holding Shared and asking for
            // Exclusive is an upgrade, queued below.
            for (const auto& [holder, held] : it->second.holders) {
                if (holder != tx) continue;
                if (held == LockMode::kExclusive || held == mode) {
                    return LockResult::kGranted;
                }
                waiter->upgrade = true;
                break;
            }
        } else {
            it = stripe.entries.emplace(owned_key, LockEntry{}).first;
        }
        // The uniform shape of 02 section 1.1: enqueue, then let
        // the grant pass decide — there is no separate fast path
        // to keep consistent with the queued path. Upgrades go
        // to the head of the queue (02 section 1.3): the
        // requester is already a holder, and queueing it behind
        // the writers waiting for that very holding would
        // manufacture a deadlock on every contended upgrade.
        if (waiter->upgrade) {
            it->second.waiters.push_front(waiter);
        } else {
            it->second.waiters.push_back(waiter);
        }
        run_grant_pass(it->second);
        if (waiter->granted) return LockResult::kGranted;
    }

    // The request is about to block. From here to the end of the
    // wait this call counts as an active wait, so shutdown's
    // drain (wait_for_waits_to_drain) can tell when no
    // transaction is still inside the lock manager (02 5.3).
    {
        std::lock_guard<std::mutex> drain_lock(drain_mutex_);
        ++active_waits_;
    }

    // Run the targeted deadlock check (02 section 3, trigger 2).
    // If this request closed a cycle, the cycle exists now and
    // involves this transaction; resolving it here avoids
    // waiting up to one sweep interval. The check may flag this
    // very waiter as the victim — the wait loop below sees the
    // flag before its first wait. (Skipped entirely when a test
    // has disabled the check to stage a sweep-only resolution.)
    if (on_wait_check_enabled_.load()) run_detection(tx);

    bool timed_out = false;
    LockResult outcome = LockResult::kGranted;
    {
        std::unique_lock<std::mutex> lock(stripe.mutex);
        while (true) {
            // The re-check order of 02 section 1.1 step 4:
            // victim, granted, deadline, interrupted (with
            // `removed` — release_all's defensive teardown —
            // folded in alongside granted: a removed waiter can
            // no longer be granted, so its wait is over either
            // way).
            if (waiter->victim) {
                remove_waiter_locked(stripe, owned_key, *waiter);
                outcome = LockResult::kDeadlockVictim;
                break;
            }
            if (waiter->granted) {
                outcome = LockResult::kGranted;
                break;
            }
            if (waiter->removed) {
                outcome = LockResult::kInterrupted;
                break;
            }
            if (has_deadline &&
                std::chrono::steady_clock::now() >= deadline) {
                remove_waiter_locked(stripe, owned_key, *waiter);
                outcome = LockResult::kTimeout;
                timed_out = true;
                break;
            }
            if (interrupted_.load()) {
                remove_waiter_locked(stripe, owned_key, *waiter);
                outcome = LockResult::kInterrupted;
                break;
            }
            if (has_deadline) {
                waiter->cv.wait_until(lock, deadline);
            } else {
                waiter->cv.wait(lock);
            }
        }
    }
    {
        std::lock_guard<std::mutex> drain_lock(drain_mutex_);
        if (--active_waits_ == 0) drain_cv_.notify_all();
    }
    if (timed_out) {
        // The API reports a timeout exactly like a victim abort
        // (Error::TxAborted — the recovery action is identical);
        // the text log is where the two are distinguished (02
        // section 5.3). No key bytes: keys are user data.
        emit_event("lock wait timeout: tx " + std::to_string(tx) +
                   " waited " + std::to_string(timeout_ms) +
                   " ms for a key lock; the transaction is aborted "
                   "with TxAborted");
    }
    return outcome;
}

void LockManager::wait_for_waits_to_drain() {
    std::unique_lock<std::mutex> lock(drain_mutex_);
    drain_cv_.wait(lock, [this] { return active_waits_ == 0; });
}

void LockManager::release_all(TxId tx,
                              const std::vector<std::string>& keys) {
    // One stripe mutex at a time, never two (02 section 1.4) —
    // the same discipline the detector's snapshot uses.
    for (const std::string& key : keys) {
        Stripe& stripe = stripes_[stripe_index(key)];
        std::lock_guard<std::mutex> lock(stripe.mutex);
        auto it = stripe.entries.find(key);
        if (it == stripe.entries.end()) continue;
        LockEntry& entry = it->second;
        auto& holders = entry.holders;
        holders.erase(std::remove_if(holders.begin(), holders.end(),
                                     [tx](const auto& holder) {
                                         return holder.first == tx;
                                     }),
                      holders.end());
        // A transaction releases only at its terminal transition,
        // when it is not itself waiting — but shutdown's abort
        // pass can release for a transaction whose own thread is
        // still unwinding out of a wait (it was interrupted
        // first, 02 section 5.3). Drop any queued waiter of this
        // transaction too, so a lock can never be granted later
        // to a transaction that has already ended.
        for (auto itr = entry.waiters.begin(); itr != entry.waiters.end();) {
            if ((*itr)->tx == tx) {
                (*itr)->removed = true;
                (*itr)->cv.notify_one();
                itr = entry.waiters.erase(itr);
            } else {
                ++itr;
            }
        }
        run_grant_pass(entry);
        // Entries are reclaimed once nothing holds or waits on
        // the key, so table memory tracks live contention only.
        if (entry.holders.empty() && entry.waiters.empty()) {
            stripe.entries.erase(it);
        }
    }
}

void LockManager::interrupt_all_waits() {
    interrupted_.store(true);
    for (Stripe& stripe : stripes_) {
        std::lock_guard<std::mutex> lock(stripe.mutex);
        for (auto& [key, entry] : stripe.entries) {
            (void)key;
            for (const auto& waiter : entry.waiters) {
                waiter->cv.notify_one();
            }
        }
    }
}

// ------------------------------------------------------------------
// Deadlock detection (02 sections 2–5)
// ------------------------------------------------------------------

// The wait-for graph (02 section 2), built from one snapshot of
// the table. `edges` maps a waiting transaction to the
// transactions it waits for; `witnesses` remembers, per edge,
// the (stripe, key) it was derived from, so re-verification (02
// section 4.3) can re-check that exact relationship against the
// live table; `waiter_at` is where each waiting transaction is
// queued, for flagging (02 section 5.2); `locks_held` counts
// holder entries per transaction, for victim selection (02
// section 5.1 criterion 2).
struct LockManager::DetectionGraph {
    struct Witness {
        std::size_t stripe = 0;
        std::string key;
    };
    std::unordered_map<TxId, std::vector<TxId>> edges;
    std::map<std::pair<TxId, TxId>, Witness> witnesses;
    std::unordered_map<TxId, std::pair<std::size_t, std::string>> waiter_at;
    std::unordered_map<TxId, std::size_t> locks_held;
};

namespace {

// A plain-data copy of one lock entry, taken under its stripe
// mutex (02 section 2.2). The detector thinks over these copies
// while holding no lock-manager mutex at all.
struct EntrySnapshot {
    std::size_t stripe = 0;
    std::string key;
    std::vector<std::pair<TxId, LockMode>> holders;
    struct Queued {
        TxId tx;
        LockMode mode;
        bool upgrade;
    };
    std::vector<Queued> waiters;  // in queue order
};

// The transactions the waiter at queue position `pos` waits for
// (02 section 2.1): every conflicting holder, plus — for a
// non-upgrade request — every conflicting waiter ahead of it in
// the queue (it cannot be granted before they are resolved, so
// it waits for them just as surely as for a holder). An upgrade
// emits holder edges only: it sits at the head of the queue (02
// section 1.3) and does not wait for anyone queued behind it.
// The conflict predicate is the grant rule of 06 section 2.3 —
// the same rule LockManager::conflicts implements for the live
// table — spelled out here because this helper works on plain
// snapshot data, not on LockEntry.
void derive_targets(const EntrySnapshot& entry, std::size_t pos,
                    std::vector<TxId>& out) {
    const EntrySnapshot::Queued& waiter = entry.waiters[pos];
    const auto conflicts = [](LockMode a, LockMode b) {
        return a == LockMode::kExclusive || b == LockMode::kExclusive;
    };
    for (const auto& [holder, held] : entry.holders) {
        if (holder != waiter.tx && conflicts(waiter.mode, held)) {
            out.push_back(holder);
        }
    }
    if (waiter.upgrade) return;
    for (std::size_t i = 0; i < pos; ++i) {
        const EntrySnapshot::Queued& ahead = entry.waiters[i];
        if (ahead.tx != waiter.tx && conflicts(waiter.mode, ahead.mode)) {
            out.push_back(ahead.tx);
        }
    }
}

// One cycle in `edges`, as its member list in cycle order (each
// consecutive pair, and the last-to-first pair, is an edge), or
// an empty vector if the graph is acyclic. Iterative DFS with
// three colours and an explicit stack (02 section 4.1): the
// stack is the current path, so meeting a grey node closes a
// cycle whose members are the path segment from that node up.
// Nodes are visited in ascending ID order so the result depends
// on the graph, not on hash-table iteration order.
std::vector<TxId> find_cycle(
    const std::unordered_map<TxId, std::vector<TxId>>& edges) {
    std::vector<TxId> nodes;
    nodes.reserve(edges.size());
    for (const auto& [tx, targets] : edges) {
        (void)targets;
        nodes.push_back(tx);
    }
    std::sort(nodes.begin(), nodes.end());

    std::unordered_map<TxId, int> color;  // 0 white, 1 grey, 2 black
    std::vector<TxId> path;               // the grey nodes, in DFS order
    struct Frame {
        TxId node;
        std::size_t next;  // next neighbour index to examine
    };
    std::vector<Frame> stack;

    for (const TxId start : nodes) {
        if (color[start] != 0) continue;
        color[start] = 1;
        path.push_back(start);
        stack.push_back(Frame{start, 0});
        while (!stack.empty()) {
            Frame& frame = stack.back();
            const auto it = edges.find(frame.node);
            const std::size_t degree =
                it != edges.end() ? it->second.size() : 0;
            if (frame.next < degree) {
                const TxId target = it->second[frame.next++];
                if (color[target] == 1) {
                    const auto from =
                        std::find(path.begin(), path.end(), target);
                    return std::vector<TxId>(from, path.end());
                }
                if (color[target] == 0) {
                    color[target] = 1;
                    path.push_back(target);
                    stack.push_back(Frame{target, 0});
                }
            } else {
                color[frame.node] = 2;
                path.pop_back();
                stack.pop_back();
            }
        }
    }
    return {};
}

// A cycle through `start`, or an empty vector: the on-wait
// targeted check of 02 section 3. DFS from `start` with the
// current path tracked; `start` stays on the path for the whole
// search, so an edge back into it closes a cycle whose members
// are exactly the path. A node fully explored without reaching
// `start` again cannot lie on a cycle through it (every path
// out of it was walked), so it is pruned for the rest of the
// search.
std::vector<TxId> find_cycle_through(
    const std::unordered_map<TxId, std::vector<TxId>>& edges, TxId start) {
    std::unordered_set<TxId> done;
    std::unordered_set<TxId> on_path;
    std::vector<TxId> path{start};
    on_path.insert(start);
    struct Frame {
        TxId node;
        std::size_t next;
    };
    std::vector<Frame> stack{Frame{start, 0}};
    while (!stack.empty()) {
        Frame& frame = stack.back();
        const auto it = edges.find(frame.node);
        const std::size_t degree =
            it != edges.end() ? it->second.size() : 0;
        if (frame.next < degree) {
            const TxId target = it->second[frame.next++];
            if (target == start) {
                // A genuine cycle needs at least one other
                // member; a self-edge cannot occur in this
                // construction (a transaction never waits for
                // itself, 02 section 4.1).
                if (path.size() >= 2) return path;
                continue;
            }
            if (on_path.count(target) != 0 || done.count(target) != 0) {
                continue;
            }
            on_path.insert(target);
            path.push_back(target);
            stack.push_back(Frame{target, 0});
        } else {
            done.insert(frame.node);
            on_path.erase(frame.node);
            path.pop_back();
            stack.pop_back();
        }
    }
    return {};
}

}  // namespace

LockManager::DetectionGraph LockManager::build_graph() {
    // The snapshot of 02 section 2.2: for each stripe in turn,
    // take its mutex, copy its entries, release it — never two
    // stripe mutexes at once, the same discipline as
    // release_all. The graph is therefore a composite of
    // per-stripe instants rather than one atomic instant, which
    // is exactly why re-verification (section 4.3) exists.
    std::vector<EntrySnapshot> snapshot;
    for (std::size_t s = 0; s < kLockStripes; ++s) {
        Stripe& stripe = stripes_[s];
        std::lock_guard<std::mutex> lock(stripe.mutex);
        for (const auto& [key, entry] : stripe.entries) {
            EntrySnapshot copy;
            copy.stripe = s;
            copy.key = key;
            copy.holders = entry.holders;
            for (const auto& waiter : entry.waiters) {
                copy.waiters.push_back(EntrySnapshot::Queued{
                    waiter->tx, waiter->mode, waiter->upgrade});
            }
            snapshot.push_back(std::move(copy));
        }
    }

    DetectionGraph graph;
    for (const EntrySnapshot& entry : snapshot) {
        for (const auto& [holder, held] : entry.holders) {
            (void)held;
            graph.locks_held[holder] += 1;
        }
        for (std::size_t pos = 0; pos < entry.waiters.size(); ++pos) {
            const EntrySnapshot::Queued& waiter = entry.waiters[pos];
            graph.waiter_at[waiter.tx] = {entry.stripe, entry.key};
            // Every waiter becomes a graph node, even one whose
            // derived target set is momentarily empty.
            std::vector<TxId>& edges = graph.edges[waiter.tx];
            std::vector<TxId> targets;
            derive_targets(entry, pos, targets);
            for (const TxId target : targets) {
                if (target == waiter.tx) continue;  // no self-edges
                if (std::find(edges.begin(), edges.end(), target) !=
                    edges.end()) {
                    continue;  // edge already recorded (first witness wins)
                }
                edges.push_back(target);
                graph.witnesses.emplace(
                    std::pair{waiter.tx, target},
                    DetectionGraph::Witness{entry.stripe, entry.key});
            }
        }
    }
    return graph;
}

TxId LockManager::pick_victim(const DetectionGraph& graph,
                              const std::vector<TxId>& cycle) const {
    // The ordered criteria of 02 section 5.1: least work lost
    // (fewest Update records written — read through the provider
    // the transaction registry was wired in with; the snapshot
    // itself cannot see WAL chains), then fewest locks held
    // (counted from the snapshot), then youngest (largest ID —
    // IDs are monotone in begin order). Deterministic by
    // construction: victim choice is observable behaviour and
    // must be explainable from the rule, not from timing.
    const auto work_of = [this](TxId tx) {
        return update_count_fn_ ? update_count_fn_(tx) : 0;
    };
    const auto locks_of = [&graph](TxId tx) {
        const auto it = graph.locks_held.find(tx);
        return it != graph.locks_held.end() ? it->second : 0;
    };
    TxId best = cycle.front();
    std::uint64_t best_work = work_of(best);
    std::size_t best_locks = locks_of(best);
    for (std::size_t i = 1; i < cycle.size(); ++i) {
        const TxId candidate = cycle[i];
        const std::uint64_t work = work_of(candidate);
        const std::size_t locks = locks_of(candidate);
        if (work < best_work ||
            (work == best_work && locks < best_locks) ||
            (work == best_work && locks == best_locks && candidate > best)) {
            best = candidate;
            best_work = work;
            best_locks = locks;
        }
    }
    return best;
}

bool LockManager::reverify_cycle(const DetectionGraph& graph,
                                 const std::vector<TxId>& cycle) {
    // For each edge of the cycle, re-take the stripe mutex of
    // the key the edge was derived from and confirm the edge
    // still exists there: the waiter is still queued on that
    // key and the other transaction is still among the targets
    // its request derives from the LIVE entry (02 section 4.3).
    // Any dissolved edge abandons the cycle for this run.
    for (std::size_t i = 0; i < cycle.size(); ++i) {
        const TxId from = cycle[i];
        const TxId to = cycle[(i + 1) % cycle.size()];
        const auto witness = graph.witnesses.find({from, to});
        if (witness == graph.witnesses.end()) return false;
        const std::size_t stripe_idx = witness->second.stripe;
        const std::string& key = witness->second.key;
        Stripe& stripe = stripes_[stripe_idx];
        std::lock_guard<std::mutex> lock(stripe.mutex);
        const auto it = stripe.entries.find(key);
        if (it == stripe.entries.end()) return false;
        EntrySnapshot live;
        live.holders = it->second.holders;
        for (const auto& waiter : it->second.waiters) {
            live.waiters.push_back(EntrySnapshot::Queued{
                waiter->tx, waiter->mode, waiter->upgrade});
        }
        std::size_t pos = live.waiters.size();
        for (std::size_t p = 0; p < live.waiters.size(); ++p) {
            if (live.waiters[p].tx == from) {
                pos = p;
                break;
            }
        }
        if (pos == live.waiters.size()) return false;  // no longer waiting
        std::vector<TxId> targets;
        derive_targets(live, pos, targets);
        if (std::find(targets.begin(), targets.end(), to) ==
            targets.end()) {
            return false;
        }
    }
    return true;
}

bool LockManager::flag_victim(const DetectionGraph& graph, TxId victim) {
    // 02 section 5.2: the detector never aborts another
    // transaction directly — it flags the victim's waiter, and
    // the victim's own thread runs the abort on its way out of
    // acquire. If the waiter is no longer queued ungranted, the
    // cycle has already dissolved and the flagging is skipped.
    const auto location = graph.waiter_at.find(victim);
    if (location == graph.waiter_at.end()) return false;
    Stripe& stripe = stripes_[location->second.first];
    std::lock_guard<std::mutex> lock(stripe.mutex);
    const auto it = stripe.entries.find(location->second.second);
    if (it == stripe.entries.end()) return false;
    for (const auto& waiter : it->second.waiters) {
        if (waiter->tx == victim && !waiter->granted) {
            waiter->victim = true;
            waiter->cv.notify_one();
            return true;
        }
    }
    return false;
}

std::size_t LockManager::run_detection(
    const std::optional<TxId>& only_through) {
    DetectionGraph graph = build_graph();
    std::size_t flagged = 0;
    while (true) {
        const std::vector<TxId> cycle =
            only_through ? find_cycle_through(graph.edges, *only_through)
                         : find_cycle(graph.edges);
        if (cycle.empty()) break;
        const TxId victim = pick_victim(graph, cycle);
        if (reverify_cycle(graph, cycle) && flag_victim(graph, victim)) {
            ++flagged;
            // 00 section 5: each deadlock detection that aborts
            // a victim is a WARN event in the text log. No key
            // bytes — keys are user data.
            emit_event("deadlock detected: tx " + std::to_string(victim) +
                       " chosen as victim of a " +
                       std::to_string(cycle.size()) +
                       "-transaction cycle; it is aborted with TxAborted");
        }
        // Remove the victim from the SNAPSHOT graph either way
        // (02 section 4.2): flagged, its edges dissolve in the
        // live table as it unwinds; unflagged (a cycle that
        // failed re-verification is abandoned for this run,
        // section 4.3), dropping the node is what lets this run
        // move on to any other cycle instead of re-finding the
        // same phantom. The next sweep rebuilds from the table.
        graph.edges.erase(victim);
        for (auto& [tx, targets] : graph.edges) {
            (void)tx;
            targets.erase(
                std::remove(targets.begin(), targets.end(), victim),
                targets.end());
        }
        // The targeted check resolves at most one cycle — the
        // one the blocking request is part of; anything else is
        // the sweep's business.
        if (only_through) break;
    }
    return flagged;
}

std::size_t LockManager::detect_deadlocks() {
    return run_detection(std::nullopt);
}

}  // namespace jomodb
