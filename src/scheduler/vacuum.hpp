#pragma once

// Vacuum: the reclamation pass of design-mvcc/05 sections 4-6.
//
// Vacuum is the only consumer that REMOVES things other
// components left behind: dead MVCC versions in leaves (01
// section 7's rules, judged against the horizon — the oldest
// live snapshot), the overflow chains those versions and
// deleted keys referenced (06 section 5.4: the logged leaf
// rewrite drops the references first, then the chain pages are
// freed directly through the FSM), and empty leaves themselves
// (05 section 5.4: unlinked through the tree's structural
// machinery, their PageIDs quarantined for one operation epoch
// before reuse, 05 section 5.3).
//
// It runs as the scheduler's "vacuum" task (00 section 6.1):
// register_vacuum_task replaces the placeholder registration
// DbInner::start_scheduler installed, by name, with the real
// body and the workload predicate of 05 section 6 (garbage
// share of the database, or committed deletes since the last
// round). One run is one bounded round (run_vacuum_round): the
// configured page quantum and time quantum bound it, and it
// polls the scheduler's stop flag between steps, so a shutdown
// never waits long for it and a busy database is never stalled
// by it. Tests drive rounds synchronously through
// Scheduler::run_task_now("vacuum") or by calling
// run_vacuum_round directly.

#include <expected>

#include "jomodb/jomodb.hpp"

namespace jomodb {

struct DbInner;

// What one round did, for the scheduler body's idle/work
// distinction and for tests.
struct VacuumRoundResult {
    // Versions removed from leaves by rewrite.
    std::uint64_t versions_reclaimed = 0;
    // Leaves rewritten in place, plus leaves unlinked.
    std::uint64_t pages_touched = 0;
    // Overflow chain pages marked Free after their references
    // were dropped by a logged rewrite or unlink.
    std::uint64_t chain_pages_freed = 0;
    // Quarantined tree pages released to Free at round start.
    std::uint64_t quarantined_released = 0;

    bool did_work() const {
        return versions_reclaimed > 0 || pages_touched > 0 ||
               chain_pages_freed > 0 || quarantined_released > 0;
    }
};

// One bounded vacuum round over `inner` (05 section 5.3):
// release passed quarantines, evaluate every leaf (refreshing
// its versions' overflow-chain garbage figures per 05
// section 3 and ranking leaves by their aggregate garbage —
// in-leaf plus collectable chains), collect Empty-state
// leaves (rewrite, then unlink), then rewrite the
// garbage-heaviest leaves whose garbage share crosses the
// configured threshold, until the work quantum (config
// vacuum.max_pages pages and vacuum.max_ms milliseconds) or
// the scheduler's stop flag ends it. The horizon is read
// once, at round start,
// so every decision in the round is made against the same
// oldest-live-snapshot. An error aborts the round; work
// already logged stays logged (each page's rewrite is atomic
// via its PageRewrite record), so a failed round is safe to
// retry. `trigger` names what summoned the round (interval,
// garbage-share, delete-count, manual) for the start line of
// 00 section 5.3; direct callers (tests, maintenance entry
// points) pass "manual".
std::expected<VacuumRoundResult, ErrorState> run_vacuum_round(
    DbInner& inner, std::string_view trigger = "manual");

// Replaces the scheduler's placeholder "vacuum" registration
// with the real task (05 section 6): same name, interval from
// config.vacuum_interval_seconds, priority 0, WAL-dependent,
// the garbage-share / delete-count workload predicate, and a
// body that runs one bounded round. Called by DbInner's open
// paths right after start_scheduler().
void register_vacuum_task(DbInner& inner);

}  // namespace jomodb
