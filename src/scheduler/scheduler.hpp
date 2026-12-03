#pragma once

// Scheduler: the one background thread of design-mvcc/00
// section 6. It runs the periodic maintenance tasks — the
// checkpoint task, the vacuum task, and the deadlock sweep —
// serially, on a dedicated thread owned by DbInner, started at
// the end of a successful open and stopped at the beginning of
// shutdown (section 6.4). Tasks differ in what they do, not in
// how they are scheduled (section 6.1): each is a registration
// carrying a name, a configured time interval, an optional
// workload-trigger predicate, and a run function.
//
// The framework here is generic: it knows nothing about
// checkpoints or wait-for graphs. DbInner builds the three
// built-in registrations (DbInner::start_scheduler) out of
// lambdas over its own components, and the vacuum task of
// 05-vacuum-and-fsm.md will replace its placeholder registration
// the same way (register_task replaces by name).
//
// Scheduling rules (sections 6.2 and 6.3):
//
// - A task is DUE when its time trigger fires (now >=
//   last_completed + effective interval; interval 0 disables
//   the time trigger) or its workload predicate holds. Missed
//   runs coalesce: a task that overruns its interval runs once
//   when it finishes evaluating again, never back-to-back to
//   catch up, because the interval is measured from the END of
//   the last run.
// - Due tasks run one at a time, in priority order (lower
//   number first): vacuum before checkpoint, as section 6.1
//   prescribes, so a checkpoint persists vacuum's compacted
//   pages instead of writing garbage and rewriting it clean.
// - A run that finds nothing to do (TaskOutcome::kIdle) or
//   fails doubles the task's effective interval for the next
//   cycle, capped at eight times the configured interval and
//   at the scheduler.backoff_max_seconds cap; a run that did
//   work resets it to the configured interval (section 6.3).
//   An idle or failed run also gates the workload trigger
//   until the doubled interval has elapsed (the time trigger's
//   own deadline is the same instant), so a task whose
//   workload predicate stays true while it has nothing to do —
//   or that keeps failing — is retried later, never spun on.
//   Failures are logged (the failure at ERROR, each backoff
//   step at WARN, per section 5.3) and never kill the thread
//   or the database.
// - WAL poison exception (section 6.3): once the WAL's sticky
//   I/O error is latched, WAL-dependent tasks cannot succeed.
//   The scheduler checks the poison predicate DbInner wires in,
//   logs the suspension once at ERROR, and skips WAL-dependent
//   tasks until shutdown; the deadlock sweep (not WAL
//   dependent) keeps running.
//
// Enablement: there is no scheduler.enabled key; the thread
// exists iff the configuration leaves at least one task able to
// trigger (a nonzero interval or a workload predicate). A
// configuration that zeroes every interval and threshold gets
// no thread at all — and run_task_now still works there,
// running the task synchronously on the caller's thread.
//
// Shutdown (section 6.4): stop() sets the stop flag and wakes
// the thread, which finishes any run in flight (task bodies
// are bounded, page-at-a-time loops that poll stop_requested()
// between pages) and starts no new one; stop() then joins.
// stop() is idempotent and is also the destructor's fallback.

#include <chrono>
#include <condition_variable>
#include <cstdint>
#include <expected>
#include <functional>
#include <mutex>
#include <optional>
#include <string>
#include <string_view>
#include <thread>
#include <vector>

#include "common/text_log.hpp"
#include "jomodb/jomodb.hpp"

namespace jomodb {

// What one task run established, for the backoff of section
// 6.3: kDidWork resets the task's effective interval to the
// configured one; kIdle ("found nothing to do" — a checkpoint
// with no dirty pages and no truncatable log, a vacuum with
// nothing reclaimable, a sweep that flagged no victim) doubles
// it. A run that fails returns an ErrorState instead and is
// treated like kIdle for spacing, plus the failure gate.
enum class TaskOutcome { kDidWork, kIdle };

// Why a run started, handed to the run function. The
// checkpoint task maps it onto the trigger name its text-log
// lines carry ("interval" / "wal_threshold" / "manual").
enum class TaskTrigger { kInterval, kWorkload, kRequested };

// One task registration (section 6.1: name, interval, trigger,
// run). Registered with Scheduler::register_task before or
// after start(); re-registering an existing name replaces the
// specification and keeps the run state (last completion, the
// backoff ladder, the request bookkeeping), which is how a
// placeholder body is later swapped for the real one.
struct TaskSpec {
    // Unique name: "checkpoint", "vacuum", "deadlock".
    // run_task_now addresses tasks by it.
    std::string name;
    // The configured time interval. 0 disables the time
    // trigger (the task can still run from its workload
    // trigger or run_task_now).
    std::chrono::milliseconds interval{0};
    // Due-order among tasks that are due at one evaluation:
    // lower runs first. The built-ins use vacuum 0, checkpoint
    // 1, deadlock 2 (vacuum before checkpoint, section 6.1).
    int priority = 0;
    // True when the task appends to the WAL (checkpoint,
    // vacuum): such tasks are suspended once the WAL is
    // poisoned (section 6.3). The deadlock sweep is not
    // WAL-dependent.
    bool wal_dependent = false;
    // The workload trigger (section 6.2): true when the task
    // is due regardless of the time trigger. Evaluated on the
    // scheduler thread at every wakeup, so it must be cheap, non
    // blocking, and safe to call at any time; it is read under
    // no scheduler lock the caller could deadlock against (the
    // evaluation holds the scheduler mutex, so the predicate
    // must never call back into the scheduler). Empty = no
    // workload trigger. After an idle or failed run the
    // workload arm is gated for the task's effective interval
    // (see finish_run_locked), so a predicate that stays true
    // cannot spin the loop; a task with interval 0 relies on
    // its predicate going false when the work is done.
    std::function<bool()> workload_due;
    // The task body. Runs serially with every other task body
    // (on the scheduler thread, or on a run_task_now caller's
    // thread when no scheduler thread exists). Must not call
    // Scheduler::stop or Scheduler::run_task_now (it would wait
    // on itself). Long bodies poll stop_requested() between
    // bounded steps so shutdown's join stays short (6.4).
    std::function<std::expected<TaskOutcome, ErrorState>(TaskTrigger)>
        run;
};

class Scheduler {
  public:
    // `log` is the instance's text logger (a no-op unless a log
    // file is configured); the scheduler's own lines carry the
    // component tag "scheduler" (the tag list of 00 section 5.1
    // names the six task-level components; the backoff and
    // suspension events section 5.3 assigns to the scheduler
    // itself need a tag, and this is it). `backoff_cap` is
    // scheduler.backoff_max_seconds, the outer cap of section
    // 6.3's doubling ladder.
    Scheduler(TextLog& log, std::chrono::milliseconds backoff_cap);
    Scheduler(const Scheduler&) = delete;
    Scheduler& operator=(const Scheduler&) = delete;
    // Stops and joins the thread if it is still running: a
    // Scheduler is never destroyed with a live thread.
    ~Scheduler();

    // Registers (or replaces, by name) a task. Thread-safe;
    // may be called before start() (the built-ins are) or after
    // (a late registration that can trigger spawns the thread
    // if start() found nothing to run). A replaced task keeps
    // its run state; a task replaced mid-run finishes the run
    // it started with the previous body.
    void register_task(TaskSpec spec);

    // The WAL-poison predicate of section 6.3: true when the
    // log manager's sticky I/O error is latched. DbInner wires
    // its log manager here before start(). Evaluated on the
    // scheduler thread at every wakeup; same cheapness rules as
    // a workload predicate.
    void set_wal_poison_check(std::function<bool()> check);

    // Starts the scheduler: task intervals measure from this
    // moment, and the thread is spawned iff at least one
    // registered task can trigger (a nonzero interval or a
    // workload predicate). Idempotent.
    void start();

    // Stops the scheduler (section 6.4): sets the stop flag,
    // wakes the thread and every run_task_now waiter, and joins
    // the thread. A run in flight finishes (boundedly) first;
    // no new run starts. Idempotent; after stop(), run_task_now
    // fails with Error::DbClosed.
    void stop();

    // True while the background thread exists (spawned by
    // start() and not yet stopped). False for a configuration
    // that disables every trigger.
    bool thread_running() const;

    // The stop flag of section 6.4, for task bodies: a body
    // that loops over pages checks this between pages and
    // abandons its run early when it is set.
    bool stop_requested() const { return stop_.load(); }

    // Wakes the scheduler thread to re-evaluate triggers
    // (section 6.2: foreground code notifies when a workload
    // counter crosses its threshold — DbInner's append path
    // does, metered so it fires on the crossing, not on every
    // append). Cheap and safe from any thread, including ones
    // holding component mutexes: it takes only the scheduler
    // mutex, briefly.
    void notify();

    // The test hook of section 6.1: requests an immediate run
    // of the named task and waits for a run that STARTS after
    // the request (a run already in flight does not satisfy a
    // new request — its snapshot may predate the state the
    // caller wants processed), then returns that run's outcome.
    // The requested run ignores triggers, backoff, and the WAL
    // poison suspension: the caller asked explicitly and gets
    // the run's honest result. With no scheduler thread
    // (disabled configuration, or start() not yet called) the
    // task runs synchronously on the caller's thread instead.
    // An unknown name fails with Error::InvalidArgument; a
    // stopped scheduler with Error::DbClosed.
    std::expected<TaskOutcome, ErrorState> run_task_now(
        std::string_view name);

  private:
    using Clock = std::chrono::steady_clock;

    // One registered task and its scheduling state. Everything
    // except `spec.run`'s invocation happens under mutex_.
    struct Task {
        TaskSpec spec;
        // End of the last completed run (start() time until
        // the first run): the time trigger measures from here,
        // so a long run is never followed by a catch-up run.
        Clock::time_point last_completed{};
        // The current spacing of the time trigger: the
        // configured interval, doubled by idle/failing runs
        // and reset by working ones (section 6.3).
        std::chrono::milliseconds effective_interval{0};
        // Failure gate: after a failed run, neither trigger
        // fires before this instant (section 6.3's "retried
        // later"). Zero (the epoch) when no failure is pending.
        Clock::time_point not_before{};
        // The anti-spin delay ladder for a failing task whose
        // configured interval is 0 (doubling 0 stays 0, so the
        // ladder starts at one second and doubles to the cap).
        std::chrono::milliseconds fail_delay{0};
        bool running = false;
        // run_task_now bookkeeping: each call takes the next
        // request_seq; a run satisfies the requests numbered up
        // to the run_start_seq it captured when it started;
        // completed_seq is the highest satisfied number and
        // last_outcome that run's result.
        std::uint64_t request_seq = 0;
        std::uint64_t run_start_seq = 0;
        std::uint64_t completed_seq = 0;
        std::expected<TaskOutcome, ErrorState> last_outcome =
            TaskOutcome::kIdle;
    };

    // Whether the task can ever run on its own (a nonzero
    // interval or a workload predicate): the thread-spawn rule
    // of start().
    static bool can_trigger(const Task& task) {
        return task.spec.interval.count() > 0 ||
               task.spec.workload_due != nullptr;
    }
    Task* find_task_locked(std::string_view name);
    // The index of the named task, or tasks_.size() when
    // absent. Indices — unlike pointers into tasks_ — stay
    // valid across a concurrent register_task (which may
    // reallocate the vector), so the loop and run_task_now
    // carry indices across every unlock and re-resolve.
    std::size_t find_task_index_locked(std::string_view name) const;
    // The WAL-poison check, evaluated at every loop wakeup and
    // after every WAL-dependent failure: on the transition into
    // the poisoned state, logs the suspension once at ERROR
    // (section 6.3). Precondition: mutex_ held.
    void refresh_wal_block_locked();
    // The due task to run next, if any: requested runs first
    // (in priority order), then trigger-due tasks (in priority
    // order), skipping tasks already running, failure-gated
    // tasks, and — for periodic evaluation only — WAL-dependent
    // tasks while the WAL is poisoned. On a hit, returns the
    // task's index and fills `trigger` with why it runs.
    // Precondition: mutex_ held.
    std::optional<std::size_t> pick_locked(Clock::time_point now,
                                           TaskTrigger& trigger);
    // The earliest instant the loop must wake for even without
    // a notification: the next time-trigger deadline, or the
    // end of a failure gate for a task whose triggers are
    // armed. Nullopt when nothing is time-bound (the loop then
    // sleeps until notified or stopped). Precondition: mutex_
    // held.
    std::optional<Clock::time_point> next_deadline_locked(
        Clock::time_point now) const;
    // Runs one task body and records the outcome. Called with
    // mutex_ held; releases it across the body (task bodies run
    // serialised on run_mutex_, never under mutex_, so bodies
    // may take any component lock and run_task_now waiters can
    // observe progress). Applies the backoff rules and the
    // poison transition of section 6.3, then wakes everyone.
    void execute_locked(std::unique_lock<std::mutex>& lock,
                        std::size_t task_index, TaskTrigger trigger);
    // The bookkeeping execute_locked and the inline
    // run_task_now path share: last completion, request
    // satisfaction, outcome, backoff ladder, failure gate.
    // Precondition: mutex_ held.
    void finish_run_locked(Task& task, TaskTrigger trigger,
                           std::expected<TaskOutcome, ErrorState> outcome,
                           Clock::time_point completed_at);
    // The backoff step of section 6.3 shared by idle and failed
    // runs: doubles the effective interval under its caps and
    // logs the step at WARN (once per step, section 5.3).
    void apply_backoff_locked(Task& task);
    void loop();

    TextLog& log_;
    const std::chrono::milliseconds backoff_cap_;

    mutable std::mutex mutex_;
    std::condition_variable cv_;
    std::vector<Task> tasks_;             // under mutex_
    std::function<bool()> wal_poison_check_;  // under mutex_
    bool wal_blocked_ = false;            // under mutex_
    bool started_ = false;                // under mutex_
    // Set by the stop() caller that owns the join once the
    // thread has landed; concurrent stop() callers wait for it
    // so stop() never returns while a run may still be in
    // flight on the scheduler thread.
    bool join_done_ = false;              // under mutex_
    bool thread_running_ = false;         // under mutex_
    // Bumped by notify() so the loop can tell a notification
    // apart from a spurious wakeup.
    std::uint64_t notify_gen_ = 0;        // under mutex_
    std::thread thread_;                  // moved out and joined by stop()
    // The stop flag: atomic because task bodies poll it
    // (stop_requested()) without taking mutex_.
    std::atomic<bool> stop_{false};
    // Serialises task bodies against each other: the scheduler
    // thread is the only periodic runner, but a run_task_now on
    // a threadless scheduler runs its body inline, and a thread
    // spawned by a late registration must not overlap it.
    // Bodies never run under mutex_; the lock order is
    // run_mutex_ before mutex_ (finish_run_locked), never the
    // reverse.
    std::mutex run_mutex_;
};

}  // namespace jomodb
