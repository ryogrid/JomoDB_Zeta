// The background scheduler of design-mvcc/00 section 6: one
// thread, a generic trigger/backoff loop, and the built-in
// tasks registered by DbInner as ordinary TaskSpecs. See
// scheduler.hpp for the rules this implements.

#include "scheduler/scheduler.hpp"

#include <algorithm>
#include <utility>

namespace jomodb {
namespace {

// Invokes a task body, converting any exception into a failed
// run. Task bodies are expected-returning by the codebase's
// rule and do not throw in practice; this guard exists so a
// bug in one body can never kill the scheduler thread (and,
// with it, every other task) — the failure is logged at ERROR
// by the caller like any other, and the ERROR line written
// here carries the actual event.
std::expected<TaskOutcome, ErrorState> invoke_body(
    TextLog& log, const std::string& name,
    const std::function<std::expected<TaskOutcome, ErrorState>(
        TaskTrigger)>& run,
    TaskTrigger trigger) {
    try {
        return run(trigger);
    } catch (...) {
        log.error("scheduler",
                  "task " + name + " threw an exception; run failed");
        return std::unexpected(ErrorState{Error::Io});
    }
}

// Invokes a trigger predicate. A throwing predicate is treated
// as "not due": predicates are meant to be cheap counter
// reads, and a scheduler that crashes or spins on one would be
// worse than a missed cycle (the next wakeup re-evaluates).
bool invoke_predicate(const std::function<bool()>& predicate) {
    if (!predicate) return false;
    try {
        return predicate();
    } catch (...) {
        return false;
    }
}

}  // namespace

Scheduler::Scheduler(TextLog& log, std::chrono::milliseconds backoff_cap)
    : log_(log), backoff_cap_(backoff_cap) {}

Scheduler::~Scheduler() { stop(); }

void Scheduler::register_task(TaskSpec spec) {
    bool spawn = false;
    {
        std::lock_guard<std::mutex> lock(mutex_);
        if (Task* existing = find_task_locked(spec.name)) {
            // Replacement keeps the run state (see the
            // header): only the specification is swapped, and
            // the effective interval restarts from the new
            // configuration, as a fresh registration's would.
            existing->spec = std::move(spec);
            existing->effective_interval = existing->spec.interval;
            existing->fail_delay = std::chrono::milliseconds{0};
        } else {
            Task task;
            task.spec = std::move(spec);
            task.effective_interval = task.spec.interval;
            task.last_completed = Clock::now();
            tasks_.push_back(std::move(task));
        }
        spawn = started_ && !stop_.load() && !thread_running_ &&
                std::any_of(tasks_.begin(), tasks_.end(),
                            [](const Task& t) { return can_trigger(t); });
        ++notify_gen_;
    }
    if (spawn) {
        std::lock_guard<std::mutex> lock(mutex_);
        if (!thread_running_ && !stop_.load()) {
            thread_ = std::thread([this] { loop(); });
            thread_running_ = true;
        }
    }
    cv_.notify_all();
}

void Scheduler::set_wal_poison_check(std::function<bool()> check) {
    std::lock_guard<std::mutex> lock(mutex_);
    wal_poison_check_ = std::move(check);
}

void Scheduler::start() {
    std::lock_guard<std::mutex> lock(mutex_);
    if (started_) return;
    started_ = true;
    // Intervals measure from the open (section 6.1: the thread
    // starts at the end of it), not from whenever each task
    // happened to be registered during construction.
    const auto now = Clock::now();
    bool any_trigger = false;
    for (Task& task : tasks_) {
        task.last_completed = now;
        any_trigger = any_trigger || can_trigger(task);
    }
    if (any_trigger && !stop_.load()) {
        thread_ = std::thread([this] { loop(); });
        thread_running_ = true;
    }
}

void Scheduler::stop() {
    std::thread thread;
    {
        std::unique_lock<std::mutex> lock(mutex_);
        if (stop_.load()) {
            // Another caller owns the join (or owned it):
            // wait until the thread has landed, so stop()
            // never returns while a run may still be in flight.
            cv_.wait(lock, [&] { return join_done_; });
            return;
        }
        stop_.store(true);
        ++notify_gen_;
        if (thread_.joinable()) thread = std::move(thread_);
    }
    // Wake the loop and every run_task_now waiter BEFORE
    // joining: the loop exits on the stop flag, and a waiter
    // whose request can no longer be satisfied reports
    // DbClosed instead of sleeping through the join.
    cv_.notify_all();
    if (thread.joinable()) thread.join();
    {
        std::lock_guard<std::mutex> lock(mutex_);
        thread_running_ = false;
        join_done_ = true;
    }
    cv_.notify_all();
}

bool Scheduler::thread_running() const {
    std::lock_guard<std::mutex> lock(mutex_);
    return thread_running_;
}

void Scheduler::notify() {
    {
        std::lock_guard<std::mutex> lock(mutex_);
        ++notify_gen_;
    }
    cv_.notify_all();
}

Scheduler::Task* Scheduler::find_task_locked(std::string_view name) {
    for (Task& task : tasks_) {
        if (task.spec.name == name) return &task;
    }
    return nullptr;
}

std::size_t Scheduler::find_task_index_locked(std::string_view name) const {
    for (std::size_t i = 0; i < tasks_.size(); ++i) {
        if (tasks_[i].spec.name == name) return i;
    }
    return tasks_.size();
}

void Scheduler::refresh_wal_block_locked() {
    if (wal_blocked_ || !wal_poison_check_) return;
    if (!invoke_predicate(wal_poison_check_)) return;
    wal_blocked_ = true;
    // Section 6.3: logged once, at ERROR — this transition is
    // the only place the line is written.
    log_.error("scheduler",
               "WAL sticky I/O error is latched: WAL-dependent "
               "tasks are suspended until shutdown");
}

std::optional<std::size_t> Scheduler::pick_locked(Clock::time_point now,
                                                  TaskTrigger& trigger) {
    std::optional<std::size_t> best;
    TaskTrigger best_trigger = TaskTrigger::kInterval;
    auto consider = [&](std::size_t index, TaskTrigger why) {
        const Task& task = tasks_[index];
        if (!best || task.spec.priority < tasks_[*best].spec.priority ||
            (task.spec.priority == tasks_[*best].spec.priority &&
             task.spec.name < tasks_[*best].spec.name)) {
            best = index;
            best_trigger = why;
        }
    };
    // Explicit requests first: a run_task_now caller is
    // waiting, and its run ignores triggers, backoff, and the
    // poison suspension (the caller gets the honest result).
    for (std::size_t i = 0; i < tasks_.size(); ++i) {
        const Task& task = tasks_[i];
        if (task.running) continue;
        if (task.request_seq > task.completed_seq) {
            consider(i, TaskTrigger::kRequested);
        }
    }
    if (best) {
        trigger = best_trigger;
        return best;
    }
    for (std::size_t i = 0; i < tasks_.size(); ++i) {
        const Task& task = tasks_[i];
        if (task.running) continue;
        if (now < task.not_before) continue;  // failure gate (6.3)
        if (wal_blocked_ && task.spec.wal_dependent) continue;
        const bool time_due =
            task.spec.interval.count() > 0 &&
            now >= task.last_completed + task.effective_interval;
        const bool workload_due = invoke_predicate(task.spec.workload_due);
        if (!time_due && !workload_due) continue;
        // Naming follows the old commit-path trigger's
        // convention: when both arms are due the run is the
        // interval's.
        consider(i, time_due ? TaskTrigger::kInterval
                             : TaskTrigger::kWorkload);
    }
    trigger = best_trigger;
    return best;
}

std::optional<Scheduler::Clock::time_point>
Scheduler::next_deadline_locked(Clock::time_point now) const {
    std::optional<Clock::time_point> deadline;
    auto offer = [&](Clock::time_point point) {
        if (!deadline || point < *deadline) deadline = point;
    };
    for (const Task& task : tasks_) {
        if (task.running) continue;
        const bool gated = now < task.not_before;
        if (gated) {
            // The gate's end is a wakeup instant when the task
            // has any trigger to re-evaluate there.
            if (task.spec.interval.count() > 0 || task.spec.workload_due) {
                offer(task.not_before);
            }
            continue;
        }
        if (wal_blocked_ && task.spec.wal_dependent) continue;
        if (task.spec.interval.count() > 0) {
            offer(task.last_completed + task.effective_interval);
        }
    }
    return deadline;
}

void Scheduler::apply_backoff_locked(Task& task) {
    // The doubling ladder of section 6.3, shared by idle and
    // failed runs: double the effective interval, capped at
    // eight times the configured interval and at the
    // scheduler-wide backoff cap. A task whose configured
    // interval is 0 has no time trigger to space; its failure
    // gate runs on fail_delay instead (see finish_run_locked).
    if (task.spec.interval.count() == 0) return;
    const auto cap = std::min(task.spec.interval * 8, backoff_cap_);
    if (task.effective_interval >= cap) return;
    task.effective_interval =
        std::min(task.effective_interval * 2, cap);
    // Section 5.3: a backoff event is logged once per step,
    // not once per attempt.
    log_.warn("scheduler",
              "task " + task.spec.name + " backoff: effective interval "
              "now " +
                  std::to_string(task.effective_interval.count()) +
                  " ms");
}

void Scheduler::finish_run_locked(
    Task& task, TaskTrigger trigger,
    std::expected<TaskOutcome, ErrorState> outcome,
    Clock::time_point completed_at) {
    (void)trigger;  // naming already happened in the body
    task.last_completed = completed_at;
    task.completed_seq = std::max(task.completed_seq, task.run_start_seq);
    task.last_outcome = outcome;
    if (!outcome) {
        // Section 6.3: the failure is logged at ERROR, the
        // interval doubles under the same caps as the idle
        // ladder, and the task is gated until the doubled
        // interval has elapsed — retried later, never spun on.
        // (A body may have logged its own, more specific ERROR
        // already — the checkpoint component does — the two
        // lines name different facts: the failure, and the
        // scheduler's reaction to it.)
        log_.error("scheduler", "task " + task.spec.name +
                                    " failed error=" +
                                    to_string(outcome.error().error));
        apply_backoff_locked(task);
        auto delay = task.effective_interval;
        if (delay.count() == 0) {
            // Interval-less task: the dedicated ladder,
            // starting at one second and doubling to the
            // scheduler cap, so a permanently failing
            // workload-driven task still cannot spin.
            delay = task.fail_delay.count() == 0
                        ? std::chrono::seconds(1)
                        : std::min(task.fail_delay * 2, backoff_cap_);
            task.fail_delay = delay;
        }
        task.not_before = completed_at + delay;
        // The poison transition, when this failure IS the
        // sticky WAL error making itself known (6.3).
        if (task.spec.wal_dependent) refresh_wal_block_locked();
        return;
    }
    task.fail_delay = std::chrono::milliseconds{0};
    if (outcome.value() == TaskOutcome::kDidWork) {
        task.not_before = Clock::time_point{};
        task.effective_interval = task.spec.interval;
    } else {
        apply_backoff_locked(task);
        // An idle run also gates the WORKLOAD trigger until
        // the (doubled) effective interval has elapsed: a
        // workload predicate that stays true while the task
        // keeps finding nothing to do — a garbage-share
        // estimate that vacuum cannot actually reclaim, say —
        // must not spin the scheduler thread (and, through the
        // priority order, starve the other tasks). The gate
        // never delays the time trigger, whose own deadline is
        // the same instant (last_completed + effective
        // interval), and never applies to requested runs. For
        // an interval-0 task the gate is empty by construction:
        // such a task's predicate is its only trigger, and its
        // contract (scheduler.hpp) is that the predicate goes
        // false when the work is done.
        task.not_before = completed_at + task.effective_interval;
    }
}

void Scheduler::execute_locked(std::unique_lock<std::mutex>& lock,
                               std::size_t task_index,
                               TaskTrigger trigger) {
    // Copy the body out: a re-registration during the run
    // replaces spec.run, and the run in flight finishes with
    // the body it started with. The task is re-resolved by
    // index after the unlock for the same reason (a concurrent
    // register_task may reallocate tasks_).
    const auto body = tasks_[task_index].spec.run;
    const std::string name = tasks_[task_index].spec.name;
    tasks_[task_index].running = true;
    tasks_[task_index].run_start_seq = tasks_[task_index].request_seq;
    lock.unlock();
    std::expected<TaskOutcome, ErrorState> outcome;
    {
        std::lock_guard<std::mutex> run_lock(run_mutex_);
        outcome = invoke_body(log_, name, body, trigger);
    }
    lock.lock();
    Task& task = tasks_[task_index];
    task.running = false;
    finish_run_locked(task, trigger, outcome, Clock::now());
    cv_.notify_all();
}

void Scheduler::loop() {
    std::unique_lock<std::mutex> lock(mutex_);
    std::uint64_t seen_notify = notify_gen_;
    while (!stop_.load()) {
        refresh_wal_block_locked();
        TaskTrigger trigger = TaskTrigger::kInterval;
        if (const auto next = pick_locked(Clock::now(), trigger)) {
            execute_locked(lock, *next, trigger);
            continue;
        }
        // Nothing is due: sleep until the earliest deadline, a
        // notification, a new request, or the stop flag.
        // Spurious wakeups are harmless by construction (6.2):
        // every wakeup just re-evaluates.
        const auto deadline = next_deadline_locked(Clock::now());
        const auto awake = [&] {
            if (stop_.load() || notify_gen_ != seen_notify) return true;
            for (const Task& task : tasks_) {
                if (!task.running && task.request_seq > task.completed_seq) {
                    return true;
                }
            }
            return false;
        };
        if (deadline) {
            cv_.wait_until(lock, *deadline, awake);
        } else {
            cv_.wait(lock, awake);
        }
        seen_notify = notify_gen_;
    }
    // No new run starts after the stop flag (6.4): requests
    // still pending are abandoned, and their waiters observe
    // the flag and report DbClosed.
    cv_.notify_all();
}

std::expected<TaskOutcome, ErrorState> Scheduler::run_task_now(
    std::string_view name) {
    std::unique_lock<std::mutex> lock(mutex_);
    Task* task = find_task_locked(name);
    if (task == nullptr) {
        return std::unexpected(ErrorState{Error::InvalidArgument});
    }
    if (stop_.load()) {
        return std::unexpected(ErrorState{Error::DbClosed});
    }
    if (!thread_running_) {
        // No scheduler thread (a configuration that disables
        // every trigger, or start() not called): the run
        // happens synchronously on this thread, serialised
        // against any body the loop might start later by
        // run_mutex_, and recorded through the same
        // bookkeeping the loop uses.
        const std::uint64_t seq = ++task->request_seq;
        const auto body = task->spec.run;
        const std::string task_name = task->spec.name;
        // Claim the task BEFORE unlocking: a register_task on
        // another thread can spawn the loop thread in the
        // window between the thread check above and the inline
        // run below, and the fresh loop would see this request
        // still pending (request_seq > completed_seq) and run
        // it a second time. The running flag is the claim —
        // pick_locked skips a running task on every arm — so
        // the request produces exactly one run: this one.
        task->running = true;
        lock.unlock();
        std::expected<TaskOutcome, ErrorState> outcome;
        {
            std::lock_guard<std::mutex> run_lock(run_mutex_);
            outcome = invoke_body(log_, task_name, body,
                                  TaskTrigger::kRequested);
        }
        lock.lock();
        task = find_task_locked(name);
        if (task == nullptr) {  // unreachable: tasks are never erased
            return std::unexpected(ErrorState{Error::InvalidArgument});
        }
        task->run_start_seq = seq;
        task->running = false;
        finish_run_locked(*task, TaskTrigger::kRequested, outcome,
                          Clock::now());
        cv_.notify_all();
        return outcome;
    }
    // The loop runs it: take the next request number, wake the
    // loop, and wait until a run that started after this
    // request has completed (its start captured a request_seq
    // at least ours), or the scheduler stops. The task is
    // re-resolved by index in the predicate: a concurrent
    // register_task may reallocate tasks_ while we wait.
    const std::size_t index =
        static_cast<std::size_t>(task - tasks_.data());
    const std::uint64_t seq = ++task->request_seq;
    ++notify_gen_;
    cv_.notify_all();
    cv_.wait(lock, [&] {
        return stop_.load() || tasks_[index].completed_seq >= seq;
    });
    if (tasks_[index].completed_seq >= seq) {
        return tasks_[index].last_outcome;
    }
    return std::unexpected(ErrorState{Error::DbClosed});
}

}  // namespace jomodb
