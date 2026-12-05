/-
Scheduler — port of `src/scheduler/scheduler.hpp` /
`src/scheduler/scheduler.cpp` (design-mvcc/00 section 6):
the one background thread of the database. It runs the
periodic maintenance tasks — the checkpoint task, the
vacuum task, and the deadlock sweep — serially, on a
dedicated thread owned by DbInner, started at the end of a
successful open and stopped at the beginning of shutdown
(section 6.4). Tasks differ in what they do, not in how
they are scheduled (section 6.1): each is a registration
carrying a name, a configured time interval, an optional
workload-trigger predicate, and a run function.

The framework here is generic, exactly as in the C++: it
knows nothing about checkpoints or wait-for graphs.
DbInner (Phase 9) builds the three built-in registrations
out of lambdas over its own components — the checkpoint
task (interval + WAL-bytes workload predicate, priority 1,
WAL-dependent, its body wrapping `Checkpoint.runCheckpoint`
and mapping the outcome onto did-work/idle), the vacuum
task (priority 0, WAL-dependent), and the deadlock sweep
(interval only, priority 2, not WAL-dependent, its body
wrapping `LockManager.detectDeadlocks`) — and the vacuum
implementation replaces its placeholder registration by
name the same way (`registerTask` replaces by name).

Scheduling rules (sections 6.2 and 6.3), mirrored below:

- A task is DUE when its time trigger fires (now >=
  last_completed + effective interval; interval 0 disables
  the time trigger) or its workload predicate holds.
  Missed runs coalesce: the interval is measured from the
  END of the last run, so a task that overruns its
  interval runs once when it finishes, never back-to-back
  to catch up.
- Due tasks run one at a time, in priority order (lower
  number first; ties by name): vacuum before checkpoint,
  so a checkpoint persists vacuum's compacted pages
  instead of writing garbage and rewriting it clean.
- A run that finds nothing to do (`idle`) or fails doubles
  the task's effective interval for the next cycle, capped
  at eight times the configured interval and at the
  scheduler's backoff cap; a run that did work resets it
  to the configured interval. An idle or failed run also
  gates the task's triggers until the (doubled) interval
  has elapsed, so a task whose workload predicate stays
  true while it has nothing to do — or that keeps failing
  — is retried later, never spun on. Failures are logged
  (the failure at ERROR, each backoff step at WARN) and
  never kill the thread.
- WAL poison exception: once the WAL's sticky I/O error
  is latched, WAL-dependent tasks cannot succeed. The
  scheduler checks the poison predicate DbInner wires in,
  logs the suspension once at ERROR, and skips
  WAL-dependent tasks until shutdown; the deadlock sweep
  (not WAL-dependent) keeps running.

Enablement: the thread exists iff the configuration
leaves at least one task able to trigger (a nonzero
interval or a workload predicate). A configuration that
zeroes every interval and threshold gets no thread at
all — and `runTaskNow` still works there, running the
task synchronously on the caller's thread.

Shutdown (section 6.4): `stop` sets the stop flag and
wakes the thread, which finishes any run in flight (task
bodies are bounded, page-at-a-time loops that poll
`stopRequested` between pages) and starts no new one;
`stop` then joins. `stop` is idempotent.

Lean notes (see PORTING.md): the C++ guards everything
with one mutex + condition variable; here the state sits
in an `IO.Ref` behind a `Std.BaseMutex`, with a
`Std.Condvar` for the waits, per OD-I1. Times are Nat
milliseconds from `IO.monoMsNow` where the C++ has
steady_clock time points. Lean's condvar has no timed
wait, so the loop's deadline wait is rendered by a
detached timer task that calls `notify` when the
deadline passes (the LockManager pattern for
`cv.wait_until`); every wakeup simply re-evaluates, so
an early or spurious notification is harmless.
-/
import Std.Sync
import JomoDB.Api
import JomoDB.TextLog

namespace JomoDB

/-- What one task run established, for the backoff of
section 6.3 (C++ `TaskOutcome`): `didWork` resets the
task's effective interval to the configured one; `idle`
("found nothing to do" — a checkpoint with no dirty pages
and no truncatable log, a vacuum with nothing reclaimable,
a sweep that flagged no victim) doubles it. A run that
fails returns an `ErrorState` instead and is treated like
`idle` for spacing, plus the failure gate. -/
inductive TaskOutcome where
  | didWork
  | idle
deriving DecidableEq, Repr, Inhabited

/-- Why a run started, handed to the run function (C++
`TaskTrigger`). The checkpoint task maps it onto the
trigger name its text-log lines carry ("interval" /
"wal_threshold" / "manual"). -/
inductive TaskTrigger where
  | interval
  | workload
  | requested
deriving DecidableEq, Repr, Inhabited

/-- One task registration (section 6.1: name, interval,
trigger, run). Registered with `Scheduler.registerTask`
before or after `start`; re-registering an existing name
replaces the specification and keeps the run state (last
completion, the backoff ladder, the request bookkeeping),
which is how a placeholder body is later swapped for the
real one. -/
structure TaskSpec where
  /-- Unique name: "checkpoint", "vacuum", "deadlock".
  `runTaskNow` addresses tasks by it. -/
  name : String
  /-- The configured time interval, in milliseconds (the
  C++ `std::chrono::milliseconds interval`). 0 disables
  the time trigger (the task can still run from its
  workload trigger or `runTaskNow`). -/
  intervalMs : Nat := 0
  /-- Due-order among tasks that are due at one evaluation:
  lower runs first. The built-ins use vacuum 0, checkpoint
  1, deadlock 2 (vacuum before checkpoint, section 6.1). -/
  priority : Int := 0
  /-- True when the task appends to the WAL (checkpoint,
  vacuum): such tasks are suspended once the WAL is
  poisoned (section 6.3). The deadlock sweep is not
  WAL-dependent. -/
  walDependent : Bool := false
  /-- The workload trigger (section 6.2): true when the
  task is due regardless of the time trigger. Evaluated
  on the scheduler thread at every wakeup, so it must be
  cheap, non-blocking, and safe to call at any time; the
  evaluation holds the scheduler mutex, so the predicate
  must never call back into the scheduler. `none` = no
  workload trigger. After an idle or failed run the
  workload arm is gated for the task's effective interval
  (see `finishRunLocked`), so a predicate that stays true
  cannot spin the loop; a task with interval 0 relies on
  its predicate going false when the work is done. (The
  C++ has a plain `std::function<bool()>` here; the port's
  predicate is an `IO Bool` because it reads IO state —
  see PORTING.md.) -/
  workloadDue : Option (IO Bool) := none
  /-- The task body. Runs serially with every other task
  body (on the scheduler thread, or on a `runTaskNow`
  caller's thread when no scheduler thread exists). Must
  not call `Scheduler.stop` or `Scheduler.runTaskNow` (it
  would wait on itself). Long bodies poll `stopRequested`
  between bounded steps so shutdown's join stays short
  (section 6.4). -/
  run : TaskTrigger → IO (Result TaskOutcome)

/-- One registered task and its scheduling state (the C++
private `Scheduler::Task`). Everything except `spec.run`'s
invocation happens under the scheduler mutex. Times are
monotonic milliseconds; 0 is the epoch sentinel the C++
gets from a default `time_point` (no gate, never
completed). -/
private structure SchedTask where
  spec : TaskSpec
  /-- End of the last completed run (the `start` time
  until the first run): the time trigger measures from
  here, so a long run is never followed by a catch-up
  run. -/
  lastCompleted : Nat := 0
  /-- The current spacing of the time trigger: the
  configured interval, doubled by idle/failing runs and
  reset by working ones (section 6.3). -/
  effectiveIntervalMs : Nat := 0
  /-- Failure gate: after a failed run, neither trigger
  fires before this instant (section 6.3's "retried
  later"). 0 (the epoch) when no failure is pending. An
  idle run sets the same field to gate the workload arm
  (see `finishRunLocked`). -/
  notBefore : Nat := 0
  /-- The anti-spin delay ladder for a failing task whose
  configured interval is 0 (doubling 0 stays 0, so the
  ladder starts at one second and doubles to the cap). -/
  failDelayMs : Nat := 0
  running : Bool := false
  /-- `runTaskNow` bookkeeping: each call takes the next
  request sequence number; a run satisfies the requests
  numbered up to the `runStartSeq` it captured when it
  started; `completedSeq` is the highest satisfied number
  and `lastOutcome` that run's result. -/
  requestSeq : Nat := 0
  runStartSeq : Nat := 0
  completedSeq : Nat := 0
  lastOutcome : Result TaskOutcome := .ok .idle

/-- The scheduler's mutable state, guarded by its mutex
(the C++ members marked "under mutex_"). -/
private structure SchedulerState where
  tasks : Array SchedTask := #[]
  walPoisonCheck : Option (IO Bool) := none
  walBlocked : Bool := false
  started : Bool := false
  /-- Set by the `stop` caller that owns the join once the
  thread has landed; concurrent `stop` callers wait for it
  so `stop` never returns while a run may still be in
  flight on the scheduler thread. -/
  joinDone : Bool := false
  threadRunning : Bool := false
  /-- Bumped by `notify` (and by `registerTask`, `stop`,
  and `runTaskNow`) so the loop can tell a notification
  apart from a spurious wakeup. -/
  notifyGen : Nat := 0
  /-- Bumped by every deadline-timer spawn: the timer
  holding the current generation owns the loop's next
  deadline, and a timer superseded by a newer spawn
  retires at its next poll (see `spawnDeadlineTimer`). -/
  timerGen : Nat := 0

/-- The background scheduler (C++ class `Scheduler`).
`log` is the instance's text logger (a no-op unless a log
file is configured); the scheduler's own lines carry the
component tag "scheduler". `backoffCapMs` is
`scheduler.backoff_max_seconds` in milliseconds, the
outer cap of section 6.3's doubling ladder. -/
structure Scheduler where
  log : TextLog
  backoffCapMs : Nat
  /-- The one mutex behind which all scheduling state
  sits (the C++ `mutex_`). Task bodies never run under
  it. -/
  mutex : Std.BaseMutex
  cv : Std.Condvar
  state : IO.Ref SchedulerState
  /-- The stop flag of section 6.4: a separate reference
  because task bodies poll it (`stopRequested`) without
  taking the mutex (the C++ has an atomic). -/
  stopFlag : IO.Ref Bool
  /-- Serialises task bodies against each other: the
  scheduler thread is the only periodic runner, but a
  `runTaskNow` on a threadless scheduler runs its body
  inline, and a thread spawned by a late registration must
  not overlap it. Bodies never run under `mutex`; the
  lock order is `runMutex` before `mutex`
  (`finishRunLocked`), never the reverse. -/
  runMutex : Std.BaseMutex
  /-- The spawned loop thread's handle, joined by `stop`
  (the C++ `std::thread`, moved out and joined there). -/
  thread : IO.Ref (Option (Task (Except IO.Error Unit)))

namespace Scheduler

-- ------------------------------------------------------------------
-- Small helpers
-- ------------------------------------------------------------------

/-- Runs `k` under the scheduler mutex (the C++'s
`std::lock_guard` / `std::unique_lock` sections). -/
private def withLock (s : Scheduler) (k : IO α) : IO α := do
  s.mutex.lock
  try k finally s.mutex.unlock

/-- The state with the task at `index` replaced by its
image under `f` (tasks are never erased, so indices stay
valid across unlocks — the reason the C++ loop and
`run_task_now` carry indices and re-resolve). -/
private def setTask (st : SchedulerState) (index : Nat)
    (f : SchedTask → SchedTask) : SchedulerState :=
  { st with tasks := st.tasks.modify index f }

/-- Invokes a task body, converting any exception into a
failed run. Task bodies are expected-returning by the
codebase's rule and do not throw in practice; this guard
exists so a bug in one body can never kill the scheduler
thread (and, with it, every other task) — the failure is
logged at ERROR by the caller like any other, and the
ERROR line written here carries the actual event. (The
C++ `invoke_body`'s `catch (...)`.) -/
private def invokeBody (log : TextLog) (name : String)
    (body : TaskTrigger → IO (Result TaskOutcome))
    (trigger : TaskTrigger) : IO (Result TaskOutcome) := do
  try
    body trigger
  catch _ =>
    log.error "scheduler"
      s!"task {name} threw an exception; run failed"
    return .error { error := .io }

/-- Invokes a trigger predicate. A throwing predicate is
treated as "not due": predicates are meant to be cheap
counter reads, and a scheduler that crashes or spins on
one would be worse than a missed cycle (the next wakeup
re-evaluates). (The C++ `invoke_predicate`.) -/
private def invokePredicate (predicate : Option (IO Bool)) :
    IO Bool := do
  match predicate with
  | none => return false
  | some p =>
    try p
    catch _ => return false

/-- Whether the task can ever run on its own (a nonzero
interval or a workload predicate): the thread-spawn rule
of `start`. -/
private def canTrigger (task : SchedTask) : Bool :=
  task.spec.intervalMs > 0 || task.spec.workloadDue.isSome

/-- Wakes the scheduler thread to re-evaluate triggers
(section 6.2: foreground code notifies when a workload
counter crosses its threshold — DbInner's append path
does, metered so it fires on the crossing, not on every
append). Cheap and safe from any thread, including ones
holding component mutexes: it takes only the scheduler
mutex, briefly. -/
def notify (s : Scheduler) : IO Unit := do
  s.withLock do
    let st ← s.state.get
    s.state.set { st with notifyGen := st.notifyGen + 1 }
  s.cv.notifyAll

/-- The stop flag of section 6.4, for task bodies: a body
that loops over pages checks this between pages and
abandons its run early when it is set. (DbInner wires
this into `CheckpointDb.stopRequested`.) -/
def stopRequested (s : Scheduler) : IO Bool :=
  s.stopFlag.get

-- ------------------------------------------------------------------
-- The locked core (mutex held on entry and on exit)
-- ------------------------------------------------------------------

/-- The WAL-poison check, evaluated at every loop wakeup
and after every WAL-dependent failure: on the transition
into the poisoned state, logs the suspension once at
ERROR (section 6.3). Precondition: mutex held. -/
private def refreshWalBlockLocked (s : Scheduler) : IO Unit := do
  let st ← s.state.get
  if st.walBlocked then return
  match st.walPoisonCheck with
  | none => return
  | some check =>
    if ← invokePredicate (some check) then
      let st ← s.state.get
      s.state.set { st with walBlocked := true }
      -- Section 6.3: logged once, at ERROR — this
      -- transition is the only place the line is written.
      s.log.error "scheduler"
        "WAL sticky I/O error is latched: WAL-dependent \
        tasks are suspended until shutdown"

/-- Priority comparison for due tasks: lower priority
number first, ties by name (the C++ `consider`). -/
private def better (tasks : Array SchedTask)
    (best : Option (Nat × TaskTrigger)) (index : Nat)
    (why : TaskTrigger) : Option (Nat × TaskTrigger) :=
  match best with
  | none => some (index, why)
  | some (b, _) =>
    match tasks[index]?, tasks[b]? with
    | some cand, some cur =>
      if cand.spec.priority < cur.spec.priority ||
          (cand.spec.priority == cur.spec.priority &&
           cand.spec.name < cur.spec.name) then
        some (index, why)
      else
        best
    | _, _ => best

/-- The due task to run next, if any: requested runs
first (in priority order), then trigger-due tasks (in
priority order), skipping tasks already running,
failure-gated tasks, and — for periodic evaluation only —
WAL-dependent tasks while the WAL is poisoned.
Precondition: mutex held. -/
private def pickLocked (s : Scheduler) (now : Nat) :
    IO (Option (Nat × TaskTrigger)) := do
  let st ← s.state.get
  let mut best : Option (Nat × TaskTrigger) := none
  -- Explicit requests first: a `runTaskNow` caller is
  -- waiting, and its run ignores triggers, backoff, and
  -- the poison suspension (the caller gets the honest
  -- result).
  for i in [0:st.tasks.size] do
    let some task := st.tasks[i]? | continue
    if task.running then continue
    if task.requestSeq > task.completedSeq then
      best := better st.tasks best i .requested
  if best.isSome then return best
  for i in [0:st.tasks.size] do
    let some task := st.tasks[i]? | continue
    if task.running then continue
    if now < task.notBefore then continue  -- failure gate (6.3)
    if st.walBlocked && task.spec.walDependent then continue
    let timeDue :=
      task.spec.intervalMs > 0 &&
      now >= task.lastCompleted + task.effectiveIntervalMs
    let workloadDue ← invokePredicate task.spec.workloadDue
    if !timeDue && !workloadDue then continue
    -- Naming follows the old commit-path trigger's
    -- convention: when both arms are due the run is the
    -- interval's.
    best := better st.tasks best i
      (if timeDue then .interval else .workload)
  return best

/-- The earliest instant the loop must wake for even
without a notification: the next time-trigger deadline,
or the end of a failure gate for a task whose triggers
are armed. `none` when nothing is time-bound (the loop
then sleeps until notified or stopped). Precondition:
mutex held. -/
private def nextDeadlineLocked (s : Scheduler) (now : Nat) :
    IO (Option Nat) := do
  let st ← s.state.get
  let mut deadline : Option Nat := none
  let offer : Option Nat → Nat → Option Nat := fun d point =>
    match d with
    | none => some point
    | some cur => some (min cur point)
  for task in st.tasks do
    if task.running then continue
    if now < task.notBefore then
      -- The gate's end is a wakeup instant when the task
      -- has any trigger to re-evaluate there.
      if task.spec.intervalMs > 0 || task.spec.workloadDue.isSome then
        deadline := offer deadline task.notBefore
      continue
    if st.walBlocked && task.spec.walDependent then continue
    if task.spec.intervalMs > 0 then
      deadline := offer deadline
        (task.lastCompleted + task.effectiveIntervalMs)
  return deadline

/-- The backoff step of section 6.3 shared by idle and
failed runs: doubles the effective interval under its
caps and logs the step at WARN (once per step, section
5.3). Precondition: mutex held. -/
private def applyBackoffLocked (s : Scheduler) (index : Nat) :
    IO Unit := do
  let st ← s.state.get
  let some task := st.tasks[index]? | return
  -- A task whose configured interval is 0 has no time
  -- trigger to space; its failure gate runs on the
  -- fail-delay ladder instead (see `finishRunLocked`).
  if task.spec.intervalMs == 0 then return
  let cap := min (task.spec.intervalMs * 8) s.backoffCapMs
  if task.effectiveIntervalMs >= cap then return
  let newInterval := min (task.effectiveIntervalMs * 2) cap
  let st ← s.state.get
  s.state.set (setTask st index
    fun t => { t with effectiveIntervalMs := newInterval })
  -- Section 5.3: a backoff event is logged once per
  -- step, not once per attempt.
  s.log.warn "scheduler"
    s!"task {task.spec.name} backoff: effective interval \
      now {newInterval} ms"

/-- The bookkeeping `executeLocked` and the inline
`runTaskNow` path share: last completion, request
satisfaction, outcome, backoff ladder, failure gate.
Precondition: mutex held. -/
private def finishRunLocked (s : Scheduler) (index : Nat)
    (outcome : Result TaskOutcome) (completedAt : Nat) :
    IO Unit := do
  let st ← s.state.get
  let some task := st.tasks[index]? | return
  let name := task.spec.name
  let walDependent := task.spec.walDependent
  let interval := task.spec.intervalMs
  s.state.set (setTask st index fun t => { t with
    lastCompleted := completedAt,
    completedSeq := max t.completedSeq t.runStartSeq,
    lastOutcome := outcome })
  match outcome with
  | .error err =>
    -- Section 6.3: the failure is logged at ERROR, the
    -- interval doubles under the same caps as the idle
    -- ladder, and the task is gated until the doubled
    -- interval has elapsed — retried later, never spun
    -- on. (A body may have logged its own, more specific
    -- ERROR already — the checkpoint component does — the
    -- two lines name different facts: the failure, and
    -- the scheduler's reaction to it.)
    s.log.error "scheduler"
      s!"task {name} failed error={errorName err.error}"
    applyBackoffLocked s index
    let st ← s.state.get
    let some task := st.tasks[index]? | return
    let mut delay := task.effectiveIntervalMs
    let mut failDelay := task.failDelayMs
    if delay == 0 then
      -- Interval-less task: the dedicated ladder,
      -- starting at one second and doubling to the
      -- scheduler cap, so a permanently failing
      -- workload-driven task still cannot spin.
      delay := if task.failDelayMs == 0 then 1000
               else min (task.failDelayMs * 2) s.backoffCapMs
      failDelay := delay
    let st ← s.state.get
    s.state.set (setTask st index fun t => { t with
      failDelayMs := failDelay,
      notBefore := completedAt + delay })
    -- The poison transition, when this failure IS the
    -- sticky WAL error making itself known (6.3).
    if walDependent then refreshWalBlockLocked s
  | .ok outcome =>
    let st ← s.state.get
    s.state.set (setTask st index
      fun t => { t with failDelayMs := 0 })
    match outcome with
    | .didWork =>
      let st ← s.state.get
      s.state.set (setTask st index fun t => { t with
        notBefore := 0, effectiveIntervalMs := interval })
    | .idle =>
      applyBackoffLocked s index
      -- An idle run also gates the WORKLOAD trigger until
      -- the (doubled) effective interval has elapsed: a
      -- workload predicate that stays true while the task
      -- keeps finding nothing to do must not spin the
      -- scheduler thread (and, through the priority order,
      -- starve the other tasks). The gate never delays
      -- the time trigger, whose own deadline is the same
      -- instant (last_completed + effective interval), and
      -- never applies to requested runs. For an
      -- interval-0 task the gate is empty by construction:
      -- such a task's predicate is its only trigger, and
      -- its contract is that the predicate goes false when
      -- the work is done.
      let st ← s.state.get
      let some task := st.tasks[index]? | return
      let gate := task.effectiveIntervalMs
      let st ← s.state.get
      s.state.set (setTask st index
        fun t => { t with notBefore := completedAt + gate })

/-- Runs one task body and records the outcome. Called
with the mutex held; releases it across the body (task
bodies run serialised on `runMutex`, never under the
mutex, so bodies may take any component lock and
`runTaskNow` waiters can observe progress). Applies the
backoff rules and the poison transition of section 6.3,
then wakes everyone. Returns with the mutex held. -/
private def executeLocked (s : Scheduler) (index : Nat)
    (trigger : TaskTrigger) : IO Unit := do
  let st ← s.state.get
  let some task := st.tasks[index]? | return
  -- Copy the body out: a re-registration during the run
  -- replaces `spec.run`, and the run in flight finishes
  -- with the body it started with. The task is
  -- re-resolved by index after the unlock for the same
  -- reason (a concurrent `registerTask` may grow the
  -- task array), so indices — unlike the task values —
  -- are carried across the unlock.
  let body := task.spec.run
  let name := task.spec.name
  s.state.set (setTask st index fun t => { t with
    running := true, runStartSeq := t.requestSeq })
  s.mutex.unlock
  let outcome ← do
    try
      s.runMutex.lock
      try invokeBody s.log name body trigger
      finally s.runMutex.unlock
    catch _ =>
      -- `invokeBody` already converts body exceptions;
      -- this guards the locking itself so the mutex
      -- hand-off below cannot be skipped.
      pure (.error { error := .io })
  s.mutex.lock
  let st ← s.state.get
  s.state.set (setTask st index
    fun t => { t with running := false })
  finishRunLocked s index outcome (← IO.monoMsNow)
  s.cv.notifyAll

/-- The deadline half of the loop's timed wait: a
detached timer task that calls `notify` when the
deadline passes (Lean's condvar has no timed wait — the
LockManager pattern for `cv.wait_until`). The loop
re-evaluates everything on every wakeup, so an early or
spurious notification is harmless.
The timer polls in short chunks instead of sleeping
the whole span in one go, and retires early: Lean's
exit path waits for every outstanding task, so a timer
left asleep until a far deadline (a backed-off
checkpoint deadline can be an hour out) would hold the
whole process open long after `main` returned — the
full test suite hung exactly that way, its work done,
waiting on timers nobody had cancelled. The poll
retires the timer within one chunk of the stop flag,
and a timer superseded by a newer spawn (which bumped
`timerGen`) retires the same way, so at most one timer
per scheduler is ever live for long. -/
private def spawnDeadlineTimer (s : Scheduler)
    (deadline : Nat) : IO Unit := do
  -- Claim the deadline: any timer an earlier idle wait
  -- spawned is superseded by this one.
  let st ← s.state.get
  let gen := st.timerGen + 1
  s.state.set { st with timerGen := gen }
  let _ ← IO.asTask (prio := .dedicated) do
    let mut retired := false
    while !retired do
      if ← s.stopFlag.get then
        retired := true
      else if (← s.state.get).timerGen != gen then
        retired := true
      else
        let now ← IO.monoMsNow
        if now >= deadline then
          s.notify
          retired := true
        else
          IO.sleep (UInt32.ofNat (min (deadline - now) 50))
  return

/-- The scheduler thread's loop. Entered on the spawned
task; runs until the stop flag is set. -/
private partial def loop (s : Scheduler) : IO Unit := do
  s.mutex.lock
  try
    let st ← s.state.get
    let mut seenNotify := st.notifyGen
    while !(← s.stopFlag.get) do
      refreshWalBlockLocked s
      let now ← IO.monoMsNow
      match ← pickLocked s now with
      | some (index, trigger) =>
        executeLocked s index trigger
      | none =>
        -- Nothing is due: sleep until the earliest
        -- deadline, a notification, a new request, or the
        -- stop flag. Spurious wakeups are harmless by
        -- construction (6.2): every wakeup just
        -- re-evaluates.
        let now ← IO.monoMsNow
        match ← nextDeadlineLocked s now with
        | some deadline => spawnDeadlineTimer s deadline
        | none => pure ()
        s.cv.waitUntil s.mutex do
          if ← s.stopFlag.get then return true
          let st ← s.state.get
          if st.notifyGen != seenNotify then return true
          return st.tasks.any fun t =>
            !t.running && t.requestSeq > t.completedSeq
        let st ← s.state.get
        seenNotify := st.notifyGen
    -- No new run starts after the stop flag (6.4):
    -- requests still pending are abandoned, and their
    -- waiters observe the flag and report DbClosed.
    s.cv.notifyAll
  finally
    s.mutex.unlock

/-- Spawns the loop thread and marks it running.
Precondition: mutex held, no thread running. -/
private def spawnLoopLocked (s : Scheduler) : IO Unit := do
  let task ← IO.asTask (prio := .dedicated) (loop s)
  s.thread.set (some task)
  let st ← s.state.get
  s.state.set { st with threadRunning := true }

-- ------------------------------------------------------------------
-- Public surface
-- ------------------------------------------------------------------

/-- A fresh scheduler over `log` with the given backoff
cap in milliseconds (the C++ constructor:
`Scheduler(TextLog&, std::chrono::milliseconds)`; DbInner
passes `scheduler.backoff_max_seconds` converted to
milliseconds). The C++ destructor stops and joins the
thread; the port has no destructor, so DbInner calls
`stop` explicitly at shutdown (see PORTING.md). -/
def new (log : TextLog) (backoffCapMs : Nat) :
    IO Scheduler := do
  return {
    log := log,
    backoffCapMs := backoffCapMs,
    mutex := ← Std.BaseMutex.new,
    cv := ← Std.Condvar.new,
    state := ← IO.mkRef {},
    stopFlag := ← IO.mkRef false,
    runMutex := ← Std.BaseMutex.new,
    thread := ← IO.mkRef none }

/-- Registers (or replaces, by name) a task. Thread-safe;
may be called before `start` (the built-ins are) or after
(a late registration that can trigger spawns the thread
if `start` found nothing to run). A replaced task keeps
its run state; a task replaced mid-run finishes the run
it started with the previous body. -/
def registerTask (s : Scheduler) (spec : TaskSpec) :
    IO Unit := do
  let spawn ← s.withLock do
    let st ← s.state.get
    match st.tasks.findIdx? (fun t => t.spec.name == spec.name) with
    | some index =>
      -- Replacement keeps the run state (see the header
      -- of `TaskSpec`): only the specification is swapped,
      -- and the effective interval restarts from the new
      -- configuration, as a fresh registration's would.
      s.state.set (setTask st index fun t => { t with
        spec := spec,
        effectiveIntervalMs := spec.intervalMs,
        failDelayMs := 0 })
    | none =>
      let now ← IO.monoMsNow
      let task : SchedTask :=
        { spec := spec,
          effectiveIntervalMs := spec.intervalMs,
          lastCompleted := now }
      s.state.set { st with tasks := st.tasks.push task }
    let st ← s.state.get
    let spawn := st.started && !(← s.stopFlag.get) &&
      !st.threadRunning && st.tasks.any canTrigger
    s.state.set { st with notifyGen := st.notifyGen + 1 }
    return spawn
  if spawn then
    s.withLock do
      let st ← s.state.get
      if !st.threadRunning && !(← s.stopFlag.get) then
        spawnLoopLocked s
  s.cv.notifyAll

/-- The WAL-poison predicate of section 6.3: true when
the log manager's sticky I/O error is latched. DbInner
wires its log manager here before `start`. Evaluated on
the scheduler thread at every wakeup; same cheapness
rules as a workload predicate. -/
def setWalPoisonCheck (s : Scheduler) (check : IO Bool) :
    IO Unit := do
  s.withLock do
    let st ← s.state.get
    s.state.set { st with walPoisonCheck := some check }

/-- Starts the scheduler: task intervals measure from
this moment, and the thread is spawned iff at least one
registered task can trigger (a nonzero interval or a
workload predicate). Idempotent. -/
def start (s : Scheduler) : IO Unit := do
  s.withLock do
    let st ← s.state.get
    if st.started then return
    -- Intervals measure from the open (section 6.1: the
    -- thread starts at the end of it), not from whenever
    -- each task happened to be registered during
    -- construction.
    let now ← IO.monoMsNow
    let tasks := st.tasks.map fun t => { t with lastCompleted := now }
    let anyTrigger := tasks.any canTrigger
    s.state.set { st with started := true, tasks := tasks }
    if anyTrigger && !(← s.stopFlag.get) then
      spawnLoopLocked s

/-- Stops the scheduler (section 6.4): sets the stop
flag, wakes the thread and every `runTaskNow` waiter, and
joins the thread. A run in flight finishes (boundedly)
first; no new run starts. Idempotent; after `stop`,
`runTaskNow` fails with `Error.dbClosed`. -/
def stop (s : Scheduler) : IO Unit := do
  let claimed ← s.withLock do
    if ← s.stopFlag.get then
      return false
    s.stopFlag.set true
    let st ← s.state.get
    s.state.set { st with notifyGen := st.notifyGen + 1 }
    return true
  if !claimed then
    -- Another caller owns the join (or owned it): wait
    -- until the thread has landed, so `stop` never
    -- returns while a run may still be in flight.
    s.mutex.lock
    try
      s.cv.waitUntil s.mutex do
        return (← s.state.get).joinDone
    finally
      s.mutex.unlock
    return
  -- Wake the loop and every `runTaskNow` waiter BEFORE
  -- joining: the loop exits on the stop flag, and a waiter
  -- whose request can no longer be satisfied reports
  -- DbClosed instead of sleeping through the join.
  s.cv.notifyAll
  match ← s.thread.get with
  | some task => let _ ← IO.wait task
  | none => pure ()
  s.withLock do
    let st ← s.state.get
    s.state.set { st with threadRunning := false,
                          joinDone := true }
  s.cv.notifyAll

/-- True while the background thread exists (spawned by
`start` and not yet stopped). False for a configuration
that disables every trigger. -/
def threadRunning (s : Scheduler) : IO Bool := do
  s.withLock do
    return (← s.state.get).threadRunning

/-- How a `runTaskNow` call proceeds, decided under the
mutex (the C++ branches on `thread_running_` the same
way). -/
private inductive NowDecision where
  | unknown
  | stopped
  | inline (index seq : Nat)
    (body : TaskTrigger → IO (Result TaskOutcome))
    (taskName : String)
  | queued (index seq : Nat)

/-- The test hook of section 6.1: requests an immediate
run of the named task and waits for a run that STARTS
after the request (a run already in flight does not
satisfy a new request — its snapshot may predate the
state the caller wants processed), then returns that
run's outcome. The requested run ignores triggers,
backoff, and the WAL poison suspension: the caller asked
explicitly and gets the run's honest result. With no
scheduler thread (disabled configuration, or `start` not
yet called) the task runs synchronously on the caller's
thread instead. An unknown name fails with
`Error.invalidArgument`; a stopped scheduler with
`Error.dbClosed`. -/
def runTaskNow (s : Scheduler) (name : String) :
    IO (Result TaskOutcome) := do
  let decision : NowDecision ← s.withLock do
    let st ← s.state.get
    match st.tasks.findIdx? (fun t => t.spec.name == name) with
    | none => return .unknown
    | some index =>
      let some task := st.tasks[index]? | return .unknown
      if ← s.stopFlag.get then return .stopped
      let seq := task.requestSeq + 1
      if st.threadRunning then
        s.state.set { (setTask st index
            fun t => { t with requestSeq := seq }) with
          notifyGen := st.notifyGen + 1 }
        return .queued index seq
      else
        -- No scheduler thread: the run happens
        -- synchronously on this thread, serialised
        -- against any body the loop might start later by
        -- `runMutex`, and recorded through the same
        -- bookkeeping the loop uses. Claim the task BEFORE
        -- unlocking: a `registerTask` on another thread
        -- can spawn the loop thread in the window between
        -- the thread check above and the inline run below,
        -- and the fresh loop would see this request still
        -- pending (requestSeq > completedSeq) and run it a
        -- second time. The running flag is the claim —
        -- `pickLocked` skips a running task on every arm —
        -- so the request produces exactly one run: this
        -- one.
        s.state.set (setTask st index fun t => { t with
          requestSeq := seq, running := true })
        return .inline index seq task.spec.run task.spec.name
  match decision with
  | .unknown =>
    return .error { error := .invalidArgument }
  | .stopped =>
    return .error { error := .dbClosed }
  | .inline index seq body taskName =>
    let outcome ← do
      try
        s.runMutex.lock
        try invokeBody s.log taskName body .requested
        finally s.runMutex.unlock
      catch _ =>
        pure (.error { error := .io })
    s.withLock do
      let st ← s.state.get
      s.state.set (setTask st index fun t => { t with
        runStartSeq := seq, running := false })
      finishRunLocked s index outcome (← IO.monoMsNow)
    s.cv.notifyAll
    return outcome
  | .queued index seq =>
    s.cv.notifyAll
    s.mutex.lock
    try
      s.cv.waitUntil s.mutex do
        if ← s.stopFlag.get then return true
        let st ← s.state.get
        match st.tasks[index]? with
        | some t => return t.completedSeq >= seq
        | none => return true
      let st ← s.state.get
      match st.tasks[index]? with
      | some t =>
        if t.completedSeq >= seq then
          return t.lastOutcome
        return .error { error := .dbClosed }
      | none =>
        return .error { error := .dbClosed }
    finally
      s.mutex.unlock

end Scheduler

end JomoDB
