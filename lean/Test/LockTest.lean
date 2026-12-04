/-
Port of `tests/lock_test.cpp`: the waiting lock manager and
its deadlock detector (design-mvcc/02) — the grant rule,
strict FIFO queues with no barging, upgrades at the queue
head, deadlock victim selection (02 section 5.1), lock-wait
timeouts, shutdown interruption, a many-thread stress with a
global invariant, and two end-to-end scenarios through the
public Db API. Check-for-check correspondence with the C++
file.

Adaptations:
- Threads map to dedicated OS tasks (`IO.asTask` with
  `Task.Priority.dedicated`); the C++ futures map to result
  slots in `IO.Ref`s polled by `finishedWithin`, the C++
  `finished_within`. Worker tasks never check directly; they
  record failures through refs and the main task reports, as
  in the C++.
- The stress test's `std::mt19937` stream is replaced by a
  deterministic splitmix64 stream seeded identically
  (1234 + thread index); the scenario asserts invariants
  only, never specific draws. The C++ stress's per-key
  atomic held flags map to an array in a ref guarded by a
  mutex (the exchange is the invariant's critical section).
- The 60-second lost-wakeup guard cannot `std::exit` here;
  it records a failure instead, which fails the suite the
  same way.
-/
import JomoDB.Api
import JomoDB.Config
import JomoDB.Page
import JomoDB.LockManager
import JomoDB.Db
import JomoDB.Open
import Test.Harness

namespace Test.LockTest

open JomoDB

/-- A result slot for an async acquire (the C++ future). -/
private abbrev Slot := IO.Ref (Option LockResult)

private def acquireAsync (lm : LockManager) (tx : TxId)
    (key : ByteArray) (mode : LockMode) : IO Slot := do
  let slot ← IO.mkRef none
  let _ ← IO.asTask (prio := .dedicated) do
    let r ← lm.acquire tx key mode
    slot.set (some r)
  return slot

/-- Whether the slot filled within `ms` (the C++
`finished_within`). -/
private def finishedWithin (slot : Slot) (ms : UInt32) :
    IO Bool := do
  let mut waited : UInt32 := 0
  while waited < ms do
    if (← slot.get).isSome then return true
    IO.sleep 5
    waited := waited + 5
  return (← slot.get).isSome

private def expectBlocked (h : Harness) (slot : Slot)
    (ms : UInt32) (msg : String) : IO Unit := do
  check h (!(← finishedWithin slot ms)) msg

private def expectResult (h : Harness) (slot : Slot)
    (expected : LockResult) (msg : String) : IO Unit := do
  let done ← finishedWithin slot 5000
  check h done s!"{msg} (finished)"
  match ← slot.get with
  | some r => check h (r == expected) msg
  | none => check h false msg

private def grantMatrix (h : Harness) : IO Unit := do
  let lm ← LockManager.new
  let a := bytesOf "a"
  -- S/S coexist.
  check h ((← lm.acquire 1 a .shared) == .granted) "lock: 1 S a"
  check h ((← lm.acquire 2 a .shared) == .granted) "lock: 2 S a"
  -- Re-requesting what you hold succeeds trivially, either
  -- mode (an S holder asking S again; then, once it is the
  -- only holder, the upgrade is granted on the spot).
  check h ((← lm.acquire 1 a .shared) == .granted) "lock: 1 S a again"
  lm.releaseAll 2 #[a]
  check h ((← lm.acquire 1 a .exclusive) == .granted) "lock: 1 X a"
  check h ((← lm.acquire 1 a .shared) == .granted) "lock: 1 S a held"
  check h ((← lm.acquire 1 a .exclusive) == .granted) "lock: 1 X a held"
  lm.releaseAll 1 #[a]
  -- After release, the key is free again.
  check h ((← lm.acquire 2 a .exclusive) == .granted) "lock: 2 X a"
  lm.releaseAll 2 #[a]

private def disjointKeysDoNotInterfere (h : Harness) :
    IO Unit := do
  let lm ← LockManager.new
  check h ((← lm.acquire 1 (bytesOf "alpha") .exclusive) == .granted)
    "lock: alpha X"
  check h ((← lm.acquire 2 (bytesOf "beta") .exclusive) == .granted)
    "lock: beta X"
  check h ((← lm.acquire 3 (bytesOf "gamma") .shared) == .granted)
    "lock: gamma S"
  -- The same key in another case is a different key
  -- (byte-exact).
  check h ((← lm.acquire 2 (bytesOf "Alpha") .exclusive) == .granted)
    "lock: Alpha X"
  lm.releaseAll 1 #[bytesOf "alpha"]
  lm.releaseAll 2 #[bytesOf "beta", bytesOf "Alpha"]
  lm.releaseAll 3 #[bytesOf "gamma"]

private def releaseOnlyOwnLocks (h : Harness) : IO Unit := do
  let lm ← LockManager.new
  let k := bytesOf "k"
  check h ((← lm.acquire 1 k .shared) == .granted) "lock: 1 S k"
  check h ((← lm.acquire 2 k .shared) == .granted) "lock: 2 S k"
  -- Releasing tx 1's hold leaves tx 2's intact: an X request
  -- still has to wait for tx 2...
  lm.releaseAll 1 #[k]
  let blocked ← acquireAsync lm 3 k .exclusive
  expectBlocked h blocked 150 "lock: X waits for tx 2"
  -- ...and is granted the moment tx 2 releases.
  lm.releaseAll 2 #[k]
  expectResult h blocked .granted "lock: X granted after release"
  lm.releaseAll 3 #[k]
  -- Releasing a lock the transaction does not hold is a
  -- no-op.
  lm.releaseAll 9 #[k, bytesOf "never-held"]
  check h ((← lm.acquire 9 k .exclusive) == .granted) "lock: 9 X k"
  lm.releaseAll 9 #[k]

private def manyKeysReleaseAll (h : Harness) : IO Unit := do
  let lm ← LockManager.new
  let keys : Array ByteArray :=
    (List.range 200).map (fun i => bytesOf ("key-" ++ toString i)) |>.toArray
  for key in keys do
    check h ((← lm.acquire 5 key .exclusive) == .granted)
      "lock: 5 X key"
  -- The held keys block another transaction (spot-checked: a
  -- waiting request, not an immediate denial, is the point).
  let blocked ← acquireAsync lm 6 keys[123]! .shared
  expectBlocked h blocked 150 "lock: key-123 blocks"
  lm.releaseAll 5 keys
  expectResult h blocked .granted "lock: key-123 granted"
  lm.releaseAll 6 #[keys[123]!]
  -- And with everything released, every key is free again.
  for key in keys do
    check h ((← lm.acquire 6 key .exclusive) == .granted)
      "lock: 6 X key"
    lm.releaseAll 6 #[key]

private def blockingAcquireUnblocksOnRelease (h : Harness) :
    IO Unit := do
  let lm ← LockManager.new
  let a := bytesOf "a"
  check h ((← lm.acquire 1 a .exclusive) == .granted) "lock: 1 X a"
  let waiter ← acquireAsync lm 2 a .exclusive
  expectBlocked h waiter 150 "lock: X waiter blocked"
  lm.releaseAll 1 #[a]
  expectResult h waiter .granted "lock: X waiter granted"
  lm.releaseAll 2 #[a]
  -- A shared request likewise waits behind an exclusive
  -- holder.
  check h ((← lm.acquire 1 a .exclusive) == .granted) "lock: 1 X a 2"
  let reader ← acquireAsync lm 2 a .shared
  expectBlocked h reader 150 "lock: S reader blocked"
  lm.releaseAll 1 #[a]
  expectResult h reader .granted "lock: S reader granted"
  lm.releaseAll 2 #[a]

private def fifoNoBarging (h : Harness) : IO Unit := do
  let lm ← LockManager.new
  let k := bytesOf "k"
  -- Tx 1 holds Shared. Tx 2's Exclusive queues behind it.
  -- Tx 3's Shared is compatible with tx 1's holding but must
  -- NOT barge ahead of the queued writer (02 section 1.2).
  check h ((← lm.acquire 1 k .shared) == .granted) "lock: 1 S k"
  let writer ← acquireAsync lm 2 k .exclusive
  expectBlocked h writer 150 "lock: writer queues"
  let reader ← acquireAsync lm 3 k .shared
  expectBlocked h reader 150 "lock: reader does not barge"
  -- Releasing the holder grants the writer first (FIFO
  -- head); the reader still waits, now on the writer's
  -- Exclusive.
  lm.releaseAll 1 #[k]
  expectResult h writer .granted "lock: writer granted first"
  expectBlocked h reader 150 "lock: reader waits on writer"
  lm.releaseAll 2 #[k]
  expectResult h reader .granted "lock: reader granted"
  lm.releaseAll 3 #[k]

private def upgradeJumpsTheQueue (h : Harness) : IO Unit := do
  let lm ← LockManager.new
  let k := bytesOf "k"
  check h ((← lm.acquire 1 k .shared) == .granted) "lock: 1 S k"
  check h ((← lm.acquire 2 k .shared) == .granted) "lock: 2 S k"
  -- A fresh writer queues at the tail.
  let writer ← acquireAsync lm 3 k .exclusive
  expectBlocked h writer 150 "lock: writer at tail"
  -- Tx 1's upgrade goes to the HEAD of the queue (02 section
  -- 1.3), ahead of the waiting writer, and waits only for
  -- the other holder.
  let upgrade ← acquireAsync lm 1 k .exclusive
  expectBlocked h upgrade 150 "lock: upgrade waits for holder"
  lm.releaseAll 2 #[k]
  expectResult h upgrade .granted "lock: upgrade granted"
  -- The writer still waits — now on tx 1's Exclusive.
  expectBlocked h writer 150 "lock: writer waits on upgrade"
  lm.releaseAll 1 #[k]
  expectResult h writer .granted "lock: writer granted"
  lm.releaseAll 3 #[k]

/-- The C++ EventSink: collects the lock manager's text-log
events for inspection. -/
private structure EventSink where
  messages : IO.Ref (Array String)

private def EventSink.new : IO EventSink :=
  return { messages := ← IO.mkRef #[] }

private def EventSink.fn (sink : EventSink) : String → IO Unit :=
  fun message => sink.messages.modify (·.push message)

private def EventSink.saw (sink : EventSink) (needle : String) :
    IO Bool := do
  let messages ← sink.messages.get
  return messages.any (fun m => strContains m needle)

private def deadlockTwoTransactions (h : Harness) : IO Unit := do
  let lm ← LockManager.new
  let events ← EventSink.new
  lm.setEventFn events.fn
  let a := bytesOf "a"
  let b := bytesOf "b"
  check h ((← lm.acquire 1 a .exclusive) == .granted) "lock: 1 X a"
  check h ((← lm.acquire 2 b .exclusive) == .granted) "lock: 2 X b"
  -- Tx 1 waits for "b"; with nobody else waiting there is no
  -- cycle yet, so it simply blocks.
  let blocked ← acquireAsync lm 1 b .exclusive
  expectBlocked h blocked 200 "lock: 1 blocks on b"
  -- Tx 2 asking for "a" closes the cycle. Equal work (no
  -- provider wired), equal locks held: the youngest — tx 2,
  -- the requester itself — is the victim (02 section 5.1),
  -- and its acquire fails as a deadlock victim at once.
  check h ((← lm.acquire 2 a .exclusive) == .deadlockVictim)
    "lock: 2 is the victim"
  check h (← events.saw "deadlock") "lock: deadlock event logged"
  -- The victim's abort (release) unblocks the other party,
  -- which completes normally.
  lm.releaseAll 2 #[b]
  expectResult h blocked .granted "lock: 1 unblocked"
  lm.releaseAll 1 #[a, b]
  -- No phantom cycle remains for a later sweep.
  checkEq h (← lm.detectDeadlocks) 0 "lock: no phantom cycle"

private def deadlockThreeCycle (h : Harness) : IO Unit := do
  let lm ← LockManager.new
  let a := bytesOf "a"
  let b := bytesOf "b"
  let c := bytesOf "c"
  check h ((← lm.acquire 1 a .exclusive) == .granted) "lock: 1 X a"
  check h ((← lm.acquire 2 b .exclusive) == .granted) "lock: 2 X b"
  check h ((← lm.acquire 3 c .exclusive) == .granted) "lock: 3 X c"
  let first ← acquireAsync lm 1 b .exclusive   -- 1 -> 2
  expectBlocked h first 150 "lock: 1 waits on 2"
  let second ← acquireAsync lm 2 c .exclusive  -- 2 -> 3
  expectBlocked h second 150 "lock: 2 waits on 3"
  -- Tx 3 asking for "a" closes 1 -> 2 -> 3 -> 1. All criteria
  -- tie, so the youngest (tx 3) is the victim; the other two
  -- are unaffected and proceed in turn as locks are
  -- released.
  check h ((← lm.acquire 3 a .exclusive) == .deadlockVictim)
    "lock: 3 is the victim"
  lm.releaseAll 3 #[c]
  expectResult h second .granted "lock: 2 proceeds"
  lm.releaseAll 2 #[b]
  expectResult h first .granted "lock: 1 proceeds"
  lm.releaseAll 1 #[a, b]
  lm.releaseAll 2 #[c]

private def deadlockVictimIsLeastWork (h : Harness) :
    IO Unit := do
  let lm ← LockManager.new
  -- Criterion 1 dominates youth (02 section 5.1): tx 1 is
  -- the OLDER transaction but has written less, so tx 1 —
  -- not the younger tx 2 — is the victim, even though tx 1
  -- is also the requester whose check found the cycle.
  lm.setUpdateCountFn fun tx =>
    return if tx == 1 then 1 else if tx == 2 then 5 else 0
  let a := bytesOf "a"
  let b := bytesOf "b"
  check h ((← lm.acquire 1 a .exclusive) == .granted) "lock: 1 X a"
  check h ((← lm.acquire 2 b .exclusive) == .granted) "lock: 2 X b"
  let blocked ← acquireAsync lm 2 a .exclusive  -- 2 -> 1
  expectBlocked h blocked 200 "lock: 2 blocks on a"
  check h ((← lm.acquire 1 b .exclusive) == .deadlockVictim)
    "lock: 1 is the victim (least work)"
  lm.releaseAll 1 #[a]
  expectResult h blocked .granted "lock: 2 unblocked"
  lm.releaseAll 2 #[a, b]

private def deadlockVictimFewestLocksTiebreak (h : Harness) :
    IO Unit := do
  let lm ← LockManager.new
  -- Equal work (no provider): criterion 2 picks the cycle
  -- member holding fewer locks — tx 2 (one lock) over tx 1
  -- (two locks).
  let a := bytesOf "a"
  let a2 := bytesOf "a2"
  let b := bytesOf "b"
  check h ((← lm.acquire 1 a .exclusive) == .granted) "lock: 1 X a"
  check h ((← lm.acquire 1 a2 .exclusive) == .granted) "lock: 1 X a2"
  check h ((← lm.acquire 2 b .exclusive) == .granted) "lock: 2 X b"
  let blocked ← acquireAsync lm 1 b .exclusive  -- 1 -> 2
  expectBlocked h blocked 200 "lock: 1 blocks on b"
  check h ((← lm.acquire 2 a .exclusive) == .deadlockVictim)
    "lock: 2 is the victim (fewest locks)"
  lm.releaseAll 2 #[b]
  expectResult h blocked .granted "lock: 1 unblocked"
  lm.releaseAll 1 #[a, a2, b]

private def lockWaitTimeout (h : Harness) : IO Unit := do
  let lm ← LockManager.new
  let events ← EventSink.new
  lm.setEventFn events.fn
  lm.setLockWaitTimeoutMs 150
  let k := bytesOf "k"
  check h ((← lm.acquire 1 k .exclusive) == .granted) "lock: 1 X k"
  let started ← IO.monoMsNow
  let result ← lm.acquire 2 k .exclusive
  let elapsed := (← IO.monoMsNow) - started
  check h (result == .timeout) "lock: 2 times out"
  -- It waited out its per-request budget — neither failed
  -- fast nor waited for the 5 s default.
  check h (elapsed >= 140) "lock: waited the budget"
  check h (elapsed < 3000) "lock: did not wait the default"
  check h (← events.saw "timeout") "lock: timeout event logged"
  -- The timed-out transaction can still abort cleanly: its
  -- waiter removed itself, the grant pass ran, and once the
  -- holder releases, the same transaction acquires afresh.
  lm.releaseAll 2 #[]  -- the abort's (empty) release
  lm.releaseAll 1 #[k]
  check h ((← lm.acquire 2 k .exclusive) == .granted) "lock: 2 X k now"
  lm.releaseAll 2 #[k]
  -- The budget is per-request: an uncontended acquire never
  -- waits at all, whatever the budget.
  check h ((← lm.acquire 2 (bytesOf "other") .exclusive) == .granted)
    "lock: uncontended is instant"
  lm.releaseAll 2 #[bytesOf "other"]

private def interruptWakesWaiters (h : Harness) : IO Unit := do
  let lm ← LockManager.new
  lm.setLockWaitTimeoutMs 0  -- wait indefinitely
  let k := bytesOf "k"
  check h ((← lm.acquire 1 k .exclusive) == .granted) "lock: 1 X k"
  let blocked ← acquireAsync lm 2 k .exclusive
  expectBlocked h blocked 150 "lock: waiter blocks indefinitely"
  -- Shutdown's interrupt (02 section 5.3): the waiter wakes
  -- with kInterrupted instead of sleeping forever, and later
  -- acquires fail fast.
  lm.interruptAllWaits
  expectResult h blocked .interrupted "lock: waiter interrupted"
  check h ((← lm.acquire 3 k .shared) == .interrupted)
    "lock: later acquires fail fast"
  lm.releaseAll 1 #[k]

/-- Deterministic splitmix64 stream (the C++ test's mt19937
draws; invariants only are asserted). -/
private def splitmix (state : IO.Ref UInt64) : IO UInt64 := do
  let s ← state.modifyGet fun s => (s + 0x9E3779B97F4A7C15, s)
  let mut z := s + 0x9E3779B97F4A7C15
  z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  return z ^^^ (z >>> 31)

private def stressNoLostWakeup (h : Harness) : IO Unit := do
  let lm ← LockManager.new
  lm.setLockWaitTimeoutMs 2000
  let held ← IO.mkRef (Array.replicate 4 false)
  let heldMutex ← Std.BaseMutex.new
  let violations ← IO.mkRef 0
  let threadFailures ← IO.mkRef 0
  let retries ← IO.mkRef 0
  let stopSweeper ← IO.mkRef false
  -- The background scheduler's role (00 section 6): a
  -- periodic sweep alongside the workers' own on-wait
  -- checks.
  let _ ← IO.asTask (prio := .dedicated) do
    while !(← stopSweeper.get) do
      let _ ← lm.detectDeadlocks
      IO.sleep 5
  -- Exchanges a held flag (returns the previous value), the
  -- C++ atomic exchange.
  let exchange := fun (i : Nat) (v : Bool) => do
    heldMutex.lock
    let arr ← held.get
    let old := arr[i]!
    held.set (arr.set! i v)
    heldMutex.unlock
    return old
  let mut dones : Array (IO.Ref Bool) := #[]
  for t in [0:8] do
    let done ← IO.mkRef false
    dones := dones.push done
    let tx : TxId := (100 + t).toUInt64
    let rng ← IO.mkRef (1234 + t.toUInt64)
    let _ ← IO.asTask (prio := .dedicated) do
      let mut completed := 0
      let mut attempts := 0
      while completed < 120 && attempts < 20000 do
        attempts := attempts + 1
        let a := (← splitmix rng) % 4
        let b0 := (← splitmix rng) % 4
        let b := if a == b0 then (b0 + 1) % 4 else b0
        let ka := bytesOf ("stress-" ++ toString a.toNat)
        let kb := bytesOf ("stress-" ++ toString b.toNat)
        -- Two keys per iteration, in per-thread random
        -- order: opposite orders across threads make real
        -- deadlocks, which detection must break. A victim or
        -- timeout outcome aborts and retries the iteration —
        -- the application's contract (02 section 5.2).
        let mut retry := false
        if (← lm.acquire tx ka .exclusive) != .granted then
          retries.modify (· + 1)
          lm.releaseAll tx #[ka, kb]
          retry := true
        if !retry then
          -- Global invariant: an exclusive key has exactly
          -- one holder at a time. The flag is exchanged
          -- under the lock; a double grant would find it
          -- already set.
          if ← exchange a.toNat true then
            violations.modify (· + 1)
          if (← lm.acquire tx kb .exclusive) != .granted then
            retries.modify (· + 1)
            let _ ← exchange a.toNat false
            lm.releaseAll tx #[ka, kb]
            retry := true
          if !retry then
            if ← exchange b.toNat true then
              violations.modify (· + 1)
            let _ ← exchange b.toNat false
            let _ ← exchange a.toNat false
            lm.releaseAll tx #[ka, kb]
            completed := completed + 1
      if completed != 120 then
        threadFailures.modify (· + 1)
      done.set true
  -- A lost wakeup would hang a worker forever; fail loudly
  -- instead of hanging the suite (the C++ exits).
  for done in dones do
    let mut waited : UInt32 := 0
    let mut finished := false
    while waited < 60000 && !finished do
      finished ← done.get
      if !finished then
        IO.sleep 10
        waited := waited + 10
    check h finished "lock: stress worker finished (no lost wakeup)"
  stopSweeper.set true
  lm.waitForWaitsToDrain
  checkEq h (← violations.get) 0 "lock: no exclusion violations"
  checkEq h (← threadFailures.get) 0 "lock: all workers completed"
  -- The table drained completely: no phantom holders or
  -- waiters remain on any key.
  for k in [0:4] do
    let key := bytesOf ("stress-" ++ toString k)
    check h ((← lm.acquire 999 key .exclusive) == .granted)
      "lock: stress key drained"
    lm.releaseAll 999 #[key]
  checkEq h (← lm.detectDeadlocks) 0 "lock: no phantom cycle after stress"
  let _ := retries

-- ---------------------------------------------------------------
-- End-to-end, through the public Db API
-- ---------------------------------------------------------------

private def scratchPath (name : String) : IO String :=
  Test.scratchPath "lock" name

private def expectErr (h : Harness) (r : Except ErrorState α)
    (e : Error) (msg : String) : IO Unit := do
  h.checks.modify (· + 1)
  match r with
  | .error es =>
    if es.error != e then
      h.failures.modify (· + 1)
      IO.eprintln s!"FAIL: {msg}: got error {es.error}, want {e}"
  | .ok _ =>
    h.failures.modify (· + 1)
    IO.eprintln s!"FAIL: {msg}: got ok, want error {e}"

private def expectOk (h : Harness) (r : Except ErrorState α)
    (msg : String) : IO Unit :=
  check h r.isOk msg

private def checkFailed (h : Harness) (r : Except ErrorState α)
    (msg : String) : IO Unit :=
  check h (!r.isOk) msg

private def dbDeadlockVictimAbortsAndCommitFails
    (h : Harness) : IO Unit := do
  let path ← scratchPath "db-deadlock"
  removeDbFiles path
  match ← Db.open path with
  | .error _ => check h false "lock: db-deadlock open"
  | .ok db =>
    check h true "lock: db-deadlock open"
    match ← db.begin with
    | .error _ => check h false "lock: db-deadlock begin t1"
    | .ok p1 =>
      let t1 := Tx.ofParts db.txDb p1
      match ← db.begin with
      | .error _ => check h false "lock: db-deadlock begin t2"
      | .ok p2 =>
        let t2 := Tx.ofParts db.txDb p2
        expectOk h (← t1.put (bytesOf "a") (bytesOf "1")) "lock: t1 put a"
        expectOk h (← t2.put (bytesOf "b") (bytesOf "2")) "lock: t2 put b"
        -- Tx 1 blocks writing "b": tx 2 holds its lock.
        let blockedSlot ← IO.mkRef none
        let _ ← IO.asTask (prio := .dedicated) do
          let r ← t1.put (bytesOf "b") (bytesOf "3")
          blockedSlot.set (some r)
        let mut waited : UInt32 := 0
        let mut blockedDone := false
        while waited < 200 && !blockedDone do
          blockedDone := (← blockedSlot.get).isSome
          if !blockedDone then
            IO.sleep 5
            waited := waited + 5
        check h (!blockedDone) "lock: t1 put b blocks"
        -- Tx 2 writing "a" closes the cycle. Victim
        -- selection falls to the youngest: tx 2. Its put
        -- reports TxAborted, and the transaction is
        -- finished, so its commit fails.
        expectErr h (← t2.put (bytesOf "a") (bytesOf "9")) .txAborted
          "lock: t2 put a aborted"
        checkFailed h (← t2.commit) "lock: t2 commit fails"
        -- Tx 1's blocked put proceeds against the restored
        -- state (tx 2's "b" was rolled back) and commits.
        let mut waited2 : UInt32 := 0
        let mut unblocked : Option (Except ErrorState Unit) := none
        while waited2 < 5000 && unblocked.isNone do
          unblocked ← blockedSlot.get
          if unblocked.isNone then
            IO.sleep 5
            waited2 := waited2 + 5
        match unblocked with
        | some (.ok ()) => check h true "lock: t1 put b proceeded"
        | _ => check h false "lock: t1 put b proceeded"
        expectOk h (← t1.commit) "lock: t1 commit"
        match ← db.begin with
        | .error _ => check h false "lock: db-deadlock begin t3"
        | .ok p3 =>
          let t3 := Tx.ofParts db.txDb p3
          match ← t3.get (bytesOf "a") with
          | .ok v => checkBytes h v (bytesOf "1") "lock: a is 1"
          | .error _ => check h false "lock: a is 1"
          match ← t3.get (bytesOf "b") with
          | .ok v => checkBytes h v (bytesOf "3") "lock: b is 3"
          | .error _ => check h false "lock: b is 3"
          expectOk h (← t3.commit) "lock: t3 commit"
        expectOk h (← db.shutdown) "lock: db-deadlock shutdown"
  removeDbFiles path

private def dbShutdownWithBlockedWaiter (h : Harness) :
    IO Unit := do
  let path ← scratchPath "db-shutdown-waiter"
  removeDbFiles path
  match ← Db.open path with
  | .error _ => check h false "lock: db-shutdown open"
  | .ok db =>
    check h true "lock: db-shutdown open"
    match ← db.begin with
    | .error _ => check h false "lock: db-shutdown begin t1"
    | .ok p1 =>
      let t1 := Tx.ofParts db.txDb p1
      match ← db.begin with
      | .error _ => check h false "lock: db-shutdown begin t2"
      | .ok p2 =>
        let t2 := Tx.ofParts db.txDb p2
        expectOk h (← t1.put (bytesOf "a") (bytesOf "1"))
          "lock: t1 put a"  -- tx 1 holds "a"
        -- Tx 2 blocks on the same key, indefinitely (the
        -- default wait budget is 5 s; shutdown must not wait
        -- for it).
        let blockedSlot ← IO.mkRef none
        let _ ← IO.asTask (prio := .dedicated) do
          let r ← t2.put (bytesOf "a") (bytesOf "2")
          blockedSlot.set (some r)
        let mut waited : UInt32 := 0
        let mut blockedDone := false
        while waited < 200 && !blockedDone do
          blockedDone := (← blockedSlot.get).isSome
          if !blockedDone then
            IO.sleep 5
            waited := waited + 5
        check h (!blockedDone) "lock: t2 put a blocks"
        let started ← IO.monoMsNow
        let shut ← db.shutdown
        let elapsed := (← IO.monoMsNow) - started
        expectOk h shut "lock: shutdown returns"
        check h (elapsed < 10000) "lock: shutdown did not hang"
        -- The blocked operation failed with DbClosed, and
        -- tx 1 — aborted by the shutdown — cannot commit
        -- either.
        let mut waited2 : UInt32 := 0
        let mut result : Option (Except ErrorState Unit) := none
        while waited2 < 5000 && result.isNone do
          result ← blockedSlot.get
          if result.isNone then
            IO.sleep 5
            waited2 := waited2 + 5
        match result with
        | some (.error es) =>
          checkEq h es.error Error.dbClosed "lock: blocked put DbClosed"
        | _ => check h false "lock: blocked put DbClosed"
        checkFailed h (← t1.commit) "lock: t1 commit fails"
  removeDbFiles path

def run (h : Harness) : IO Unit := do
  grantMatrix h
  disjointKeysDoNotInterfere h
  releaseOnlyOwnLocks h
  manyKeysReleaseAll h
  blockingAcquireUnblocksOnRelease h
  fifoNoBarging h
  upgradeJumpsTheQueue h
  deadlockTwoTransactions h
  deadlockThreeCycle h
  deadlockVictimIsLeastWork h
  deadlockVictimFewestLocksTiebreak h
  lockWaitTimeout h
  interruptWakesWaiters h
  stressNoLostWakeup h
  dbDeadlockVictimAbortsAndCommitFails h
  dbShutdownWithBlockedWaiter h

end Test.LockTest
