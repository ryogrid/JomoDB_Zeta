/-
LockManager — port of `src/tx/lock_manager.hpp` /
`src/tx/lock_manager.cpp`
(design-mvcc/02-deadlock-detection.md): strict two-phase
locking over per-key entries, with WAITING requests — the
no-wait rule of the original design is retired (01 section
1). A request that cannot be granted joins a per-key FIFO
wait queue and sleeps on its own condition variable; waiting
makes deadlock possible, so the manager also carries the
wait-for graph machinery of 02: an on-wait targeted check
when a request is about to block, and a full sweep entry
point the background scheduler calls periodically.

The table is striped (decision D15): 64 stripes, one mutex
per stripe, one entry per key, so transactions locking
disjoint keys do not serialize on lock-manager internals.
The granularity is the entry — one key — and there are no
coarser modes (no page, range, or table locks) at all. Page
latches are NOT part of this system and are never waited on
here (02 section 6 gives the exclusion argument; its
load-bearing clause is that no thread waits for a key lock
while holding a page latch, and the transaction layer
upholds it by acquiring key locks before descending into
the tree).

Lean notes (see PORTING.md): the C++ waiter is a shared_ptr
touched by three parties — the waiting thread, the grant
pass, and the detector — so the port's waiter is a reference
object too: its identity is an `id` token (the C++ compares
pointers), its flags live in an `IO.Ref` every party mutates
under the stripe mutex, and it carries its own
`Std.Condvar`. Each stripe's entry map likewise sits in an
`IO.Ref` behind the stripe's `Std.BaseMutex`, and every
access to it happens with that mutex held, exactly where
the C++ holds it. The C++ `cv.wait_until(deadline)` has no
counterpart in Lean's condvar API, so a blocking acquire
with a deadline also spawns a timer task that notifies the
waiter's condvar when the deadline passes; the wait loop
re-checks the deadline against the monotonic clock, so the
observable behaviour is the C++'s.
-/
import Std.Sync
import Std.Data.HashMap
import JomoDB.Page
import JomoDB.TxState

namespace JomoDB

/-- The lock modes. There are no coarser modes than these
two and no other granularity than the key (02 section 1). -/
inductive LockMode where
  | shared
  | exclusive
deriving DecidableEq, BEq, Repr, Inhabited

/-- The outcome of a `LockManager.acquire` call (02 section
5). Only `granted` means the lock is now held. Every other
outcome ends the requesting transaction: its thread runs
the ordinary abort procedure itself (the detector never
aborts another transaction directly, 02 section 5.2) and
the blocked operation reports through the public API —
`Error.TxAborted` for a deadlock victim or a timeout,
`Error.DbClosed` for an interruption — so the public error
taxonomy is unchanged and the distinction lives only here
and in the text log. -/
inductive LockResult where
  | granted
  | deadlockVictim
  | timeout
  | interrupted
deriving DecidableEq, BEq, Repr, Inhabited

/-- The table's stripe count: tunable (LOCK_STRIPES). -/
def kLockStripes : Nat := 64

/-- The mutable flags of one queued request (the C++
`Waiter`'s flag fields). Every party that touches them —
the waiting thread, the grant pass, the detector,
`releaseAll` — does so under the stripe mutex of the entry
the waiter is queued in, so the wait loop can re-check the
flags under that same mutex and no wakeup is ever lost (a
flag set before the thread starts waiting is seen by the
loop's first check, before any wait). -/
structure LockWaiterFlags where
  /-- Set by the grant pass. -/
  granted : Bool := false
  /-- Set by the deadlock detector (02 section 5.2). -/
  victim : Bool := false
  /-- Set by `releaseAll` when it removes this waiter
  defensively (a cross-thread teardown — shutdown
  interrupts first, so this is the belt-and-braces path):
  the wait loop reports the wait as interrupted. -/
  removed : Bool := false

/-- One queued lock request (02 section 1). The waiting
thread sleeps on `cv`; the grant pass, the deadlock
detector, and `interruptAllWaits` signal it by setting one
of the flags and notifying — always under the stripe mutex
of the entry the waiter is queued in. -/
structure LockWaiter where
  /-- Identity token, standing in for the C++ shared_ptr's
  pointer identity (the queue operations match on it). -/
  id : UInt64
  tx : TxId
  mode : LockMode
  /-- The requester already holds Shared (02 section 1.3). -/
  upgrade : Bool
  flags : IO.Ref LockWaiterFlags
  cv : Std.Condvar

/-- One key's lock entry: who holds it, and the FIFO wait
queue (upgrades sit at the head, 02 section 1.3). -/
structure LockEntry where
  holders : Array (TxId × LockMode) := #[]
  waiters : Array LockWaiter := #[]

/-- One stripe of the table (D15): its own mutex, and its
slice of the key space. The entry map is an `IO.Ref`
because Lean structures are values; every access happens
with `mutex` held, exactly where the C++ holds it. -/
structure LockStripe where
  mutex : Std.BaseMutex
  entries : IO.Ref (Std.HashMap ByteArray LockEntry)

/-- The lock manager. The configuration hooks are wired by
DbInner once, before the first transaction begins; none of
them is safe to change while waits are in flight. -/
structure LockManager where
  stripes : Array LockStripe
  /-- Manager-wide interrupt flag (02 section 5.3). An
  `IO.Ref` where the C++ has an atomic: `acquire` reads it
  on its fast path before taking any stripe mutex; all
  other accesses happen under a stripe mutex, which is
  also where waiters re-check it. -/
  interrupted : IO.Ref Bool
  /-- The per-request wait budget in milliseconds (config
  `tx.lock_wait_timeout_ms`, default 5000; 0 = wait
  indefinitely — deadlock detection still applies). -/
  lockWaitTimeoutMs : IO.Ref UInt64
  /-- The on-wait targeted check's enable (see
  `setOnWaitCheckEnabled`): read on `acquire`'s path to
  the wait, like `interrupted`. -/
  onWaitCheckEnabled : IO.Ref Bool
  /-- The waiter identity counter, and the mutex that
  guards it (waiters are created outside any stripe). -/
  nextWaiterId : IO.Ref UInt64
  idMutex : Std.BaseMutex
  /-- The drain counter behind `waitForWaitsToDrain`: how
  many acquire calls are between entering and leaving
  their wait. Its mutex is a leaf in the lock order — it
  is never held while a stripe mutex is taken, and
  stripe-mutex holders never wait on it. -/
  drainMutex : Std.BaseMutex
  drainCondvar : Std.Condvar
  activeWaits : IO.Ref Nat
  /-- Victim selection's first input (02 section 5.1): how
  many Update records a transaction has written, read from
  the transaction registry by whoever owns it (DbInner
  wires its registry here). An unset provider — or a
  transaction the provider reports 0 for — counts as no
  work done. -/
  updateCountFn : IO.Ref (Option (TxId → IO UInt64))
  /-- Event sink for the text log (00 section 5 lists
  "each deadlock detection that aborts a victim" as a WARN
  event; timeouts are logged the same way so the log
  distinguishes what the API deliberately does not). Called
  with a complete message and with no lock-manager mutex
  held. Messages never contain key bytes: keys are user
  data. -/
  eventFn : IO.Ref (Option (String → IO Unit))

namespace LockManager

/-- A fresh manager: 64 empty stripes, the default 5000 ms
wait budget, the on-wait check enabled, no hooks wired. -/
def new : IO LockManager := do
  let mut stripes : Array LockStripe := #[]
  for _ in [0:kLockStripes] do
    stripes := stripes.push
      { mutex := ← Std.BaseMutex.new,
        entries := ← IO.mkRef Std.HashMap.emptyWithCapacity }
  return {
    stripes := stripes,
    interrupted := ← IO.mkRef false,
    lockWaitTimeoutMs := ← IO.mkRef 5000,
    onWaitCheckEnabled := ← IO.mkRef true,
    nextWaiterId := ← IO.mkRef 0,
    idMutex := ← Std.BaseMutex.new,
    drainMutex := ← Std.BaseMutex.new,
    drainCondvar := ← Std.Condvar.new,
    activeWaits := ← IO.mkRef 0,
    updateCountFn := ← IO.mkRef none,
    eventFn := ← IO.mkRef none }

/-- The per-request wait budget (config
`tx.lock_wait_timeout_ms`, default 5000; 0 = wait
indefinitely — deadlock detection still applies). Each
acquire call gets a fresh budget (02 section 5.3, OD-5). -/
def setLockWaitTimeoutMs (lm : LockManager) (ms : UInt64) :
    IO Unit :=
  lm.lockWaitTimeoutMs.set ms

/-- Wires victim selection's Update-count provider (02
section 5.1). -/
def setUpdateCountFn (lm : LockManager)
    (fn : TxId → IO UInt64) : IO Unit :=
  lm.updateCountFn.set (some fn)

/-- Wires the text-log event sink. -/
def setEventFn (lm : LockManager) (fn : String → IO Unit) :
    IO Unit :=
  lm.eventFn.set (some fn)

/-- Test hook: enables/disables the on-wait targeted check
(02 section 3, trigger 2). The check is a latency
optimisation, not a correctness requirement — the periodic
sweep is the mechanism of record — so a test that needs a
deadlock to survive until the SWEEP resolves it turns the
check off here; with it on, the request that closes a
cycle resolves the cycle itself and no sweep-only
resolution can ever be staged. DbInner never calls this
(production keeps the check); unlike the setters above it
may be flipped while waits are in flight, since it only
gates whether a check runs. -/
def setOnWaitCheckEnabled (lm : LockManager)
    (enabled : Bool) : IO Unit :=
  lm.onWaitCheckEnabled.set enabled

/-- Delivers one event message to the wired sink, if any.
Callers uphold the C++ contract: no lock-manager mutex is
held at the call. -/
private def emitEvent (lm : LockManager) (message : String) :
    IO Unit := do
  match ← lm.eventFn.get with
  | some fn => fn message
  | none => return

/-- The grant rule of 06 section 2.3, unchanged: two modes
conflict iff at least one of them is exclusive. -/
def conflicts (a b : LockMode) : Bool :=
  a == .exclusive || b == .exclusive

/-- The stripe a key belongs to: FNV-1a over the key bytes
(06 section 2.2 — `TxState.hashKey` is the same FNV-1a),
modulo the stripe count. -/
def stripeIndex (key : ByteArray) : Nat :=
  (TxState.hashKey key % 64).toNat

/-- Runs `k` under a stripe's mutex (the C++ scopes that
take the stripe `std::unique_lock` / `std::lock_guard`). -/
private def withStripeLock (stripe : LockStripe)
    (k : IO α) : IO α := do
  stripe.mutex.lock
  try k finally stripe.mutex.unlock

/-- Stripe lookup: indices come from `stripeIndex` or
from a detection witness, so they are always in range.
Stripes cannot have an `Inhabited` default — a mutex and
a reference can only be created in `IO` — so indexing
goes through here instead of the `[]!` notation. -/
private def stripeAt (lm : LockManager) (idx : Nat) :
    IO LockStripe := do
  match lm.stripes[idx]? with
  | some s => return s
  | none => throw (IO.userError "lock stripe index out of range")

/-- Runs `k` under the waiter-id mutex. -/
private def withIdLock (lm : LockManager) (k : IO UInt64) :
    IO UInt64 := do
  lm.idMutex.lock
  try k finally lm.idMutex.unlock

/-- Allocates a fresh waiter identity (the C++ makes a new
shared_ptr per acquire). -/
private def newWaiter (lm : LockManager) (tx : TxId)
    (mode : LockMode) : IO LockWaiter := do
  let id ← withIdLock lm do
    let id ← lm.nextWaiterId.get
    lm.nextWaiterId.set (id + 1)
    pure id
  return { id, tx, mode, upgrade := false,
           flags := ← IO.mkRef {}, cv := ← Std.Condvar.new }

-- ------------------------------------------------------------------
-- Grant pass (02 section 1.2)
-- ------------------------------------------------------------------

/-- Can `w` be granted against the entry's current
holders? The grant rule of 06 section 2.3: no OTHER
transaction may hold a conflicting mode. The requester's
own holding never conflicts with itself, which is also
exactly the upgrade rule: an upgrade (which asks
Exclusive, conflicting with everything) is grantable iff
the requester is the only holder. -/
private def grantable (e : LockEntry) (w : LockWaiter) :
    Bool :=
  e.holders.all fun (holder, held) =>
    holder == w.tx || !conflicts w.mode held

/-- Runs an entry's grant pass (02 section 1.2): grants
from the head of the queue while the head is grantable,
never skipping a blocked head (strict FIFO, no barging —
the anti-starvation rule). Granted waiters move to
holders and are notified. The stripe mutex must be held;
the updated entry is returned. -/
private def runGrantPass (entry : LockEntry) :
    IO LockEntry := do
  let mut e := entry
  while !e.waiters.isEmpty do
    let some head := e.waiters[0]? | break
    if !grantable e head then break
    -- Counting waiters granted earlier in this same pass
    -- as holders is what the holders array does naturally
    -- as they are moved into it.
    let mut holders : Array (TxId × LockMode) := #[]
    let mut replaced := false
    for (holder, held) in e.holders do
      if holder == head.tx then
        holders := holders.push (holder, head.mode)
        replaced := true
      else
        holders := holders.push (holder, held)
    if !replaced then
      holders := holders.push (head.tx, head.mode)
    let flags ← head.flags.get
    head.flags.set { flags with granted := true }
    e := { e with holders, waiters := e.waiters[1:] }
    head.cv.notifyOne
  return e

/-- Removes `waiter` from the queue of `key`'s entry in
`stripe`, runs that entry's grant pass (a departure may
unblock the queue behind it, 02 section 1.1 step 4), and
erases the entry if it is now empty. The stripe mutex
must be held. A no-op if the entry or the waiter is
already gone (`releaseAll` removes waiters defensively
too). -/
private def removeWaiterLocked (stripe : LockStripe)
    (key : ByteArray) (waiter : LockWaiter) : IO Unit := do
  let entries ← stripe.entries.get
  match entries[key]? with
  | none => return
  | some entry =>
    let entry := { entry with
      waiters := entry.waiters.filter fun w => w.id != waiter.id }
    let entry ← runGrantPass entry
    if entry.holders.isEmpty && entry.waiters.isEmpty then
      stripe.entries.set (entries.erase key)
    else
      stripe.entries.set (entries.insert key entry)

-- ------------------------------------------------------------------
-- Deadlock detection (02 sections 2–5)
-- ------------------------------------------------------------------

/-- A plain-data copy of one queued request, taken under
its stripe mutex (02 section 2.2). The detector thinks
over these copies while holding no lock-manager mutex at
all. -/
structure QueuedSnapshot where
  tx : TxId
  mode : LockMode
  upgrade : Bool
deriving Inhabited

/-- A plain-data copy of one lock entry, taken under its
stripe mutex (02 section 2.2). -/
structure EntrySnapshot where
  stripe : Nat
  key : ByteArray
  holders : Array (TxId × LockMode)
  waiters : Array QueuedSnapshot  -- in queue order

/-- The snapshot view of one live entry: holders verbatim,
and the queue reduced to plain data. -/
private def snapshotOf (stripe : Nat) (key : ByteArray)
    (entry : LockEntry) : EntrySnapshot :=
  { stripe, key, holders := entry.holders,
    waiters := entry.waiters.map fun w =>
      { tx := w.tx, mode := w.mode, upgrade := w.upgrade } }

/-- The wait-for graph of 02 section 2, built from a
snapshot of the table. `edges` maps a waiting transaction
to the transactions it waits for; `witnesses` remembers,
per edge, the (stripe, key) it was derived from, so
re-verification (02 section 4.3) can re-check that exact
relationship against the live table; `waiterAt` is where
each waiting transaction is queued, for flagging (02
section 5.2); `locksHeld` counts holder entries per
transaction, for victim selection (02 section 5.1
criterion 2). -/
structure DetectionGraph where
  edges : Std.HashMap TxId (Array TxId)
  witnesses : Std.HashMap (TxId × TxId) (Nat × ByteArray)
  waiterAt : Std.HashMap TxId (Nat × ByteArray)
  locksHeld : Std.HashMap TxId Nat

/-- The transactions the waiter at queue position `pos`
waits for (02 section 2.1): every conflicting holder,
plus — for a non-upgrade request — every conflicting
waiter ahead of it in the queue (it cannot be granted
before they are resolved, so it waits for them just as
surely as for a holder). An upgrade emits holder edges
only: it sits at the head of the queue (02 section 1.3)
and does not wait for anyone queued behind it. The
conflict predicate is the grant rule of 06 section 2.3 —
the same rule `conflicts` implements for the live table —
spelled out over the plain snapshot data. -/
private def deriveTargets (entry : EntrySnapshot)
    (pos : Nat) : Array TxId :=
  match entry.waiters[pos]? with
  | none => #[]
  | some waiter =>
    let fromHolders := entry.holders.foldl (init := #[])
      fun out (holder, held) =>
        if holder != waiter.tx && conflicts waiter.mode held
        then out.push holder else out
    if waiter.upgrade then fromHolders
    else
      (Array.range pos).foldl (init := fromHolders)
        fun out i =>
          match entry.waiters[i]? with
          | some ahead =>
            if ahead.tx != waiter.tx &&
                conflicts waiter.mode ahead.mode
            then out.push ahead.tx else out
          | none => out

/-- One cycle in `edges`, as its member list in cycle
order (each consecutive pair, and the last-to-first pair,
is an edge), or an empty array if the graph is acyclic.
Iterative DFS with three colours and an explicit stack
(02 section 4.1): the stack is the current path, so
meeting a grey node closes a cycle whose members are the
path segment from that node up. Nodes are visited in
ascending ID order so the result depends on the graph,
not on hash-table iteration order. -/
private def findCycle
    (edges : Std.HashMap TxId (Array TxId)) :
    IO (Array TxId) := do
  let mut nodes := (edges.toList.map Prod.fst).toArray
  nodes := nodes.qsort (· < ·)
  let mut color : Std.HashMap TxId Nat :=
    Std.HashMap.emptyWithCapacity  -- 0 white, 1 grey, 2 black
  let mut path : Array TxId := #[]  -- the grey nodes, in DFS order
  let mut stack : Array (TxId × Nat) := #[]
  for start in nodes do
    if (color.get? start).getD 0 != 0 then continue
    color := color.insert start 1
    path := path.push start
    stack := stack.push (start, 0)
    while !stack.isEmpty do
      let (node, next) := stack.back!
      let targets := (edges.get? node).getD #[]
      if next < targets.size then
        stack := stack.pop.push (node, next + 1)
        let target := targets[next]!
        match (color.get? target).getD 0 with
        | 1 =>
          match path.findIdx? (· == target) with
          | some i => return (path.toList.drop i).toArray
          | none => return #[]  -- cannot happen: grey is on the path
        | 0 =>
          color := color.insert target 1
          path := path.push target
          stack := stack.push (target, 0)
        | _ => pure ()
      else
        color := color.insert node 2
        path := path.pop
        stack := stack.pop
  return #[]

/-- A cycle through `start`, or an empty array: the
on-wait targeted check of 02 section 3. DFS from `start`
with the current path tracked; `start` stays on the path
for the whole search, so an edge back into it closes a
cycle whose members are exactly the path. A node fully
explored without reaching `start` again cannot lie on a
cycle through it (every path out of it was walked), so it
is pruned for the rest of the search. -/
private def findCycleThrough
    (edges : Std.HashMap TxId (Array TxId)) (start : TxId) :
    IO (Array TxId) := do
  let mut done : Std.HashMap TxId Bool :=
    Std.HashMap.emptyWithCapacity
  let mut onPath : Std.HashMap TxId Bool :=
    Std.HashMap.emptyWithCapacity
  let mut path : Array TxId := #[start]
  onPath := onPath.insert start true
  let mut stack : Array (TxId × Nat) := #[(start, 0)]
  while !stack.isEmpty do
    let (node, next) := stack.back!
    let targets := (edges.get? node).getD #[]
    if next < targets.size then
      stack := stack.pop.push (node, next + 1)
      let target := targets[next]!
      if target == start then
        -- A genuine cycle needs at least one other member;
        -- a self-edge cannot occur in this construction (a
        -- transaction never waits for itself, 02 section
        -- 4.1).
        if path.size >= 2 then return path
      else if (onPath.get? target).getD false ||
          (done.get? target).getD false then
        pure ()
      else
        onPath := onPath.insert target true
        path := path.push target
        stack := stack.push (target, 0)
    else
      done := done.insert node true
      onPath := onPath.erase node
      path := path.pop
      stack := stack.pop
  return #[]

/-- Snapshots the whole table (one stripe mutex at a
time, never two — 02 section 2.2) and derives the graph,
the per-edge witnesses re-verification needs, each
waiter's location for flagging, and per-transaction lock
counts. The graph is therefore a composite of per-stripe
instants rather than one atomic instant, which is exactly
why re-verification (section 4.3) exists. -/
private def buildGraph (lm : LockManager) :
    IO DetectionGraph := do
  let mut snapshot : Array EntrySnapshot := #[]
  for s in [0:kLockStripes] do
    let stripe ← stripeAt lm s
    let entries ← withStripeLock stripe do stripe.entries.get
    for (key, entry) in entries.toList do
      snapshot := snapshot.push (snapshotOf s key entry)
  let mut edges : Std.HashMap TxId (Array TxId) :=
    Std.HashMap.emptyWithCapacity
  let mut witnesses :
      Std.HashMap (TxId × TxId) (Nat × ByteArray) :=
    Std.HashMap.emptyWithCapacity
  let mut waiterAt : Std.HashMap TxId (Nat × ByteArray) :=
    Std.HashMap.emptyWithCapacity
  let mut locksHeld : Std.HashMap TxId Nat :=
    Std.HashMap.emptyWithCapacity
  for entry in snapshot do
    for (holder, _) in entry.holders do
      locksHeld := locksHeld.insert holder
        ((locksHeld.get? holder).getD 0 + 1)
    for pos in [0:entry.waiters.size] do
      let waiter := entry.waiters[pos]!
      waiterAt := waiterAt.insert waiter.tx
        (entry.stripe, entry.key)
      -- Every waiter becomes a graph node, even one whose
      -- derived target set is momentarily empty.
      let mut txEdges := (edges.get? waiter.tx).getD #[]
      for target in deriveTargets entry pos do
        if target == waiter.tx then continue  -- no self-edges
        if txEdges.contains target then
          continue  -- edge already recorded (first witness wins)
        txEdges := txEdges.push target
        witnesses := witnesses.insert (waiter.tx, target)
          (entry.stripe, entry.key)
      edges := edges.insert waiter.tx txEdges
  return { edges, witnesses, waiterAt, locksHeld }

/-- The victim of one cycle, by 02 section 5.1's ordered
criteria: fewest Update records written (read through the
provider the transaction registry was wired in with; the
snapshot itself cannot see WAL chains), then fewest locks
held (counted from the snapshot), then youngest (largest
ID — IDs are monotone in begin order). Deterministic by
construction: victim choice is observable behaviour and
must be explainable from the rule, not from timing. -/
private def pickVictim (lm : LockManager)
    (graph : DetectionGraph) (cycle : Array TxId) :
    IO TxId := do
  let workOf : TxId → IO UInt64 := fun tx => do
    match ← lm.updateCountFn.get with
    | some fn => fn tx
    | none => return 0
  let locksOf : TxId → Nat := fun tx =>
    (graph.locksHeld.get? tx).getD 0
  let mut best := cycle[0]!
  let mut bestWork ← workOf best
  let mut bestLocks := locksOf best
  for i in [1:cycle.size] do
    let candidate := cycle[i]!
    let work ← workOf candidate
    let locks := locksOf candidate
    if work < bestWork ||
        (work == bestWork && locks < bestLocks) ||
        (work == bestWork && locks == bestLocks &&
          candidate > best) then
      best := candidate
      bestWork := work
      bestLocks := locks
  return best

/-- Re-checks every edge of a snapshot cycle against the
live table (02 section 4.3): the snapshot is a composite
of per-stripe instants, so an edge may never have
coexisted with the others. True iff every edge still
exists: for each edge, re-take the stripe mutex of the
key the edge was derived from and confirm the waiter is
still queued on that key and the other transaction is
still among the targets its request derives from the
LIVE entry. Any dissolved edge abandons the cycle for
this run. -/
private def reverifyCycle (lm : LockManager)
    (graph : DetectionGraph) (cycle : Array TxId) :
    IO Bool := do
  for i in [0:cycle.size] do
    let edgeFrom := cycle[i]!
    let edgeTo := cycle[(i + 1) % cycle.size]!
    match graph.witnesses.get? (edgeFrom, edgeTo) with
    | none => return false
    | some (stripeIdx, key) =>
      let stripe ← stripeAt lm stripeIdx
      let ok ← withStripeLock stripe do
        let entries ← stripe.entries.get
        match entries[key]? with
        | none => return false
        | some entry =>
          let live := snapshotOf stripeIdx key entry
          match live.waiters.findIdx? (·.tx == edgeFrom) with
          | none => return false  -- no longer waiting
          | some pos =>
            return (deriveTargets live pos).contains edgeTo
      if !ok then return false
  return true

/-- Flags `victim` in the live table (02 section 5.2):
sets the victim flag on its still-queued, still-ungranted
waiter and notifies it. False if the waiter is gone or
was granted in the meantime — the cycle has already
dissolved. -/
private def flagVictim (lm : LockManager)
    (graph : DetectionGraph) (victim : TxId) : IO Bool := do
  match graph.waiterAt.get? victim with
  | none => return false
  | some (stripeIdx, key) =>
    let stripe ← stripeAt lm stripeIdx
    withStripeLock stripe do
      let entries ← stripe.entries.get
      match entries[key]? with
      | none => return false
      | some entry =>
        for w in entry.waiters do
          let flags ← w.flags.get
          if w.tx == victim && !flags.granted then
            w.flags.set { flags with victim := true }
            w.cv.notifyOne
            return true
        return false

/-- Detection (02 sections 2–5), shared by the sweep and
the on-wait check. With `onlyThrough` set, only a cycle
through that transaction is looked for (the on-wait
targeted check); otherwise every cycle in the graph is
resolved. Returns the number of victims flagged. -/
def runDetection (lm : LockManager)
    (onlyThrough : Option TxId) : IO Nat := do
  let mut graph ← buildGraph lm
  let mut flagged := 0
  while true do
    let cycle ← match onlyThrough with
      | some tx => findCycleThrough graph.edges tx
      | none => findCycle graph.edges
    if cycle.isEmpty then break
    let victim ← pickVictim lm graph cycle
    if (← reverifyCycle lm graph cycle) &&
        (← flagVictim lm graph victim) then
      flagged := flagged + 1
      -- 00 section 5: each deadlock detection that aborts
      -- a victim is a WARN event in the text log. No key
      -- bytes — keys are user data.
      emitEvent lm
        s!"deadlock detected: tx {victim} chosen as victim of a {cycle.size}-transaction cycle; it is aborted with TxAborted"
    -- Remove the victim from the SNAPSHOT graph either way
    -- (02 section 4.2): flagged, its edges dissolve in the
    -- live table as it unwinds; unflagged (a cycle that
    -- failed re-verification is abandoned for this run,
    -- section 4.3), dropping the node is what lets this run
    -- move on to any other cycle instead of re-finding the
    -- same phantom. The next sweep rebuilds from the table.
    let mut edges := graph.edges.erase victim
    let mut pruned : Std.HashMap TxId (Array TxId) :=
      Std.HashMap.emptyWithCapacity
    for (tx, targets) in edges.toList do
      pruned := pruned.insert tx (targets.filter (· != victim))
    edges := pruned
    graph := { graph with edges }
    -- The targeted check resolves at most one cycle — the
    -- one the blocking request is part of; anything else is
    -- the sweep's business.
    if onlyThrough.isSome then break
  return flagged

/-- One full deadlock-detection sweep (02 sections 3 and
4): builds the wait-for graph from a stripe-by-stripe
snapshot of the table, resolves every cycle it contains
(each cycle re-verified against the live table before its
victim is flagged, 02 section 4.3), and returns how many
victims it flagged. The background scheduler of 00
section 6 calls this every
deadlock.detection_interval_ms; tests call it directly.
Safe to call concurrently with acquire/release. -/
def detectDeadlocks (lm : LockManager) : IO Nat :=
  runDetection lm none

-- ------------------------------------------------------------------
-- Acquire / release / interrupt (02 sections 1, 5.3)
-- ------------------------------------------------------------------

/-- The deadline half of the C++ wait loop's
`cv.wait_until(deadline)`: a detached timer task that
notifies the waiter's condvar when the deadline passes
(Lean's condvar has no timed wait). The wait loop
re-checks the deadline against the monotonic clock on
every wakeup, so an early or spurious notification is
harmless.
The timer polls in short chunks instead of sleeping
the whole budget in one go, and retires as soon as the
wait it serves has resolved — a flag set, or the
manager-wide interrupt: Lean's exit path waits for
every outstanding task, so a timer left asleep until
its deadline would hold the process open after the
wait (and the program) is over. -/
private def spawnDeadlineTimer (lm : LockManager)
    (waiter : LockWaiter) (deadline : Nat) : IO Unit := do
  let _ ← IO.asTask (prio := .dedicated) do
    let mut retired := false
    while !retired do
      let flags ← waiter.flags.get
      if flags.granted || flags.victim || flags.removed ||
          (← lm.interrupted.get) then
        retired := true
      else
        let now ← IO.monoMsNow
        if now >= deadline then
          waiter.cv.notifyOne
          retired := true
        else
          IO.sleep (UInt32.ofNat (min (deadline - now) 50))
  return

/-- The wait loop of 02 section 1.1 step 4, entered with
the stripe mutex held (and returning with it still held;
a condvar wait releases and reacquires it). The re-check
order is the C++'s: victim, granted, removed, deadline,
interrupted. The boolean half of the result is the
timed-out flag `acquire` logs on. -/
private partial def waitLoop (lm : LockManager)
    (stripe : LockStripe) (key : ByteArray)
    (waiter : LockWaiter) (deadline : Option Nat) :
    IO (LockResult × Bool) := do
  let flags ← waiter.flags.get
  if flags.victim then
    removeWaiterLocked stripe key waiter
    return (.deadlockVictim, false)
  if flags.granted then
    return (.granted, false)
  -- `removed` — releaseAll's defensive teardown — is
  -- folded in alongside granted: a removed waiter can no
  -- longer be granted, so its wait is over either way.
  if flags.removed then
    return (.interrupted, false)
  if let some d := deadline then
    if (← IO.monoMsNow) >= d then
      removeWaiterLocked stripe key waiter
      return (.timeout, true)
  if ← lm.interrupted.get then
    removeWaiterLocked stripe key waiter
    return (.interrupted, false)
  waiter.cv.waitUntil stripe.mutex do
    let flags ← waiter.flags.get
    if flags.victim || flags.granted || flags.removed then
      return true
    if ← lm.interrupted.get then return true
    match deadline with
    | some d => return (← IO.monoMsNow) >= d
    | none => return false
  waitLoop lm stripe key waiter deadline

/-- Acquires `mode` on `key` for `tx`, waiting if
necessary (02 section 1.1). Re-acquisition by a holder in
an equal or stronger mode succeeds immediately and never
queues; a shared-to-exclusive upgrade queues at the HEAD
of the wait queue (02 section 1.3). A request that is
about to block first runs the targeted deadlock check of
02 section 3, so a cycle this request closes is resolved
without waiting for the sweep. Held locks are released
only by `releaseAll` at the transaction's terminal
transition (strict 2PL). -/
def acquire (lm : LockManager) (tx : TxId) (key : ByteArray)
    (mode : LockMode) : IO LockResult := do
  -- An interrupted manager fails every request fast (02
  -- section 5.3).
  if ← lm.interrupted.get then return .interrupted
  let stripe ← stripeAt lm (stripeIndex key)
  let waiter ← newWaiter lm tx mode
  -- The per-request wait budget (02 section 5.3): the
  -- deadline is taken from the enqueue, and every acquire
  -- call gets a fresh one. 0 = no deadline.
  let timeoutMs ← lm.lockWaitTimeoutMs.get
  let now ← IO.monoMsNow
  let deadline : Option Nat :=
    if timeoutMs == 0 then none
    else some (now + timeoutMs.toNat)
  -- The first locked section: the holder fast path, the
  -- enqueue, and the first grant pass. `some r` ends the
  -- call with `r` at once; `none` means the request is
  -- queued ungranted and the call goes on to block. The
  -- waiter is returned because an upgrade replaces it with
  -- its upgrade-marked copy (same identity, flags, and
  -- condvar).
  let (early, waiter) ← withStripeLock stripe do
    if ← lm.interrupted.get then return (some .interrupted, waiter)
    let entries ← stripe.entries.get
    let entry := match entries[key]? with
      | some entry => entry
      | none => { holders := #[], waiters := #[] }
    -- Step 2 of 02 section 1.1: re-acquisition by a holder
    -- in an equal or stronger mode succeeds at once and
    -- never queues — the holder is already counted among
    -- the holders the grant rule checks, so this neither
    -- jumps the queue nor starves anyone (02 section 1.2).
    -- Holding Shared and asking for Exclusive is an
    -- upgrade, queued below.
    let mut upgrade := false
    let mut holderHit := false
    for (holder, held) in entry.holders do
      if holder == tx then
        if held == .exclusive || held == mode then
          holderHit := true
        else
          upgrade := true
        break
    if holderHit then return (some .granted, waiter)
    let waiter := if upgrade then { waiter with upgrade := true }
                  else waiter
    -- The uniform shape of 02 section 1.1: enqueue, then
    -- let the grant pass decide — there is no separate
    -- fast path to keep consistent with the queued path.
    -- Upgrades go to the head of the queue (02 section
    -- 1.3): the requester is already a holder, and
    -- queueing it behind the writers waiting for that very
    -- holding would manufacture a deadlock on every
    -- contended upgrade.
    let entry := if upgrade then
        { entry with waiters := #[waiter] ++ entry.waiters }
      else
        { entry with waiters := entry.waiters.push waiter }
    let entry ← runGrantPass entry
    stripe.entries.set (entries.insert key entry)
    let flags ← waiter.flags.get
    if flags.granted then return (some .granted, waiter)
    return (none, waiter)
  if let some r := early then return r
  -- The request is about to block. From here to the end
  -- of the wait this call counts as an active wait, so
  -- shutdown's drain (`waitForWaitsToDrain`) can tell when
  -- no transaction is still inside the lock manager (02
  -- section 5.3).
  do
    lm.drainMutex.lock
    try
      let n ← lm.activeWaits.get
      lm.activeWaits.set (n + 1)
    finally lm.drainMutex.unlock
  -- Run the targeted deadlock check (02 section 3,
  -- trigger 2). If this request closed a cycle, the cycle
  -- exists now and involves this transaction; resolving it
  -- here avoids waiting up to one sweep interval. The
  -- check may flag this very waiter as the victim — the
  -- wait loop below sees the flag before its first wait.
  -- (Skipped entirely when a test has disabled the check
  -- to stage a sweep-only resolution.)
  if ← lm.onWaitCheckEnabled.get then
    let _ ← runDetection lm (some tx)
  if let some d := deadline then
    spawnDeadlineTimer lm waiter d
  let (outcome, timedOut) ← withStripeLock stripe do
    waitLoop lm stripe key waiter deadline
  do
    lm.drainMutex.lock
    try
      let n ← lm.activeWaits.get
      lm.activeWaits.set (n - 1)
      if n - 1 == 0 then lm.drainCondvar.notifyAll
    finally lm.drainMutex.unlock
  if timedOut then
    -- The API reports a timeout exactly like a victim
    -- abort (Error::TxAborted — the recovery action is
    -- identical); the text log is where the two are
    -- distinguished (02 section 5.3). No key bytes: keys
    -- are user data.
    emitEvent lm
      s!"lock wait timeout: tx {tx} waited {timeoutMs} ms for a key lock; the transaction is aborted with TxAborted"
  return outcome

/-- Releases every lock in `keys` held by `tx` (the
transaction's lock list). One stripe mutex is taken at a
time, never two (02 section 1.4); each affected entry's
grant pass runs, and an entry left with no holders and no
waiters is erased, so the table's memory tracks live
contention only. -/
def releaseAll (lm : LockManager) (tx : TxId)
    (keys : Array ByteArray) : IO Unit := do
  for key in keys do
    let stripe ← stripeAt lm (stripeIndex key)
    withStripeLock stripe do
      let entries ← stripe.entries.get
      match entries[key]? with
      | none => return
      | some entry =>
        let mut e := entry
        e := { e with
          holders := e.holders.filter
            fun (holder, _) => holder != tx }
        -- A transaction releases only at its terminal
        -- transition, when it is not itself waiting — but
        -- shutdown's abort pass can release for a
        -- transaction whose own thread is still unwinding
        -- out of a wait (it was interrupted first, 02
        -- section 5.3). Drop any queued waiter of this
        -- transaction too, so a lock can never be granted
        -- later to a transaction that has already ended.
        let mut kept : Array LockWaiter := #[]
        for w in e.waiters do
          if w.tx == tx then
            let flags ← w.flags.get
            w.flags.set { flags with removed := true }
            w.cv.notifyOne
          else
            kept := kept.push w
        e := { e with waiters := kept }
        let granted ← runGrantPass e
        -- Entries are reclaimed once nothing holds or
        -- waits on the key, so table memory tracks live
        -- contention only.
        if granted.holders.isEmpty && granted.waiters.isEmpty then
          stripe.entries.set (entries.erase key)
        else
          stripe.entries.set (entries.insert key granted)

/-- Shutdown (02 section 5.3): sets the manager-wide
interrupt flag and wakes every waiter. Woken waiters
return `interrupted` and unwind through their own abort
path; every later acquire fails fast with `interrupted`.
DbInner calls this before its shutdown abort pass so the
pass never waits behind a blocked lock request. -/
def interruptAllWaits (lm : LockManager) : IO Unit := do
  lm.interrupted.set true
  for stripe in lm.stripes do
    withStripeLock stripe do
      let entries ← stripe.entries.get
      for (_, entry) in entries.toList do
        for waiter in entry.waiters do
          waiter.cv.notifyOne

/-- Blocks until every acquire that entered its wait has
left it. DbInner calls this immediately after
`interruptAllWaits`: 02 section 5.3's contract is that
the shutdown abort pass "finds no transaction still
inside the lock manager", and the interrupt alone only
starts the waiters unwinding — this is what waits for
the unwinding to finish. (What a woken transaction does
after leaving the lock manager — its own abort — is the
transaction layer's ordinary business, exactly as for any
in-flight operation during shutdown.) -/
def waitForWaitsToDrain (lm : LockManager) : IO Unit := do
  lm.drainMutex.lock
  try
    lm.drainCondvar.waitUntil lm.drainMutex do
      return (← lm.activeWaits.get) == 0
  finally lm.drainMutex.unlock

end LockManager

end JomoDB
