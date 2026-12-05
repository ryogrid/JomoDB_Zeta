/-
Log manager — port of `src/wal/log_manager.hpp` /
`src/wal/log_manager.cpp` (design-mvcc/03-wal-checkpoint-meta.md
section 5): the write-ahead log as a logical byte stream stored
in segment files

    <database path>.wal.NNNNNNNNNN       (N = 1, 2, 3, ...)

Segment N covers the stream offsets [(N-1)*segment_size,
N*segment_size). A record's LSN is its start offset in the
stream. Records never straddle segments: a record that does not
fit the current segment's remainder is preceded by zero padding
to the segment end and written at the next segment's first byte;
a record larger than a whole segment is refused at append time
(`Error.invalidArgument`, and — a caller bug, not an I/O
failure — it does not poison the log).

Append/flush semantics are steal / no-force (03 section 2.2):
`append` copies the record into an in-memory buffer and returns
its LSN; durability comes only from `flushUpTo`, which the
commit path calls with the commit record's end LSN. The first
write or sync failure poisons the manager with a sticky error:
subsequent appends and flushes fail fast with the stored error,
because once the byte stream has a hole, no later record can be
trusted. Construction cannot fail outwardly either — an invalid
segment size or an I/O failure while creating the segment is
latched the same way.

The manager owns only the current (tail) segment file; sealed
segments are synced before they are closed at rollover, so
`flushUpTo` syncs at most the current segment. Truncation (03
section 5.1) unlinks sealed segments lying entirely below
min(bound, flushed watermark) — never an unflushed byte, never
the current segment.

The read side is `LogReader`: a snapshot of the segment set at
open time (the segments present must form one contiguous run; a
non-final segment must be exactly full), positioned reads that
zero-fill the unwritten padding inside a segment's range, and a
forward `Scanner` whose clean end conditions are the torn tail,
verified zero padding, and the stream end. `readRecordAt` is
the random-access form the prev-LSN chain walks and the
fast-restart EndCheckpoint verification use. The FSM snapshot
loader (`load_fsm_snapshot`, `src/storage/free_space_map.cpp`)
also lands here: it is the one FSM function that consumes this
scanner, and both this module's and FreeSpaceMap's headers
recorded it as landing with the log manager (see PORTING.md).

Lean notes: the C++ manager is two mutexes (flush before
append, in that lock order) plus a condition variable and the
claim discipline — at most one out-of-buffer write in flight,
performed outside the append mutex so file writes stay in LSN
order. The port keeps that structure exactly: the state sits in
an `IO.Ref` behind a `Std.BaseMutex`, waits are
`Std.Condvar.waitUntil` on the append mutex, and the claimed
write / flush copy-write unlock, write, and relock just as the
C++ `std::unique_lock` dance does. Watermarks are monotone and
the invariant log_start <= flushed <= written <= next holds at
every instant, as in the C++.
-/
import Std.Sync
import Std.Data.HashMap
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.LogRecord
import JomoDB.FreeSpaceMap

namespace JomoDB

-- ------------------------------------------------------------------
-- Segment naming and sizes (log_manager.hpp)
-- ------------------------------------------------------------------

/-- Default segment size: the compiled-in default of
`wal.segment_size_bytes` (03 section 7.2). Callers that read the
configuration pass the configured value to the constructor. -/
def kDefaultWalSegmentSize : UInt64 := 16 * 1024 * 1024

/-- The append buffer's capacity when the caller does not say:
256 KiB — with records appended one page change at a time this
holds hundreds of records, so a typical commit group flushes
once for many appends. -/
def kDefaultLogBufferSize : Nat := 256 * 1024

/-- The on-disk name of segment `segmentIndex` (1-based) of the
log belonging to the database file at `dbPath`:
`"<dbPath>.wal."` followed by the index zero-padded to 10
digits (03 section 5.2). An index with more than 10 digits
prints in full (the C++ `snprintf("%010llu")` truncates only
the padding, never the digits). -/
def walSegmentFileName (dbPath : String) (segmentIndex : UInt64) :
    String :=
  let digits := toString segmentIndex
  let padding :=
    if digits.length < 10 then
      String.ofList (List.replicate (10 - digits.length) '0')
    else ""
  dbPath ++ ".wal." ++ padding ++ digits

-- ------------------------------------------------------------------
-- Filesystem helpers
-- ------------------------------------------------------------------

/-- The errno behind a core-IO filesystem failure, where the
runtime exposes one (the C++ carries `std::error_code` values
from `std::filesystem` the same way). -/
private def ioErrorErrno (e : IO.Error) : Option Int :=
  match e with
  | .otherError code _ => some (Int.ofNat code.toNat)
  | _ => none

/-- Whether the segment file of `index` exists (the C++
`segment_file_exists`: `std::filesystem::exists` with an error
code, i.e. false on any error). -/
private def segmentFileExists (dbPath : String) (index : UInt64) :
    IO Bool :=
  System.FilePath.pathExists (walSegmentFileName dbPath index)

/-- The size of the file at `path`, through the port's `File`
(the C++ reader open uses `std::filesystem::file_size`; the
failure is `Error.io` with the OS error, either way). -/
private def fileSizeOf (path : String) : IO (Result UInt64) := do
  match ← File.open path oRdOnly with
  | .error e => return .error e
  | .ok f =>
    let size ← f.size
    f.close
    return size

/-- Unlinks the segment file of `index` (truncation). Mirrors
`std::filesystem::remove(path, ec)`: a segment that is already
gone is not an error; a real failure is `Error.io` with the OS
error, reported without poisoning the writer (the log bytes
themselves are intact). -/
private def removeSegmentFile (dbPath : String) (index : UInt64) :
    IO (Result Unit) := do
  let path := walSegmentFileName dbPath index
  if !(← System.FilePath.pathExists path) then return .ok ()
  try
    IO.FS.removeFile path
    return .ok ()
  catch e =>
    return .error { error := .io, os_error := ioErrorErrno e }

-- ------------------------------------------------------------------
-- LogManager (log_manager.hpp)
-- ------------------------------------------------------------------

/-- The manager's mutable state, held in an `IO.Ref` behind the
append mutex (the C++ members guarded by `append_mutex_`;
`flushedLsn` is written only with both mutexes held and read
under the append mutex, exactly as in the C++). -/
private structure LogManagerState where
  /-- 1-based index of the segment `segmentFile` writes to. -/
  currentSegmentIndex : UInt64 := 1
  /-- The current segment, open for writing. -/
  segmentFile : File := default
  /-- Staged bytes, not yet written: the stream range
  [bufferBaseLsn, bufferBaseLsn + buffer.size). -/
  buffer : ByteArray := ByteArray.empty
  bufferBaseLsn : Lsn := 0
  /-- Offset the next append will get. -/
  nextLsn : Lsn := 0
  /-- Bytes handed to the OS. -/
  writtenLsn : Lsn := 0
  /-- Bytes known durable. -/
  flushedLsn : Lsn := 0
  /-- The first LSN still present in the log: the start of the
  oldest surviving segment. Raised by `truncateBelow`. -/
  logStartLsn : Lsn := 0
  /-- A write claimed under the lock and running outside it:
  while set, other appends wait rather than pile onto the
  buffer, so file writes stay in LSN order. -/
  writeInFlight : Bool := false
  /-- Stream range of the in-flight write:
  [inFlightBase, inFlightEnd). -/
  inFlightBase : Lsn := 0
  inFlightEnd : Lsn := 0
  /-- A flush copy-write is outside the claim discipline; while
  one runs, segment rollover must wait, because the roll closes
  the file the flush is writing to. -/
  flushInFlight : Bool := false
  /-- The sticky error: once set it never clears; Db::open
  recovery is the only way forward. -/
  sticky : Option ErrorState := none
  deriving Inhabited

/-- The WAL writer (C++ `LogManager`). Owns only the current
(tail) segment file. All operations are IO actions; the
append mutex serialises the state, the flush mutex serialises
flushers and truncators against each other (always taken
before the append mutex, as in the C++). -/
structure LogManager where
  dbPath : String
  segmentSize : UInt64
  /-- Append buffer capacity in bytes. -/
  capacity : Nat
  appendMutex : Std.BaseMutex
  appendCondvar : Std.Condvar
  flushMutex : Std.BaseMutex
  state : IO.Ref LogManagerState

namespace LogManager

/-- LSN geometry of segment `index` (1-based): its first
stream offset. -/
private def segmentBegin (lm : LogManager) (index : UInt64) :
    Lsn :=
  (index - 1) * lm.segmentSize

/-- LSN geometry of segment `index` (1-based): its end offset
(the next segment's begin). -/
private def segmentEnd (lm : LogManager) (index : UInt64) : Lsn :=
  index * lm.segmentSize

/-- Runs `k` under the append mutex (the C++ `std::lock_guard`
scopes). -/
private def withAppendLock (lm : LogManager) (k : IO α) :
    IO α := do
  lm.appendMutex.lock
  try k finally lm.appendMutex.unlock

/-- Sets the sticky error if unset (the C++
`poison_locked`: the stored error carries the code only, no
`os_error` — contrast the constructor, which latches the full
`ErrorState` of the failure it met). Caller holds the append
mutex and notifies waiters itself. -/
private def poison (st : LogManagerState) (error : Error) :
    LogManagerState :=
  if st.sticky.isSome then st else { st with sticky := some { error } }

/-- Opens (creating if needed) the segment containing
`startLsn` — for a fresh database, 0 and segment 1. The caller
passes the log start the meta page recorded (03 section 5.2);
segments below it may already be truncated away, and the
manager never looks at them.

Construction cannot fail outwardly: an invalid segment size or
an I/O failure while creating the segment is latched as the
sticky error, and every operation then fails fast with it. -/
def new (dbPath : String) (segmentSize : UInt64) (startLsn : Lsn)
    (bufferCapacity : Nat := kDefaultLogBufferSize) :
    IO LogManager := do
  let lm : LogManager := {
    dbPath := dbPath
    segmentSize := segmentSize
    capacity := bufferCapacity
    appendMutex := ← Std.BaseMutex.new
    appendCondvar := ← Std.Condvar.new
    flushMutex := ← Std.BaseMutex.new
    state := ← IO.mkRef {}
  }
  if segmentSize == 0 || segmentSize < kPageSize.toUInt64 ||
      bufferCapacity == 0 then
    -- A segment must hold at least one page image record, and
    -- the append buffer must hold at least one byte; anything
    -- else is a configuration error, latched sticky like an
    -- I/O failure so every operation fails fast with it.
    lm.state.set { sticky := some { error := .invalidArgument } }
    return lm
  let currentSegmentIndex := startLsn / segmentSize + 1
  let mut st : LogManagerState := {
    currentSegmentIndex := currentSegmentIndex
    bufferBaseLsn := startLsn
    nextLsn := startLsn
    writtenLsn := startLsn
    flushedLsn := startLsn
  }
  -- The log start is the first byte of the oldest segment
  -- still present: walk down from the resume segment while the
  -- previous segment file exists. (A hole below the resume
  -- segment — an earlier segment missing while an even earlier
  -- one exists — is corruption the LogReader reports at open;
  -- the writer's walk simply stops at the hole, which is
  -- safe: truncation only ever unlinks from this start upward.)
  let mut first := currentSegmentIndex
  if !(← segmentFileExists dbPath first) && first > 1 then
    first := first - 1  -- the resume segment may not exist yet
  while first > 1 && (← segmentFileExists dbPath (first - 1)) do
    first := first - 1
  st := { st with logStartLsn := (first - 1) * segmentSize }
  -- A mid-segment resume requires the segment to already
  -- exist: creating it here would fabricate a zero-filled hole
  -- where records were lost, and zeros decode as padding —
  -- silently truncating the log. Refuse (sticky) instead.
  if !(← segmentFileExists dbPath currentSegmentIndex) &&
      startLsn % segmentSize != 0 then
    lm.state.set { st with sticky := some { error := .corrupt } }
    return lm
  let creating := !(← segmentFileExists dbPath currentSegmentIndex)
  match ← File.open (walSegmentFileName dbPath currentSegmentIndex)
      (oRdWr ||| oCreat) with
  | .error e =>
    lm.state.set { st with sticky := some e }
    return lm
  | .ok file =>
    st := { st with segmentFile := file }
    lm.state.set st
    if creating then
      -- Make the new segment's name durable before any record
      -- can be flushed into it.
      match ← syncParentDir dbPath with
      | .error e => lm.state.set { st with sticky := some e }
      | .ok () => pure ()
    return lm

/-- The sticky error, if a write or sync has failed. -/
def stickyError (lm : LogManager) : IO (Option ErrorState) :=
  lm.withAppendLock do
    let st ← lm.state.get
    return st.sticky

/-- Offset the next append will get. -/
def nextLsn (lm : LogManager) : IO Lsn :=
  lm.withAppendLock do
    let st ← lm.state.get
    return st.nextLsn

/-- Bytes handed to the OS. -/
def writtenLsn (lm : LogManager) : IO Lsn :=
  lm.withAppendLock do
    let st ← lm.state.get
    return st.writtenLsn

/-- Bytes known durable. -/
def flushedLsn (lm : LogManager) : IO Lsn :=
  lm.withAppendLock do
    let st ← lm.state.get
    return st.flushedLsn

/-- The first LSN still present in the log. -/
def logStartLsn (lm : LogManager) : IO Lsn :=
  lm.withAppendLock do
    let st ← lm.state.get
    return st.logStartLsn

/-- A consistent snapshot of all watermarks under one lock
acquisition — the tuple the tests assert the invariant on,
since separate calls can straddle an append and appear
(spuriously) out of order. -/
structure Watermarks where
  next : Lsn
  written : Lsn
  flushed : Lsn
  logStart : Lsn
  deriving DecidableEq, Repr, Inhabited

/-- All four watermarks, consistently. -/
def watermarks (lm : LogManager) : IO Watermarks :=
  lm.withAppendLock do
    let st ← lm.state.get
    return { next := st.nextLsn, written := st.writtenLsn,
             flushed := st.flushedLsn, logStart := st.logStartLsn }

/-- Closes the current segment file and latches a `DbClosed`
sticky error, so a shut-down DbInner releases the WAL's
descriptor while the object still lives. Idempotent. -/
def close (lm : LogManager) : IO Unit :=
  lm.withAppendLock do
    let st ← lm.state.get
    st.segmentFile.close
    if st.sticky.isNone then
      lm.state.set { st with sticky := some { error := .dbClosed } }
    lm.appendCondvar.notifyAll

end LogManager

namespace LogManager

-- ------------------------------------------------------------------
-- Append path internals. Each of these is called with the
-- append mutex held and returns with it held (the C++
-- `*_locked` functions taking the caller's `unique_lock`); the
-- out-of-lock writes unlock and relock around the file call,
-- exactly as the C++ does.
-- ------------------------------------------------------------------

/-- Performs one claim cycle: the current buffer content is
claimed, written to the current segment outside the lock, and
the claim is completed (watermarks advanced, waiters woken).
Precondition: the buffer is non-empty and no write is in
flight. On failure the sticky error is set. -/
private def claimBufferLocked (lm : LogManager) :
    IO (Result Unit) := do
  let st ← lm.state.get
  -- Claim the whole current buffer: the swap advances
  -- bufferBaseLsn past the claimed bytes while the mutex is
  -- held; the write itself happens outside the mutex, to the
  -- current segment (the buffer never spans a segment boundary:
  -- rollover only happens with an empty buffer).
  let claimed := st.buffer
  let claimBegin := st.bufferBaseLsn
  let claimEnd := claimBegin + claimed.size.toUInt64
  let fileOffset := claimBegin - segmentBegin lm st.currentSegmentIndex
  let file := st.segmentFile
  lm.state.set { st with
    buffer := ByteArray.empty
    bufferBaseLsn := claimEnd
    writeInFlight := true
    inFlightBase := claimBegin
    inFlightEnd := claimEnd }
  lm.appendMutex.unlock
  let written ← file.writeAt fileOffset claimed
  lm.appendMutex.lock
  let st ← lm.state.get
  lm.state.set { st with writeInFlight := false }
  match written with
  | .error e =>
    -- The range stays an unwritten hole; the sticky error
    -- fails every later append and flush fast. Waiters are
    -- woken so they observe it too.
    lm.state.set (poison (← lm.state.get) e.error)
    lm.appendCondvar.notifyAll
    return .error e
  | .ok () =>
    -- Ranges are claimed in LSN order and only one is in
    -- flight, so the written prefix advances past exactly this
    -- range — but not necessarily FROM the value it had when
    -- the claim was taken: a flush copy-write can already have
    -- written this range's bytes and advanced writtenLsn past
    -- claimEnd while this write was in flight. The completion
    -- therefore advances writtenLsn with a max, never an
    -- assignment: writtenLsn is monotone, which is what makes
    -- flushedLsn <= writtenLsn hold at every instant.
    let st ← lm.state.get
    if st.writtenLsn < claimEnd then
      lm.state.set { st with writtenLsn := claimEnd }
    lm.appendCondvar.notifyAll
    return .ok ()

/-- Syncs and closes the current segment, then creates the
next one (with a directory sync, so the new segment's name is
durable before any record can be flushed into it).
Precondition: the buffer is empty, no write is in flight, and
nextLsn is at a segment boundary. On failure the sticky error
is set. -/
private def rollSegmentLocked (lm : LogManager) :
    IO (Result Unit) := do
  -- The current segment is sealed: every byte in it is written
  -- (the buffer is empty and no write is in flight), so one
  -- sync makes the whole segment durable before it is closed.
  let st ← lm.state.get
  match ← st.segmentFile.sync with
  | .error e =>
    lm.state.set (poison (← lm.state.get) e.error)
    lm.appendCondvar.notifyAll
    return .error e
  | .ok () => pure ()
  let st ← lm.state.get
  st.segmentFile.close
  let nextIndex := st.currentSegmentIndex + 1
  match ← File.open (walSegmentFileName lm.dbPath nextIndex)
      (oRdWr ||| oCreat) with
  | .error e =>
    lm.state.set (poison (← lm.state.get) e.error)
    lm.appendCondvar.notifyAll
    return .error e
  | .ok file =>
    lm.state.set { (← lm.state.get) with
      segmentFile := file, currentSegmentIndex := nextIndex }
    match ← syncParentDir lm.dbPath with
    | .error e =>
      lm.state.set (poison (← lm.state.get) e.error)
      lm.appendCondvar.notifyAll
      return .error e
    | .ok () => return .ok ()

/-- Pads the current segment's remainder with zeros and rolls
to the next segment, so that on success nextLsn is the first
byte of a fresh segment. Waits for in-flight writes (claims,
direct writes, and flush copy-writes) to finish first: the
roll closes the segment file they are writing to. -/
private partial def padAndRollLocked (lm : LogManager) :
    IO (Result Unit) := do
  let st ← lm.state.get
  if let some e := st.sticky then return .error e
  if st.writeInFlight || st.flushInFlight then
    -- The roll closes the segment file; no write of any kind
    -- may be running against it.
    lm.appendCondvar.waitUntil lm.appendMutex do
      let s ← lm.state.get
      return !(s.writeInFlight || s.flushInFlight) || s.sticky.isSome
    padAndRollLocked lm
  else
    let segEnd := segmentEnd lm st.currentSegmentIndex
    if st.nextLsn == segEnd then
      if !st.buffer.isEmpty then
        -- The padding (or the segment's tail records) is still
        -- only in the buffer: write it out first.
        match ← claimBufferLocked lm with
        | .error e => return .error e
        | .ok () => padAndRollLocked lm
      else
        rollSegmentLocked lm
    else
      -- nextLsn < segEnd: stage zero padding up to the segment
      -- end. The padding consumes LSNs exactly like record
      -- bytes, which is what makes the next segment start at
      -- its boundary offset.
      let room := lm.capacity - st.buffer.size
      if room == 0 then
        match ← claimBufferLocked lm with
        | .error e => return .error e
        | .ok () => padAndRollLocked lm
      else
        let n := min (segEnd - st.nextLsn).toNat room
        lm.state.set { st with
          buffer := st.buffer ++ ⟨Array.replicate n 0⟩
          nextLsn := st.nextLsn + n.toUInt64 }
        padAndRollLocked lm

/-- The append loop proper: entered with the sticky and size
checks done, the append mutex held; returns with it held. -/
private partial def appendLoop (lm : LogManager)
    (record : ByteArray) : IO (Result Lsn) := do
  let st ← lm.state.get
  if let some e := st.sticky then return .error e
  if record.size.toUInt64 >
      segmentEnd lm st.currentSegmentIndex - st.nextLsn then
    -- The record does not fit the current segment's remainder:
    -- pad the segment out with zeros and roll, then retry. The
    -- check sits inside the loop because the remainder can
    -- shrink while this append waits: other appends reserve
    -- space concurrently, and only the state at reservation
    -- time decides placement.
    match ← padAndRollLocked lm with
    | .error e => return .error e
    | .ok () => appendLoop lm record
  else if record.size <= lm.capacity - st.buffer.size then
    -- Reserve + copy-in, atomically: the record's LSN is
    -- nextLsn and the bytes are in the buffer before the mutex
    -- is released, so the two can never be reordered.
    let lsn := st.nextLsn
    lm.state.set { st with
      buffer := st.buffer ++ record
      nextLsn := st.nextLsn + record.size.toUInt64 }
    return .ok lsn
  else if st.writeInFlight then
    -- Claim discipline: at most one out-of-buffer write is in
    -- flight; a spiller waits for it to complete.
    lm.appendCondvar.waitUntil lm.appendMutex do
      let s ← lm.state.get
      return !s.writeInFlight || s.sticky.isSome
    appendLoop lm record
  else if st.buffer.isEmpty then
    -- Oversized record (larger than the whole buffer): written
    -- directly at its reserved offset. The buffer is empty and
    -- no write is in flight, so writtenLsn == nextLsn here:
    -- the direct write starts exactly at the end of the
    -- written prefix, like a claim write.
    let lsn := st.nextLsn
    let «end» := lsn + record.size.toUInt64
    let fileOffset := lsn - segmentBegin lm st.currentSegmentIndex
    let file := st.segmentFile
    lm.state.set { st with
      nextLsn := «end»
      writeInFlight := true
      inFlightBase := lsn
      inFlightEnd := «end» }
    lm.appendMutex.unlock
    let written ← file.writeAt fileOffset record
    lm.appendMutex.lock
    let st ← lm.state.get
    lm.state.set { st with writeInFlight := false }
    match written with
    | .error e =>
      lm.state.set (poison (← lm.state.get) e.error)
      lm.appendCondvar.notifyAll
      return .error e
    | .ok () =>
      -- writtenLsn is monotone (see claimBufferLocked):
      -- advance with a max, never an assignment.
      let st ← lm.state.get
      let st := if st.writtenLsn < «end» then
        { st with writtenLsn := «end» } else st
      -- The empty buffer starts at the direct write's end.
      lm.state.set { st with bufferBaseLsn := «end» }
      lm.appendCondvar.notifyAll
      return .ok lsn
  else
    -- Spill: claim the whole current buffer, then retry.
    match ← claimBufferLocked lm with
    | .error e => return .error e
    | .ok () => appendLoop lm record

/-- Appends one encoded record and returns its LSN. If the
record does not fit the current segment's remainder, zero
padding to the segment end is appended first (it consumes LSNs
like any other stream bytes) and the record lands at the next
segment's first byte. A record larger than the segment size is
`Error.invalidArgument`. The record is NOT durable when this
returns; see `flushUpTo`. -/
def append (lm : LogManager) (record : ByteArray) :
    IO (Result Lsn) := do
  lm.appendMutex.lock
  try
    let st ← lm.state.get
    if let some e := st.sticky then return .error e
    if record.size.toUInt64 > lm.segmentSize then
      -- Records never straddle segments (03 section 5.2), so a
      -- record larger than a whole segment can never be
      -- placed. This is a caller bug, not an I/O failure: it
      -- does not poison the log.
      return .error { error := .invalidArgument }
    appendLoop lm record
  finally
    lm.appendMutex.unlock

end LogManager

namespace LogManager

/-- Drops the flushed prefix from the append buffer by offset.
Caller holds the append mutex. -/
private def dropFlushedPrefix (lm : LogManager) : IO Unit := do
  let st ← lm.state.get
  if st.flushedLsn <= st.bufferBaseLsn then return  -- nothing to drop
  -- If a claim swapped the buffer during a flush's write, the
  -- base moved past flushedLsn and the drop is a no-op (the
  -- check above); the min() covers a buffer shorter than the
  -- flushed span for the same reason.
  let drop := min (st.flushedLsn - st.bufferBaseLsn).toNat
    st.buffer.size
  lm.state.set { st with
    buffer := st.buffer.extract drop st.buffer.size
    bufferBaseLsn := st.bufferBaseLsn + drop.toUInt64 }

/-- Waits for an in-flight out-of-buffer write whose range
intersects (flushedLsn, goal): bytes not yet written to the
file cannot be made durable, so a flush never syncs or raises
flushedLsn past writtenLsn. Caller holds both mutexes; the
wait releases the append mutex only, as in the C++. Returns
the sticky error if the waited-on write poisoned the log. -/
private def flushWaitInFlight (lm : LogManager) (goal : Lsn) :
    IO (Result Unit) := do
  let st ← lm.state.get
  let cond := st.writtenLsn < goal && st.writeInFlight &&
    st.inFlightBase < goal && st.inFlightEnd > st.flushedLsn
  if !cond then return .ok ()
  lm.appendCondvar.waitUntil lm.appendMutex do
    let s ← lm.state.get
    let c := s.writtenLsn < goal && s.writeInFlight &&
      s.inFlightBase < goal && s.inFlightEnd > s.flushedLsn
    return !c || s.sticky.isSome
  let st ← lm.state.get
  if let some e := st.sticky then return .error e
  return .ok ()

/-- The flush proper: both mutexes held on entry and on
return; the file write/sync runs with the append mutex
released and `flushInFlight` set (which bars rollover, since
the roll closes this file). -/
private def flushLocked (lm : LogManager) (target : Lsn) :
    IO (Result Unit) := do
  let st ← lm.state.get
  if let some e := st.sticky then return .error e
  if st.flushedLsn >= target then return .ok ()
  -- A flush never reaches for bytes that have not been appended.
  let goal := min target st.nextLsn
  if goal <= st.flushedLsn then return .ok ()
  match ← flushWaitInFlight lm goal with
  | .error e => return .error e
  | .ok () => pure ()
  let st ← lm.state.get
  if st.writtenLsn >= goal then
    -- Everything up to the goal is already in a segment file
    -- (claim or direct writes). Sealed segments were synced at
    -- rollover, so syncing the current segment makes the whole
    -- prefix up to the goal durable.
    let file := st.segmentFile
    lm.state.set { st with flushInFlight := true }
    lm.appendMutex.unlock
    let synced ← file.sync
    lm.appendMutex.lock
    lm.state.set { (← lm.state.get) with flushInFlight := false }
    lm.appendCondvar.notifyAll  -- a roll may be waiting for this
    match synced with
    | .error e =>
      lm.state.set (poison (← lm.state.get) e.error)
      lm.appendCondvar.notifyAll
      return .error e
    | .ok () =>
      let st ← lm.state.get
      let newFlushed := min goal st.writtenLsn
      if st.flushedLsn < newFlushed then
        lm.state.set { st with flushedLsn := newFlushed }
      dropFlushedPrefix lm
      return .ok ()
  else
    -- No out-of-buffer write is in flight over the unwritten
    -- span, so the bytes [writtenLsn, goal) are all in the
    -- buffer (the buffer may also hold a copy of already-written
    -- bytes below writtenLsn, down to bufferBaseLsn; copying
    -- from the base rewrites identical bytes at identical
    -- offsets, which is harmless). The range lies wholly in the
    -- current segment — the buffer never spans a rollover — so
    -- one positioned write plus one sync of the current segment
    -- covers it.
    let copyBase := st.bufferBaseLsn
    let copyLen := (goal - copyBase).toNat
    let bytes := st.buffer.extract 0 copyLen
    let fileOffset := copyBase - segmentBegin lm st.currentSegmentIndex
    let file := st.segmentFile
    lm.state.set { st with flushInFlight := true }
    lm.appendMutex.unlock
    let written ← file.writeAt fileOffset bytes
    let synced ← match written with
      | .ok () => file.sync
      | .error _ => pure written
    lm.appendMutex.lock
    lm.state.set { (← lm.state.get) with flushInFlight := false }
    lm.appendCondvar.notifyAll  -- a roll may be waiting for this
    match written, synced with
    | .error e, _ =>
      lm.state.set (poison (← lm.state.get) e.error)
      lm.appendCondvar.notifyAll
      return .error e
    | _, .error e =>
      lm.state.set (poison (← lm.state.get) e.error)
      lm.appendCondvar.notifyAll
      return .error e
    | .ok (), .ok () =>
      -- The position state may have moved while the mutex was
      -- released; re-read it rather than reusing the values
      -- observed before the write. writtenLsn never moves
      -- backwards, so covering the written range is a max().
      let st ← lm.state.get
      let st := if st.writtenLsn < copyBase + copyLen.toUInt64 then
        { st with writtenLsn := copyBase + copyLen.toUInt64 }
        else st
      let newFlushed := min goal st.writtenLsn
      let st := if st.flushedLsn < newFlushed then
        { st with flushedLsn := newFlushed } else st
      lm.state.set st
      dropFlushedPrefix lm
      return .ok ()

/-- Makes every byte with offset < `lsn` durable: writes out
any buffered prefix up to that point and syncs the current
segment file (sealed segments were synced at rollover).
Idempotent and safe to call concurrently with append and with
other flushes. A target beyond the durable watermark already
reached is a no-op. -/
def flushUpTo (lm : LogManager) (lsn : Lsn) :
    IO (Result Unit) := do
  -- Flushers are serialized before any of them looks at the
  -- position state; the flush mutex is held for the whole call,
  -- including waits and the sync. Appends never take it.
  lm.flushMutex.lock
  try
    lm.appendMutex.lock
    try
      flushLocked lm lsn
    finally
      lm.appendMutex.unlock
  finally
    lm.flushMutex.unlock

/-- The unlink walk of `truncateBelow`, minus the unlinking:
same clip by the durable watermark, same whole-segment and
never-the-current-segment rules. Pure on a state snapshot. -/
private partial def walkBound (lm : LogManager) (current : UInt64)
    (limit : Lsn) : Lsn → Lsn
  | start =>
    if start < limit then
      let index := start / lm.segmentSize + 1
      if index >= current then start
      else
        let «end» := segmentEnd lm index
        if «end» > limit then start
        else walkBound lm current limit «end»
    else start

/-- The log start `truncateBelow bound` would produce, without
unlinking anything. The checkpoint protocol publishes this
value in the meta page BEFORE it unlinks: no segment is ever
deleted on the strength of a meta state that is not itself
durable (03 section 6.3). The prediction is exact for the
checkpoint's bound: the bound never exceeds the
BeginCheckpoint LSN, which the protocol's flush has already
made durable, so the flushed-watermark clip evaluates
identically at prediction time and at unlink time. -/
def logStartForBound (lm : LogManager) (bound : Lsn) : IO Lsn := do
  lm.flushMutex.lock
  try
    lm.appendMutex.lock
    try
      let st ← lm.state.get
      let limit := min bound st.flushedLsn
      return walkBound lm st.currentSegmentIndex limit st.logStartLsn
    finally
      lm.appendMutex.unlock
  finally
    lm.flushMutex.unlock

/-- The unlink loop of `truncateBelow`: both mutexes held.
`removedAny` tracks whether any segment went away (the caller
owes the directory a sync if so). A remove failure is reported
without poisoning the writer; segments already unlinked stay
unlinked and logStartLsn already reflects them. -/
private partial def truncateLoop (lm : LogManager) (limit : Lsn)
    (removedAny : Bool) : IO (Result Bool) := do
  let st ← lm.state.get
  if st.logStartLsn >= limit then return .ok removedAny
  let index := st.logStartLsn / lm.segmentSize + 1
  if index >= st.currentSegmentIndex then
    return .ok removedAny  -- never the current segment
  let «end» := segmentEnd lm index
  if «end» > limit then
    return .ok removedAny  -- only whole segments below the bound
  match ← removeSegmentFile lm.dbPath index with
  | .error e => return .error e
  | .ok () =>
    lm.state.set { (← lm.state.get) with logStartLsn := «end» }
    truncateLoop lm limit true

/-- Deletes whole segments lying entirely below `bound` (03
section 5.1): a segment is unlinked only if its end offset is
<= min(bound, flushedLsn) — never an unflushed byte, never the
current segment — so the caller (the checkpoint protocol)
supplies the truncation bound T and the durable watermark
clips it further. Returns the new log start LSN. A bound at or
below the current log start is a no-op. -/
def truncateBelow (lm : LogManager) (bound : Lsn) :
    IO (Result Lsn) := do
  -- Same lock order as flushUpTo (flush mutex before append
  -- mutex): truncation must not race a flush's watermark
  -- advance, and it only unlinks segments the durable
  -- watermark has already passed.
  lm.flushMutex.lock
  try
    lm.appendMutex.lock
    try
      let st ← lm.state.get
      let limit := min bound st.flushedLsn
      match ← truncateLoop lm limit false with
      | .error e => return .error e
      | .ok removedAny =>
        if removedAny then
          -- The unlinks themselves must be durable, or a crash
          -- could resurrect a segment the meta page no longer
          -- expects (the reader would still accept it — the
          -- run stays contiguous — but the truncation bound is
          -- a recovery promise, so persist it).
          match ← syncParentDir lm.dbPath with
          | .error e => return .error e
          | .ok () => pure ()
        let st ← lm.state.get
        return .ok st.logStartLsn
    finally
      lm.appendMutex.unlock
  finally
    lm.flushMutex.unlock

end LogManager

-- ------------------------------------------------------------------
-- LogReader (log_manager.hpp)
-- ------------------------------------------------------------------

/-- Read access to the segment files, for recovery (03 section
5.2) and for the truncation bookkeeping of the checkpoint
protocol. A LogReader snapshots the segment set at `open`
time; bytes are read from the segment files on demand.
Recovery opens its reader on a quiescent log (before the
writer starts), so the snapshot never has to track concurrent
appends — and the segment-file cache below is, like the C++'s,
an unsynchronised mutable map behind that assumption. -/
structure LogReader where
  dbPath : String
  segmentSize : UInt64
  /-- The segment indices present at open: sorted, contiguous. -/
  segments : Array UInt64
  /-- Total logical length of the stream: the last segment's
  end is taken from its file size, so a torn tail segment
  simply ends the stream where the file ends. -/
  streamSize : UInt64 := 0
  /-- The first LSN present (0 until a truncation removes
  segment 1). -/
  firstLsn : Lsn := 0
  /-- Lazily opened segment files, by index (the C++'s mutable
  `open_segments_` cache). -/
  openSegments : IO.Ref (Std.HashMap UInt64 File)

namespace LogReader

/-- Enumerates the segments of the log at `dbPath`. The
segments present must form a contiguous run of indices; a gap
(a middle segment missing) is `Error.corrupt`, as is a segment
file larger than the segment size. No segments at all is an
empty stream, not an error. -/
def «open» (dbPath : String) (segmentSize : UInt64) :
    IO (Result LogReader) := do
  if segmentSize == 0 then
    return .error { error := .invalidArgument }
  let db := System.FilePath.mk dbPath
  let dir := match db.parent with
    | some p => if p.toString.isEmpty then "." else p.toString
    | none => "."
  let namePrefix := (db.fileName.getD "") ++ ".wal."
  let entries ← try
      System.FilePath.readDir dir
    catch e =>
      return .error { error := .io, os_error := ioErrorErrno e }
  -- A segment file's name is the prefix plus exactly 10
  -- digits; anything else in the directory is not ours.
  let prefixBytes := namePrefix.toByteArray.size
  let mut indices : Array UInt64 := #[]
  for entry in entries do
    let name := entry.fileName
    let nameBytes := name.toByteArray
    if nameBytes.size == prefixBytes + 10 &&
        name.startsWith namePrefix then
      let digits := nameBytes.extract prefixBytes nameBytes.size
      let mut allDigits := true
      let mut value : UInt64 := 0
      for i in [0:digits.size] do
        let b := digits[i]!
        if b < 48 || 57 < b then allDigits := false
        value := value * 10 + (b - 48).toUInt64
      if allDigits then indices := indices.push value
  indices := indices.qsort (· < ·)
  -- Sort and dedup (two directory entries cannot share a name,
  -- but the C++ dedups what it collected, so the port does).
  let mut unique : Array UInt64 := #[]
  for index in indices do
    if unique.back? != some index then unique := unique.push index
  indices := unique
  let cache ← IO.mkRef (∅ : Std.HashMap UInt64 File)
  if indices.isEmpty then
    return .ok { dbPath, segmentSize, segments := indices,
                 openSegments := cache }
  -- The segments present must be one contiguous run: a missing
  -- middle segment is a hole in the logical stream, and no
  -- recovery pass may paper over it.
  for i in [1:indices.size] do
    if indices[i]! != indices[i - 1]! + 1 then
      return .error { error := .corrupt }
  -- Every segment file must fit its segment's range; the last
  -- segment's file size fixes the stream's end. A NON-final
  -- segment must be exactly full: a sealed segment was padded
  -- and written to its whole range before the writer rolled
  -- past it (03 section 5.2), so a short one is a gap in the
  -- logical stream — Corrupt, not padding the reader may paper
  -- over with zeros.
  let mut streamSize : UInt64 := 0
  for i in [0:indices.size] do
    match ← fileSizeOf (walSegmentFileName dbPath indices[i]!) with
    | .error e => return .error e
    | .ok size =>
      if size > segmentSize then
        return .error { error := .corrupt }
      if i + 1 < indices.size && size != segmentSize then
        return .error { error := .corrupt }
      if i + 1 == indices.size then
        streamSize := (indices[i]! - 1) * segmentSize + size
  let firstLsn := (indices[0]! - 1) * segmentSize
  return .ok { dbPath, segmentSize, segments := indices,
               streamSize, firstLsn, openSegments := cache }

/-- Opens (and caches) the file of one segment for reading. -/
private def segmentFile (reader : LogReader) (index : UInt64) :
    IO (Result File) := do
  let cache ← reader.openSegments.get
  match cache.get? index with
  | some file => return .ok file
  | none =>
    match ← File.open (walSegmentFileName reader.dbPath index)
        oRdOnly with
    | .error e => return .error e
    | .ok file =>
      reader.openSegments.set (cache.insert index file)
      return .ok file

/-- Closes every segment file the reader has cached and
forgets them — the closes the C++ `LogReader`'s
destructor performs, which the port must make explicit:
a `File` is a raw descriptor with no finaliser, so a
reader dropped with a populated cache leaks one
descriptor per segment for the rest of the process's
life (an open-heavy suite run accumulated hundreds,
all pointing at long-deleted scratch files). Idempotent;
the reader stays usable — a later read reopens what it
needs. Callers close the reader when its work is done:
`DbInner.openExisting` does, once recovery has run. -/
def close (reader : LogReader) : IO Unit := do
  let cache ← reader.openSegments.get
  reader.openSegments.set ∅
  for (_, file) in cache.toList do
    file.close

/-- Reads `count` stream bytes starting at `offset` (the C++
`read_at` filling a caller span; here the bytes are returned).
Reading past the stream end is `Error.io` (a short read).
Bytes inside a segment's range but past that segment file's
actual size read as zeros: they are unwritten padding (a crash
before the padding write completed), and records are
CRC-protected, so zeros can never be mistaken for a record. -/
def readAt (reader : LogReader) (offset : Lsn) (count : Nat) :
    IO (Result ByteArray) := do
  if offset + count.toUInt64 > reader.streamSize then
    -- A short read: the caller asked for bytes the stream does
    -- not have (same contract as File.readAt).
    return .error { error := .io }
  let mut out : ByteArray := ByteArray.empty
  let mut done : Nat := 0
  while done < count do
    let pos := offset + done.toUInt64
    let index := pos / reader.segmentSize + 1
    let inSeg := pos - (index - 1) * reader.segmentSize
    let chunk := min (count - done) (reader.segmentSize - inSeg).toNat
    match ← reader.segmentFile index with
    | .error e => return .error e
    | .ok file =>
      match ← file.size with
      | .error e => return .error e
      | .ok fileSize =>
        let fromFile := if inSeg < fileSize then
          min chunk (fileSize - inSeg).toNat else 0
        let mut piece : ByteArray := ByteArray.empty
        if fromFile > 0 then
          match ← file.readAt inSeg fromFile with
          | .error e => return .error e
          | .ok bytes => piece := bytes
        out := out ++ piece ++
          ⟨Array.replicate (chunk - fromFile) 0⟩
        done := done + chunk
  return .ok out

/-- Forward record iteration starting at an arbitrary LSN —
the entry point recovery uses to begin at the redo start LSN
of the last EndCheckpoint (03 section 6.2) rather than at the
log start. The cursor state sits in a ref (construction is an
IO action; the C++'s is a plain value). -/
structure Scanner where
  reader : LogReader
  pos : IO.Ref Lsn

/-- A scanner positioned at `start`. The start LSN must be a
record boundary (or a segment start); starting mid-record
surfaces as a decode failure, i.e. the end of the scan. -/
def scannerFrom (reader : LogReader) (start : Lsn) :
    IO Scanner := do
  return { reader, pos := ← IO.mkRef start }

namespace Scanner

/-- One scanned record: its start offset and its decoding. -/
structure Item where
  lsn : Lsn
  decoded : DecodedRecord
  deriving Inhabited

/-- Verifies the scanner's zero-length claim: every byte of
[pos, windowEnd) is zero. Read failures propagate as
`Error.io`, distinct from a clean end. -/
private partial def verifyZeros (reader : LogReader)
    (pos windowEnd : Lsn) : IO (Result Bool) := do
  if pos >= windowEnd then return .ok true
  let n := min 4096 (windowEnd - pos).toNat
  match ← reader.readAt pos n with
  | .error e => return .error e
  | .ok bytes =>
    let allZero := Id.run do
      let mut ok := true
      for i in [0:bytes.size] do
        if bytes[i]! != 0 then ok := false
      return ok
    if !allZero then return .ok false
    verifyZeros reader (pos + n.toUInt64) windowEnd

/-- The next record, or `none` at the end of the valid stream:
the torn tail, segment-tail padding with no following segment,
or the stream end. A read failure is `Error.io`, distinct from
a clean end. -/
partial def next (scanner : Scanner) :
    IO (Result (Option Item)) := do
  let reader := scanner.reader
  let segSize := reader.segmentSize
  let pos ← scanner.pos.get
  if pos >= reader.streamSize then return .ok none
  let segEnd := (pos / segSize + 1) * segSize
  let windowEnd := min reader.streamSize segEnd
  if windowEnd - pos < kLogRecordMinSize.toUInt64 then
    -- Fewer bytes remain in this segment than the smallest
    -- record: segment-tail padding (or a torn tail). Continue
    -- at the next segment, if any.
    if segEnd >= reader.streamSize then return .ok none
    scanner.pos.set segEnd
    return ← next scanner
  -- Peek the record's total-length field.
  match ← reader.readAt pos 4 with
  | .error e => return .error e
  | .ok lengthBytes =>
    let total := loadU32 lengthBytes 0
    if total == 0 then
      -- A zero length field claims the rest of the segment is
      -- padding (03 section 5.2) — verify that claim: every
      -- remaining byte of the segment inside the stream must
      -- be zero. A nonzero byte means the "padding" is really
      -- a hole with data beyond it, which no prefix of the log
      -- may skip over: the valid stream ends here (the torn
      -- tail), exactly like an undecodable record.
      match ← verifyZeros reader pos windowEnd with
      | .error e => return .error e
      | .ok false => return .ok none
      | .ok true =>
        if segEnd >= reader.streamSize then return .ok none
        scanner.pos.set segEnd
        return ← next scanner
    if total.toNat < kLogRecordMinSize ||
        pos + total.toUInt64 > windowEnd then
      -- A length that cannot describe a record inside this
      -- segment: the torn tail. The valid stream ends here.
      return .ok none
    match ← reader.readAt pos total.toNat with
    | .error e => return .error e
    | .ok bytes =>
      match decodeLogRecord bytes with
      | .error _ => return .ok none  -- torn tail (CRC/body)
      | .ok decoded =>
        scanner.pos.set (pos + total.toUInt64)
        return .ok (some { lsn := pos, decoded })

end Scanner

end LogReader

/-- Random access to one record: reads the bytes starting at
`lsn` (at most one segment's worth — a record never crosses a
segment boundary, 03 section 5.2) and decodes the first record
in them. The chain walks of runtime rollback and recovery use
it to follow prev-LSN pointers, and the fast-restart path uses
it to verify the EndCheckpoint the meta page names. An LSN at
or past the stream end, or bytes that do not decode, is
`Error.corrupt`. -/
def readRecordAt (reader : LogReader) (lsn : Lsn) :
    IO (Result LogRecord) := do
  if lsn >= reader.streamSize then
    return .error { error := .corrupt }
  let available := reader.streamSize - lsn
  let want := min available reader.segmentSize
  match ← reader.readAt lsn want.toNat with
  | .error e => return .error e
  | .ok bytes =>
    match decodeLogRecord bytes with
    | .error e => return .error e
    | .ok decoded => return .ok decoded.record

-- ------------------------------------------------------------------
-- The FSM snapshot loader (free_space_map.cpp)
-- ------------------------------------------------------------------

/-- Assembles the chunk set collected by `loadFsmChunks` and
applies the loader's last rule: the assembled coverage must
not exceed the meta page's `pageCount`. -/
private def finishFsmSnapshot (chunks : Array FsmChunkView)
    (pageCount : UInt64) : Option (Array FsmEntry) := do
  let assembled ← assembleFsmSnapshot chunks
  if assembled.size > pageCount.toNat then none
  return assembled

/-- The scan loop of `loadFsmSnapshot`: consecutive
FsmSnapshot records are collected until the set's final chunk
or the first record that is not a chunk (in a well-formed log,
the checkpoint's EndCheckpoint). Any shortfall — a read
failure, the stream ending early, a wire entry whose kind or
state byte is outside the FSM's enums — makes the set
unusable: `none`. -/
private partial def loadFsmChunks (scanner : LogReader.Scanner)
    (pageCount : UInt64) (chunks : Array FsmChunkView) :
    IO (Option (Array FsmEntry)) := do
  match ← scanner.next with
  | .error _ => return none  -- read failure: unusable
  | .ok none => return none  -- stream ended early
  | .ok (some item) =>
    let record := item.decoded.record
    if record.type != .fsmSnapshot then
      return finishFsmSnapshot chunks pageCount
    -- The codec carries kind/state as bytes; a value outside
    -- the FSM's own enums is not a snapshot this build wrote,
    -- and the set is unusable.
    let mut entries : Array FsmEntry := #[]
    for wire in record.fsmEntries do
      match FsmKind.ofByte? wire.kind, FsmState.ofByte? wire.state with
      | some kind, some state =>
        entries := entries.push {
          freeBytes := wire.freeBytes
          garbageBytes := wire.garbageBytes
          kind := kind
          state := state }
      | _, _ => return none
    let chunk : FsmChunkView := {
      chunkIndex := record.chunkIndex
      chunkCount := record.chunkCount
      finalChunk := record.finalChunk
      firstPageId := record.fsmFirstPageId
      entries := entries }
    let chunks := chunks.push chunk
    if chunk.finalChunk then
      return finishFsmSnapshot chunks pageCount
    loadFsmChunks scanner pageCount chunks

/-- Reads back the free-space-map snapshot whose chunk set
starts at `firstChunkLsn` (the meta page's `fsm_snapshot_lsn`)
and validates it against the completeness rule of 03 section
2.6 (`assembleFsmSnapshot`). `none` on ANY shortfall — torn or
truncated chunks, a first record that is not a chunk, a set
that ends early, a coverage beyond `pageCount` — because a
snapshot is an optimisation and every failure of it is a
performance event, never a correctness one: the caller falls
back to the open-time rebuild. C++ `load_fsm_snapshot`
(`src/storage/free_space_map.cpp`); it lands in this module
because it is a driver over the log scanner — see PORTING.md. -/
def loadFsmSnapshot (reader : LogReader) (firstChunkLsn : Lsn)
    (pageCount : UInt64) : IO (Option (Array FsmEntry)) := do
  if firstChunkLsn == 0 then return none
  let scanner ← reader.scannerFrom firstChunkLsn
  loadFsmChunks scanner pageCount #[]

end JomoDB
