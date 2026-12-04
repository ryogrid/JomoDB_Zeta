/-
Spill — port of `src/tx/memory_budget.hpp` and
`src/tx/spill_file.hpp` / `src/tx/spill_file.cpp`
(design-mvcc/07-memory-limit-and-spill.md): the shared memory
budget every transaction's staged bytes are charged against,
and the per-transaction spill files that hold the payloads the
budget steers out of memory.

The boundary is the C++'s: `TxState` holds the per-transaction
data — the staged entries and their `MemoryCharge` carriers
(the handle's data: byte count plus whether a budget stands
behind it) — and this module owns the counter effects behind
those carriers and the spill file's operations on the
`SpillFile` state. The staging decisions themselves (what
spills, what is charged where) are tx.cpp's and land in
`JomoDB/Tx.lean` with the rest of that file.

Lean notes (see PORTING.md): the C++ `MemoryCharge` is an RAII
handle whose destructor discharges it; Lean has no destructor,
so discharge is the explicit `MemoryBudget.discharge` the
owning site calls — the same explicit-close convention as
`File`. The budget itself is an `IO.Ref` total behind a
`Std.BaseMutex`, the port's rendering of the C++ class's mutex
and counter (the BufferPool / LogManager pattern). The spill
operations thread the `SpillFile` state by value: an append
returns the state with its append point advanced, where the
C++ mutates the object in place.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.TextLog
import JomoDB.TxState

namespace JomoDB

-- ------------------------------------------------------------------
-- Memory budget (src/tx/memory_budget.hpp; 07 section 3)
-- ------------------------------------------------------------------

/-- The single counter every transaction's staged bytes are
charged against (07 section 3). One per database, owned by
DbInner, which outlives every charge. The configured limit is
a SOFT steering threshold: it decides where staged bytes live
(memory or the spill file), never whether work proceeds —
charging never blocks, never fails an operation, and no
transaction is ever aborted for memory alone (07 section 3.3).
A limit of 0 disables the mechanism: nothing spills and
staging behaves as the pre-enhancement library did, though
the counter still tracks the total so tests and operators can
see what transactions hold. -/
structure MemoryBudget where
  /-- The configured soft limit (0 = disabled, 07 section 9.1). -/
  limit : UInt64
  mutex : Std.BaseMutex
  /-- The current charged total: the sum over all live
  transactions of their staged payloads, retained keys,
  bookkeeping and transient operation copies (07 section 2). -/
  total : IO.Ref UInt64

namespace MemoryBudget

/-- Creates a budget with the configured limit (DbInner passes
`Config.memory_transaction_limit_bytes`, 256 MiB by default). -/
def new (limit : UInt64) : IO MemoryBudget := do
  return { limit, mutex := ← Std.BaseMutex.new, total := ← IO.mkRef 0 }

/-- Whether the mechanism is enabled (a nonzero limit). -/
def enabled (b : MemoryBudget) : Bool := b.limit > 0

/-- Runs `k` under the budget mutex (the C++ `std::lock_guard`
scopes). -/
private def withLock (b : MemoryBudget) (k : IO α) : IO α := do
  b.mutex.lock
  try k finally b.mutex.unlock

/-- The current charged total. Test-visible (the C++ suites
assert the soft-limit behaviour against it through DbInner's
accessor). -/
def chargedBytes (b : MemoryBudget) : IO UInt64 :=
  b.withLock b.total.get

/-- `charge(n)`: always succeeds (07 section 3.2). Used for
bookkeeping and for payloads below the spill granularity,
which are memory-resident by rule. The returned carrier is
the C++ RAII handle's data; discharging it is
`MemoryBudget.discharge` at the owning site. -/
def charge (b : MemoryBudget) (bytes : UInt64) : IO MemoryCharge :=
  b.withLock do
    b.total.modify (· + bytes)
    return { bytes, engaged := true }

/-- `try_charge(n)`: succeeds only if the budget admits the
bytes (total + n <= limit, or the limit is disabled). Used for
spill candidates, whose caller spills instead when it fails
(07 sections 3.2 and 5.2). Never blocks. -/
def tryCharge (b : MemoryBudget) (bytes : UInt64) :
    IO (Option MemoryCharge) :=
  b.withLock do
    let total ← b.total.get
    if b.limit > 0 && bytes > b.limit - min total b.limit then
      return Option.none
    b.total.set (total + bytes)
    return Option.some { bytes, engaged := true }

/-- Discharges a charge (the C++ `MemoryCharge::reset()`, and
what its destructor runs): an engaged handle with a positive
count releases its bytes against the total — clamped at zero,
as in the C++, where the clamp only guards against a
bookkeeping bug turning the counter into a wrapped-around
fiction — and the returned carrier is the discharged handle
(no budget, no bytes). Discharging an already-discharged
handle is a no-op. -/
def discharge (b : MemoryBudget) (c : MemoryCharge) :
    IO MemoryCharge := do
  if c.active then
    b.withLock do
      let total ← b.total.get
      b.total.set (if c.bytes <= total then total - c.bytes else 0)
  return MemoryCharge.discharged

end MemoryBudget

-- ------------------------------------------------------------------
-- Spill file (src/tx/spill_file.hpp/.cpp; 07 section 6)
-- ------------------------------------------------------------------

/-- The spill granularity of 07 section 5.1: a payload (a Put's
value, or a key that must be retained) of this many bytes or
more is a spill candidate; below it, payloads are always
memory-resident. A named implementation constant, not a
configuration key (07 OD-1). -/
def kSpillGranularityBytes : UInt64 := 1048576  -- 1 MiB

/-- The file header's size: magic + owner ID + reserved. -/
private def kSpillHeaderSize : UInt64 := 24

/-- A record header's size: key length + value length + kind. -/
private def kRecordHeaderSize : UInt64 := 17

/-- The bounded chunk every streaming read/compare runs
through: spill payloads are compared and consumed a chunk at
a time, never assembled whole (07 sections 7.2 and 7.3). -/
private def kChunkSize : Nat := 8192

/-- The file's self-describing magic (07 section 6.3). -/
private def kSpillMagic : ByteArray := "JSPILL01".toByteArray

/-- `Error.io` with an empty `os_error` (the C++ spill code's
`io_fail()`): the failures the spill layer manufactures itself
— a bounds violation or a record header that does not match
its reference. Reported as an I/O failure of the operation,
never as database corruption: the spill file is not database
state (07 section 6.3). -/
private def ioFail : ErrorState := { error := .io, os_error := none }

/-- The errno behind a core-IO filesystem failure, where the
runtime exposes one (the LogManager helper of the same name). -/
private def ioErrorErrno (e : IO.Error) : Option Int :=
  match e with
  | .otherError code _ => some (Int.ofNat code.toNat)
  | _ => none

/-- The spill file's name for one transaction (07 section
6.1): `filepath + ".spill." + <txid>`, next to the DB file. -/
def spillFilePath (dbPath : String) (tx : TxId) : String :=
  dbPath ++ ".spill." ++ toString tx

namespace SpillFile

/-- Creates (or truncates) the spill file for `tx` next to the
database at `dbPath` and writes its self-describing header
(07 section 6.3): the JSPILL01 magic, the owning transaction's
ID, and reserved zero bytes. Transaction IDs are never reused
across opens, so a leftover file's name can never collide with
a later open's transaction. Deliberately no sync (07 section
6.2): the file is staging inside one open's lifetime, and
recovery never reads it. -/
def create (dbPath : String) (tx : TxId) : IO (Result SpillFile) := do
  let path := spillFilePath dbPath tx
  match ← File.open path (oRdWr + oCreat + oTrunc) with
  | .error e => return .error e
  | .ok file =>
    let mut header := ByteArray.mk (Array.replicate 24 (0 : UInt8))
    for i in [0:8] do
      header := header.set! i kSpillMagic[i]!
    header := storeU64 header 8 tx
    header := storeU64 header 16 0
    match ← file.writeAt 0 header with
    | .error e => return .error e
    | .ok () =>
      return .ok { file, path, owner := tx,
                   endOffset := kSpillHeaderSize }

/-- The shared tail of the two appends: writes one record —
its 17-byte header (key length, value length, kind) followed
by the key bytes and, for a Put payload, the value bytes — at
the tracked end offset. The file is append-only within the
transaction: records are written at the end offset and never
modified (07 section 6.1). The caller's arrays are written
straight through — staging never assembles a second copy. -/
private def appendRecord (sf : SpillFile) (kind : UInt8)
    (key value : ByteArray) :
    IO (Result (SpillFile × SpillReference)) := do
  let ref : SpillReference := {
    offset := sf.endOffset
    keyLength := key.size.toUInt64
    valueLength := if kind == kSpillPutPayload then value.size.toUInt64 else 0
    kind }
  let mut header := ByteArray.mk (Array.replicate 17 (0 : UInt8))
  header := storeU64 header 0 ref.keyLength
  header := storeU64 header 8 ref.valueLength
  header := header.set! 16 kind
  let mut pos := sf.endOffset
  match ← sf.file.writeAt pos header with
  | .error e => return .error e
  | .ok () => pos := pos + kRecordHeaderSize
  if !key.isEmpty then
    match ← sf.file.writeAt pos key with
    | .error e => return .error e
    | .ok () => pos := pos + key.size.toUInt64
  if kind == kSpillPutPayload && !value.isEmpty then
    match ← sf.file.writeAt pos value with
    | .error e => return .error e
    | .ok () => pos := pos + value.size.toUInt64
  return .ok ({ sf with endOffset := pos }, ref)

/-- Appends one spill record holding `key` and `value` (a Put
payload: key bytes followed by value bytes), and returns its
reference. -/
def appendPut (sf : SpillFile) (key value : ByteArray) :
    IO (Result (SpillFile × SpillReference)) :=
  appendRecord sf kSpillPutPayload key value

/-- Appends a key-only record (a Delete's spilled key, or the
spilled key of a Put whose value is memory-staged). -/
def appendKeyOnly (sf : SpillFile) (key : ByteArray) :
    IO (Result (SpillFile × SpillReference)) :=
  appendRecord sf kSpillKeyOnly key ByteArray.empty

/-- Validates the record header at `ref.offset` against the
reference's duplicated fields (07 section 6.3): the reference
must describe the record it lands on, or the file was damaged
under us — an I/O failure of the operation, never database
corruption. -/
private def checkRecordHeader (sf : SpillFile) (ref : SpillReference) :
    IO (Result Unit) := do
  match ← sf.file.readAt ref.offset kRecordHeaderSize.toNat with
  | .error e => return .error e
  | .ok header =>
    if loadU64 header 0 != ref.keyLength ||
        loadU64 header 8 != ref.valueLength ||
        header[16]! != ref.kind then
      return .error ioFail
    return .ok ()

/-- Positioned partial read of a record's key: `count` bytes
starting at `offset` within the key. The streaming primitive
the commit path's chunk loop and the key comparisons run on.
A read running past the key is `ioFail`, as in the C++. -/
def readKeyAt (sf : SpillFile) (ref : SpillReference)
    (offset : UInt64) (count : Nat) : IO (Result ByteArray) := do
  if offset + count.toUInt64 > ref.keyLength then
    return .error ioFail
  sf.file.readAt (ref.offset + kRecordHeaderSize + offset) count

/-- Positioned partial read of a record's value: `count` bytes
starting at `offset` within the value. A key-only record has
no value to read, and a read running past the value is
`ioFail`, as in the C++. -/
def readValueAt (sf : SpillFile) (ref : SpillReference)
    (offset : UInt64) (count : Nat) : IO (Result ByteArray) := do
  if ref.kind != kSpillPutPayload ||
      offset + count.toUInt64 > ref.valueLength then
    return .error ioFail
  sf.file.readAt
    (ref.offset + kRecordHeaderSize + ref.keyLength + offset) count

/-- Reads back a record's key, whole. Used by the overlay (07
section 7.2) and by commit-time application of keys. -/
def readKey (sf : SpillFile) (ref : SpillReference) :
    IO (Result ByteArray) := do
  match ← checkRecordHeader sf ref with
  | .error e => return .error e
  | .ok () =>
    if ref.keyLength == 0 then return .ok ByteArray.empty
    readKeyAt sf ref 0 ref.keyLength.toNat

/-- Reads back a record's value, whole. Used by the overlay;
values on the commit path are streamed through `readValueAt`
instead, so a huge value is never assembled whole there (07
section 7.3). -/
def readValue (sf : SpillFile) (ref : SpillReference) :
    IO (Result ByteArray) := do
  match ← checkRecordHeader sf ref with
  | .error e => return .error e
  | .ok () =>
    if ref.valueLength == 0 then return .ok ByteArray.empty
    readValueAt sf ref 0 ref.valueLength.toNat

/-- Lexicographic comparison of a record's key against an
in-memory key, in bounded chunks: the first differing byte
decides (as unsigned bytes), then the shorter key sorts
first. Neither key is materialised whole beyond the caller's
own copy (07 section 7.2). -/
def keyCompare (sf : SpillFile) (ref : SpillReference)
    (target : ByteArray) : IO (Result Int) := do
  match ← checkRecordHeader sf ref with
  | .error e => return .error e
  | .ok () =>
    let shared := min ref.keyLength target.size.toUInt64
    let mut done : UInt64 := 0
    let mut result : Option Int := Option.none
    while done < shared && result.isNone do
      let chunk := min kChunkSize (shared - done).toNat
      match ← readKeyAt sf ref done chunk with
      | .error e => return .error e
      | .ok buf =>
        for i in [0:chunk] do
          let a := buf[i]!
          let b := target[(done.toNat + i)]!
          if a != b then
            result := Option.some (if a < b then -1 else 1)
            break
        done := done + chunk.toUInt64
    match result with
    | Option.some r => return .ok r
    | Option.none =>
      if ref.keyLength == target.size.toUInt64 then return .ok 0
      return .ok (if ref.keyLength < target.size.toUInt64 then -1 else 1)

/-- Whether a record's key equals an in-memory key, compared
in bounded chunks. -/
def keyEquals (sf : SpillFile) (ref : SpillReference)
    (target : ByteArray) : IO (Result Bool) := do
  match ← keyCompare sf ref target with
  | .error e => return .error e
  | .ok cmp => return .ok (cmp == 0)

/-- Whether two records' keys are equal, compared in bounded
chunks without materialising either (07 section 7.2's overlay
resolves spilled keys by these). A length mismatch is `false`
before either header is checked, as in the C++. -/
def keysEqual (sf : SpillFile) (a b : SpillReference) :
    IO (Result Bool) := do
  if a.keyLength != b.keyLength then return .ok false
  match ← checkRecordHeader sf a with
  | .error e => return .error e
  | .ok () =>
  match ← checkRecordHeader sf b with
  | .error e => return .error e
  | .ok () =>
    let mut done : UInt64 := 0
    let mut equal := true
    while done < a.keyLength && equal do
      let chunk := min kChunkSize (a.keyLength - done).toNat
      match ← readKeyAt sf a done chunk with
      | .error e => return .error e
      | .ok bufA =>
      match ← readKeyAt sf b done chunk with
      | .error e => return .error e
      | .ok bufB =>
        if bufA != bufB then equal := false
        done := done + chunk.toUInt64
    return .ok equal

/-- Closes the file and unlinks it (the terminal-transition
step of 07 sections 6.1 and 8). Idempotent in effect: a file
already gone is success. -/
def unlinkAndClose (sf : SpillFile) : IO (Result Unit) := do
  sf.file.close
  try
    IO.FS.removeFile sf.path
    return .ok ()
  catch e =>
    -- The C++ accepts ENOENT and reports any other unlink
    -- failure as `Error.io` with the errno; a file that is
    -- gone now is the ENOENT case, whichever step removed it.
    if ← System.FilePath.pathExists sf.path then
      return .error { error := .io, os_error := ioErrorErrno e }
    return .ok ()

end SpillFile

-- ------------------------------------------------------------------
-- Open-time cleanup (src/tx/spill_file.cpp; 07 section 8)
-- ------------------------------------------------------------------

/-- Whether a directory entry's name matches the spill pattern
for the database whose file name is `dbFilename`:
`"<db filename>.spill.<anything>"`. -/
private def spillNameMatches (name dbFilename : String) : Bool :=
  let pfx := dbFilename ++ ".spill."
  name.toByteArray.size > pfx.toByteArray.size &&
    name.startsWith pfx

/-- The directory holding the database file and the file's own
name: the two halves the cleanup scan works with (an empty
parent is the current directory, as in the C++). -/
private def spillDirAndName (dbPath : String) : String × String :=
  let db := System.FilePath.mk dbPath
  let dir := match db.parent with
    | Option.some p => if p.toString.isEmpty then "." else p.toString
    | Option.none => "."
  (dir, db.fileName.getD "")

/-- The header check of 07 section 8: the candidate at `path`
is one of this library's spill files when it is a regular file
of at least header size whose magic matches, whose recorded
owner ID is plausible (nonzero — transaction IDs start at 1
and are never reused), and whose reserved field is zero, as
the writer leaves it. Anything else is not ours to delete. -/
private def spillHeaderValid (path : String) : IO Bool := do
  let regular ← try
      let md ← System.FilePath.metadata path
      pure (md.type == .file)
    catch _ => pure false
  if !regular then return false
  match ← File.open path oRdOnly with
  | .error _ => return false
  | .ok file =>
    let read ← file.readAt 0 kSpillHeaderSize.toNat
    file.close
    match read with
    | .error _ => return false
    | .ok header =>
      return header.size.toUInt64 == kSpillHeaderSize &&
        header.extract 0 8 == kSpillMagic &&
        loadU64 header 8 != 0 &&
        loadU64 header 16 == 0

/-- Open-time cleanup (07 section 8): scans the DB file's
directory for `filepath + ".spill.*"` and unlinks every match
whose header checks out — at this moment no transaction of
this open exists, so every header-valid match is a previous
crashed open's leftover, garbage by construction. A candidate
that fails the check is LEFT ALONE (the name pattern alone
does not prove this library wrote the file) and its presence
is noted in the text log, when one is configured. Best-effort:
a cleanup problem never fails the open it precedes. -/
def cleanupSpillFiles (dbPath : String) (log : Option TextLog) :
    IO Unit := do
  let (dir, filename) := spillDirAndName dbPath
  let entries ← try
      System.FilePath.readDir dir
    catch _ => return ()
  for entry in entries do
    if spillNameMatches entry.fileName filename then
      let full := entry.path.toString
      if ← spillHeaderValid full then
        try IO.FS.removeFile full catch _ => pure ()
      else
        match log with
        | Option.some l =>
          l.warn "db" ("left spill-like file " ++ full ++
            " in place (header check failed)")
        | Option.none => pure ()

/-- True when any spill-pattern file exists next to the
database (valid header or not): shutdown's defensive check of
07 section 8 — after every live transaction has been rolled
back, a remaining spill file is a bug to log and unlink
defensively, not a state. -/
def anySpillFilePresent (dbPath : String) : IO Bool := do
  let (dir, filename) := spillDirAndName dbPath
  let entries ← try
      System.FilePath.readDir dir
    catch _ => return false
  for entry in entries do
    if spillNameMatches entry.fileName filename then return true
  return false

end JomoDB
