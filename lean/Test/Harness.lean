/-
Counted-check test harness for the `jomodb-test` executable.

The C++ test programs use a `CHECK(cond)` macro that counts checks
and failures and prints one FAIL line per failure; this harness is
the same discipline: suites call `check`, and `Test.Main` prints the
final "N checks, M failures" line and exits nonzero on any failure.

The shared scratch helpers mirror `tests/test_cleanup.hpp`: one
scratch directory under `.lake/` (never /tmp — a small tmpfs on
this machine), fixed per-suite file names (suites clean up before
use, exactly as the C++ suites unlink their scratch paths first),
and `removeDbFiles`, the one place that knows the full set of
files a database consists of.
-/
import JomoDB.Api
import JomoDB.File

namespace Test

/-- Errors print by their enumerator name in check messages
(the C++ `to_string(Error)`), for `checkEq` and interpolations. -/
instance : ToString JomoDB.Error := ⟨JomoDB.errorName⟩

/-- Shared counters for one test run. -/
structure Harness where
  checks : IO.Ref Nat
  failures : IO.Ref Nat

def Harness.new : IO Harness :=
  return { checks := ← IO.mkRef 0, failures := ← IO.mkRef 0 }

/-- Record one check; on failure print a FAIL line (counted). -/
def check (h : Harness) (cond : Bool) (msg : String) : IO Unit := do
  h.checks.modify (· + 1)
  if !cond then
    h.failures.modify (· + 1)
    IO.eprintln s!"FAIL: {msg}"

/-- Record one equality check with the values shown on failure. -/
def checkEq [BEq α] [ToString α] (h : Harness) (actual expected : α)
    (msg : String) : IO Unit := do
  h.checks.modify (· + 1)
  if !(actual == expected) then
    h.failures.modify (· + 1)
    IO.eprintln s!"FAIL: {msg}: got {actual}, want {expected}"

/-- Assert that a fallible operation failed with a specific error. -/
def checkErr [Repr α] (h : Harness)
    (r : Except JomoDB.ErrorState α) (e : JomoDB.Error) (msg : String) :
    IO Unit := do
  h.checks.modify (· + 1)
  match r with
  | .error es =>
    if es.error != e then
      h.failures.modify (· + 1)
      IO.eprintln s!"FAIL: {msg}: got error {es.error}, want {e}"
  | .ok v =>
    h.failures.modify (· + 1)
    IO.eprintln s!"FAIL: {msg}: got ok {repr v}, want error {e}"

/-- Byte-array equality check (keys/values in failure messages are
shown by size to keep output readable). -/
def checkBytes (h : Harness) (actual expected : ByteArray)
    (msg : String) : IO Unit := do
  h.checks.modify (· + 1)
  if actual != expected then
    h.failures.modify (· + 1)
    IO.eprintln
      s!"FAIL: {msg}: byte arrays differ (sizes {actual.size} vs {expected.size})"

/-- UTF-8 bytes of a string literal, as the C++ tests' `bytes_of`. -/
def bytesOf (s : String) : ByteArray := s.toByteArray

/-- A byte array of `n` copies of byte `b`. -/
def filled (n : Nat) (b : UInt8) : ByteArray := ⟨Array.replicate n b⟩

/-- The string view of a byte array (test diagnostics / ASCII keys). -/
def stringOf (b : ByteArray) : String := String.fromUTF8! b

/-- Substring search (the C++ tests' `std::string::find` /
`message.find(needle)`), via `splitOn`: the needle occurs iff the
split has more than one part. Needles here are never empty. -/
def strContains (s needle : String) : Bool :=
  (s.splitOn needle).length > 1

-- ------------------------------------------------------------------
-- Scratch files (tests/test_cleanup.hpp)
-- ------------------------------------------------------------------

/-- The one scratch directory for every suite. -/
def scratchDir : String :=
  "/home/hatch/workspace/JomoDB_Zeta/lean/.lake/test-scratch"

/-- Removes a file, ignoring every failure (the C++ `::unlink`). -/
def removeQuiet (p : String) : IO Unit := do
  try IO.FS.removeFile p catch _ => pure ()

/-- The scratch path for one scenario file of one suite. Names are
fixed per (suite, name); scenarios remove leftovers before use,
as the C++ suites do. -/
def scratchPath (suite name : String) : IO String := do
  IO.FS.createDirAll scratchDir
  return s!"{scratchDir}/{suite}-{name}"

/-- Whether a path exists (the C++ suites' `std::filesystem::exists`). -/
def pathExists (p : String) : IO Bool :=
  (System.FilePath.mk p).pathExists

/-- The size of the file at `p`, or 0 when it does not exist or
cannot be stat'ed (the C++ suites' error-code `file_size`). -/
def fileSizeOrZero (p : String) : IO UInt64 := do
  match ← JomoDB.File.open p JomoDB.oRdOnly with
  | .error _ => return 0
  | .ok f =>
    let size ← f.size
    f.close
    match size with
    | .ok n => return n
    | .error _ => return 0

/-- Removes the database file at `base`, a legacy single-file WAL
if one is present, every WAL segment file (`base + ".wal."` + ten
digits, design-mvcc/03 section 5), a rebuild scratch file, and
every spill file (`base + ".spill."` + txid) — the port of
`jomodb_test::remove_db_files`. Suites share scratch names across
scenarios, so a leftover segment from one scenario would silently
become the next scenario's log; this helper is the one place that
knows the full set of files a database consists of. -/
def removeDbFiles (base : String) : IO Unit := do
  removeQuiet base
  removeQuiet (base ++ ".wal")
  removeQuiet (base ++ ".rebuild")
  let path := System.FilePath.mk base
  let fileName := path.fileName.getD ""
  let dir : String := match path.parent with
    | some p => if p.toString.isEmpty then "." else p.toString
    | none => "."
  let entries ← try System.FilePath.readDir ⟨dir⟩ catch _ => pure #[]
  let walPrefix := fileName ++ ".wal."
  let spillPrefix := fileName ++ ".spill."
  for e in entries do
    let name := e.fileName
    if (name.length == walPrefix.length + 10 &&
        name.startsWith walPrefix) || name.startsWith spillPrefix then
      removeQuiet (dir ++ "/" ++ name)

/-- MT19937-64, bit-exact with C++ `std::mt19937_64` (the batch-5 fuzz
    suites drive their campaigns from pinned seeds, so the exact draw
    sequence matters there, unlike the earlier batches). The state is the
    312-word block plus the index of the next word to temper; seeding fills
    the block with the standard recurrence and sets the index past the end
    so the first draw twists, exactly like the C++ engine. The twist runs
    in place in index order, which reproduces the reference generator's
    use of already-twisted words at the wraparound, as in MT19937ar. -/
structure Mt19937 where
  state : Array UInt64
  index : Nat

namespace Mt19937

/-- The engine seeded as `std::mt19937_64(seed)`. -/
def seed (s : UInt64) : Mt19937 := Id.run do
  let mut st := Array.replicate 312 0
  st := st.set! 0 s
  for i in [1:312] do
    let prev := st[i - 1]!
    st := st.set! i ((6364136223846793005 : UInt64) * (prev ^^^ (prev >>> 62)) + i.toUInt64)
  return ⟨st, 312⟩

private def twist (g : Mt19937) : Mt19937 := Id.run do
  let mut st := g.state
  for i in [0:312] do
    let x := (st[i]! &&& 0xFFFFFFFF80000000) ||| (st[(i + 1) % 312]! &&& 0x7FFFFFFF)
    let mut xa := x >>> 1
    if x &&& 1 != 0 then
      xa := xa ^^^ 0xB5026F5AA96619E9
    st := st.set! i (st[(i + 156) % 312]! ^^^ xa)
  return ⟨st, 0⟩

/-- One draw: the tempered word and the advanced engine. -/
def next (g : Mt19937) : UInt64 × Mt19937 :=
  let g := if g.index >= 312 then twist g else g
  let y0 := g.state[g.index]!
  let y1 := y0 ^^^ ((y0 >>> 29) &&& 0x5555555555555555)
  let y2 := y1 ^^^ ((y1 <<< 17) &&& 0x71D67FFFEDA60000)
  let y3 := y2 ^^^ ((y2 <<< 37) &&& 0xFFF7EEE000000000)
  let y4 := y3 ^^^ (y3 >>> 43)
  (y4, ⟨g.state, g.index + 1⟩)

end Mt19937

/-- An MT19937-64 engine behind a reference, for imperative fuzz drivers. -/
abbrev MtRng := IO.Ref Mt19937

namespace MtRng

def new (s : UInt64) : IO MtRng := IO.mkRef (Mt19937.seed s)

def next (r : MtRng) : IO UInt64 := r.modifyGet Mt19937.next

/-- `rng() % n`, the C++ fuzz drivers' bounded draw (n > 0). -/
def below (r : MtRng) (n : UInt64) : IO UInt64 := return (← r.next) % n

end MtRng

/-- Removes a scratch directory and the plain files directly
inside it (the log suite's per-scenario directories; the C++
`std::filesystem::remove_all`). -/
def removeDirAll (dir : String) : IO Unit := do
  let entries ← try System.FilePath.readDir ⟨dir⟩ catch _ => pure #[]
  for e in entries do
    removeQuiet e.path.toString
  try IO.FS.removeDir (System.FilePath.mk dir) catch _ => pure ()

end Test
