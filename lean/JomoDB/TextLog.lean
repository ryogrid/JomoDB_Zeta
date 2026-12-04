/-
Text log — port of `src/common/text_log.hpp` / `src/common/text_log.cpp`.

The human-readable operations log (design-mvcc/00-overview.md
section 5): database open/shutdown, recovery summaries, checkpoint
and vacuum run summaries, deadlock victims, scheduler backoff
events. This is NOT the WAL: it plays no part in durability or
recovery, and nothing ever reads it back. It is disabled by
default: with no file configured the logger is a no-op and the
library produces no output at all.

Line format (one event per line, fields separated by single
spaces):

    2026-12-03T08:38:43.311 INFO  [checkpoint] done pages_written=41 duration_ms=107

- Timestamp: local time, ISO 8601 shape with millisecond
  precision (YYYY-MM-DDTHH:MM:SS.mmm), no timezone suffix.
- Level: ERROR / WARN / INFO / DEBUG, padded to five characters.
  Lines below the configured minimum level are not written.
- Component tag in brackets, a plain string parameter.
- Message: free text written for a human; measurements are
  appended by the caller as `key=value` pairs.

Failure rule (section 5.2): logging must never take the database
down. No operation here reports an error to its caller: if the
file cannot be opened, a write fails, or a rotation fails, the
problem is reported once on stderr and the logger degrades to
writing to stderr (or drops lines) instead of failing.
-/

import Std.Sync.Mutex
import Std.Time
import JomoDB.Config

namespace JomoDB

/-- Severity of a text log line (C++ `TextLogLevel`). The values
are ordered: a line is written when its level is at most the
configured minimum level (so `error` is always written, `debug`
only at the most verbose setting). -/
inductive TextLogLevel where
  | error
  | warn
  | info
  | debug
deriving DecidableEq, Repr, Inhabited

namespace TextLogLevel

/-- The C++ enumerator value (kError = 0 … kDebug = 3); the level
filter compares these. -/
def toNat : TextLogLevel → Nat
  | .error => 0
  | .warn => 1
  | .info => 2
  | .debug => 3

end TextLogLevel

/-- The unpadded level name used in the line format ("ERROR", …;
C++ `text_log_level_name`). -/
def textLogLevelName : TextLogLevel → String
  | .error => "ERROR"
  | .warn => "WARN"
  | .info => "INFO"
  | .debug => "DEBUG"

/-- Parses a configuration value for the log.level key: "error",
"warn", "info", or "debug" (C++ `parse_text_log_level`). Returns
`none` for anything else (the config parser turns that into a
startup error). -/
def parseTextLogLevel (name : String) : Option TextLogLevel :=
  if name == "error" then some .error
  else if name == "warn" then some .warn
  else if name == "info" then some .info
  else if name == "debug" then some .debug
  else none

/-- Plain settings for the text log (C++ `TextLogSettings`),
mirroring the log.* keys of section 4.4. The members carry the
same defaults as the shipped configuration file, so a
default-constructed settings struct is the default configuration.
This struct is deliberately not the `Config` type: the caller
copies the values it parsed into here (see `fromConfig`), which
keeps this component free of dependencies. -/
structure TextLogSettings where
  /-- log.file: path of the text log. Empty (the default) disables
  the text log entirely. Relative paths are relative to the
  working directory. -/
  file : String := ""
  /-- log.level: minimum level written. -/
  min_level : TextLogLevel := .info
  /-- log.max_file_bytes: rotate the text log before it grows past
  this size. -/
  max_file_bytes : UInt64 := 16 * 1024 * 1024
  /-- log.max_files: total number of files kept, counting the live
  file: the live file plus generations file.1 .. file.(n-1). -/
  max_files : Int := 5
  /-- log.stderr: also mirror every written line to stderr
  (a development convenience). -/
  mirror_stderr : Bool := false
deriving DecidableEq, Repr, Inhabited

namespace TextLogSettings

/-- Copies the log.* keys of a `Config` into the logger's plain
settings (the wiring the C++ does in DbInner): the level name is
parsed with `info` as the fallback (the config parser already
validated it), and the generation count is clamped into the
`Int` range — [1, 2^31 - 1] — rather than narrowed silently. -/
def fromConfig (config : Config) : TextLogSettings where
  file := config.log_file
  min_level := (parseTextLogLevel config.log_level).getD .info
  max_file_bytes := config.log_max_file_bytes
  max_files := Int.ofNat (min (max config.log_max_files.toNat 1) 2147483647)
  mirror_stderr := config.log_stderr

end TextLogSettings

/-- The logger's mutable state; every field is guarded by the
logger's mutex, exactly as in the C++ (one mutex serializes
composition, rotation, and the write itself, so a line is a
single write and lines from concurrent threads never interleave,
section 5.2). -/
private structure TextLogState where
  /-- The live file, or `none` when the file could not be opened
  (degraded mode: lines go to stderr instead) or after `close`. -/
  stream : Option IO.FS.Handle := none
  /-- Bytes currently in the live file, including the size adopted
  at open. The rotation decision compares this plus the next
  line's size against `max_file_bytes`. -/
  current_size : UInt64 := 0
  /-- True once the file sink has failed (open, write, or rotation
  failure): lines go to stderr and no further file operations are
  attempted. Set at most once, so a broken log target produces one
  stderr report, not one per line. -/
  file_broken : Bool := false
  /-- True after `close`: logging is a no-op. (The C++ has no such
  flag because the object is gone after its destructor runs; see
  PORTING.md.) -/
  closed : Bool := false

/-- The text logger (C++ class `TextLog`): an immutable settings
record plus the mutex-guarded state. Construction is `TextLog.open`;
destruction is `TextLog.close`. -/
structure TextLog where
  settings : TextLogSettings
  /-- Set from `settings.file` at construction: the cheap early-out
  that makes the disabled logger a true no-op (no locking, no
  composing) on every call. -/
  file_configured : Bool
  state : Std.Mutex TextLogState

namespace TextLog

-- ------------------------------------------------------------------
-- Small helpers
-- ------------------------------------------------------------------

/-- Writes bytes to stderr and flushes, ignoring any failure:
stderr reports are themselves best-effort (the C++ `fprintf` /
`fwrite` results there are likewise unchecked). -/
private def writeStderr (bytes : ByteArray) : IO Unit := do
  try
    let stderr ← IO.getStderr
    stderr.write bytes
    stderr.flush
  catch _ =>
    pure ()

/-- The size of the file at `path`, or 0 when it does not exist
(or cannot be stat'ed — rotation accounting then starts from 0,
which only ever rotates earlier than strictly needed). -/
private def fileSizeOrZero (path : String) : IO UInt64 := do
  try
    let md ← System.FilePath.metadata ⟨path⟩
    return md.byteSize
  catch _ =>
    return 0

/-- Opens `path` for appending (creating it if needed), or `none`
on failure. -/
private def tryOpenAppend (path : String) : IO (Option IO.FS.Handle) := do
  try
    let h ← IO.FS.Handle.mk ⟨path⟩ .append
    return some h
  catch _ =>
    return none

/-- Left-pads `s` with `c` to at least `width` characters (the
`%0Nd` shapes of the timestamp format). -/
private def padLeft (s : String) (width : Nat) (c : Char) : String :=
  if s.length >= width then s
  else String.ofList (List.replicate (width - s.length) c) ++ s

/-- Formats the current local time with millisecond precision:
YYYY-MM-DDTHH:MM:SS.mmm (section 5.1; no timezone suffix — the
file is read on the machine that wrote it). The C++ splits one
millisecond count into seconds and milliseconds so the two parts
always describe the same instant; `Std.Time.PlainDateTime.now`
gives the same guarantee by construction. -/
private def formatTimestamp (now : Std.Time.PlainDateTime) : String :=
  let year := padLeft (toString now.year.toInt) 4 '0'
  let month := padLeft (toString now.month.toNat) 2 '0'
  let day := padLeft (toString now.day.toNat) 2 '0'
  let hour := padLeft (toString now.hour.toNat) 2 '0'
  let minute := padLeft (toString now.minute.toNat) 2 '0'
  let second := padLeft (toString now.second.toNat) 2 '0'
  let millis := padLeft (toString now.millisecond.toNat) 3 '0'
  s!"{year}-{month}-{day}T{hour}:{minute}:{second}.{millis}"

/-- Composes one whole line in memory; it is then written with a
single write under the mutex, so lines from concurrent threads
never interleave. The level is padded to five characters ("INFO "
plus the separating space reads as two spaces before the bracket,
as in the design's examples). -/
private def composeLine (timestamp : String) (level : TextLogLevel)
    (component message : String) : String :=
  let name := textLogLevelName level
  timestamp ++ " " ++ name
    ++ String.ofList (List.replicate (5 - name.length) ' ')
    ++ " [" ++ component ++ "] " ++ message ++ "\n"

/-- The path of rotated generation `n` (the live file is n = 0):
file.1, file.2, … -/
private def generationPath (settings : TextLogSettings) (n : Int) :
    String :=
  settings.file ++ "." ++ toString n

-- ------------------------------------------------------------------
-- Rotation (C++ rotate_locked and its filesystem steps)
-- ------------------------------------------------------------------

/-- One `std::filesystem::remove(path, ec)` step: removing a file
that does not exist is not an error; a failed removal of an
existing file is reported as `some (step, error)`. -/
private def tryRemove (path step : String) :
    IO (Option (String × String)) := do
  if !(← System.FilePath.pathExists ⟨path⟩) then
    return none
  try
    IO.FS.removeFile ⟨path⟩
    return none
  catch e =>
    return some (step, toString e)

/-- One `std::filesystem::rename(old, new, ec)` step. -/
private def tryRename (oldPath newPath step : String) :
    IO (Option (String × String)) := do
  try
    IO.FS.rename ⟨oldPath⟩ ⟨newPath⟩
    return none
  catch e =>
    return some (step, toString e)

/-- Shifts generations n, n-1, …, 1 up by one (generation n becomes
n+1), stopping at the first failure, as the C++ loop does.
Renames of generations that do not exist yet (a young log) are
expected and not errors. -/
private partial def shiftGenerations (settings : TextLogSettings) :
    Int → IO (Option (String × String))
  | n => do
    if n < 1 then
      return none
    if ← System.FilePath.pathExists ⟨generationPath settings n⟩ then
      match ← tryRename (generationPath settings n)
          (generationPath settings (n + 1)) "rename a generation" with
      | some failure => return some failure
      | none => shiftGenerations settings (n - 1)
    else
      shiftGenerations settings (n - 1)

/-- Rotates the generations and starts a fresh live file.
Precondition: the mutex is held and the stream is open. On any
failure the problem is reported on stderr and the logger is left
in a state where logging continues (to the existing file if it is
still there, else to stderr); this never fails the caller. -/
private def rotateLocked (settings : TextLogSettings)
    (st : TextLogState) : IO TextLogState := do
  -- The C++ closes the live file first; every line is flushed as
  -- it is written, so there is nothing buffered to lose, and the
  -- port's handle is closed when the state stops referencing it
  -- (below, when the rotated state replaces this one).
  let mut failed : Option (String × String) := none
  if settings.max_files <= 1 then
    -- No generations to keep: rotation is just deleting the live
    -- file.
    failed ← tryRemove settings.file "remove the live file"
  else
    -- Shift the generations up by one, oldest first out: delete
    -- file.(max_files-1), rename file.(n) to file.(n+1), and
    -- finally the live file to file.1. A failure stops the
    -- remaining steps, as the C++ error-code checks do.
    failed ← tryRemove (generationPath settings (settings.max_files - 1))
      "remove the oldest generation"
    if failed.isNone then
      failed ← shiftGenerations settings (settings.max_files - 2)
    if failed.isNone then
      failed ← tryRename settings.file (generationPath settings 1)
        "rename the live file"
  -- Reopen the live file. If a rename failed, the old live file
  -- may still be at the path; appending then continues into it,
  -- which is exactly the design's "logging continues to the
  -- existing file". The size is re-adopted from the file system
  -- either way, so the accounting matches whatever is on disk.
  match ← tryOpenAppend settings.file with
  | some h =>
      let size ← fileSizeOrZero settings.file
      if let some (step, msg) := failed then
        writeStderr (s!"jomodb: text log rotation of '{settings.file}' failed ({step}: {msg}); continuing in the existing file\n").toUTF8
      return { st with stream := some h, current_size := size }
  | none =>
      writeStderr (s!"jomodb: cannot reopen text log '{settings.file}' after rotation; logging to stderr instead\n").toUTF8
      return { st with stream := none, file_broken := true }

-- ------------------------------------------------------------------
-- Writing (C++ write_line_locked)
-- ------------------------------------------------------------------

/-- Writes the composed line to the current sink and flushes it.
Precondition: the mutex is held. -/
private def writeLineLocked (settings : TextLogSettings)
    (st : TextLogState) (line : String) : IO TextLogState := do
  let bytes := line.toUTF8
  match st.stream with
  | some h =>
      -- One write for the whole line, flushed immediately: the
      -- volume is low (lifecycle events and task summaries), and
      -- a crash never loses the most recent lines.
      let written ← try
          h.write bytes
          h.flush
          pure true
        catch _ =>
          pure false
      if written then
        let st := { st with
          current_size := st.current_size + bytes.size.toUInt64 }
        if settings.mirror_stderr then
          writeStderr bytes
        return st
      else
        -- The file sink is broken (disk full, removed target, …).
        -- Report once, degrade to stderr, and never fail the
        -- caller — the database must not go down over its
        -- diagnostic log. (The C++ also closes the stream here;
        -- the port's handle closes when the state stops
        -- referencing it, which the returned state does.)
        writeStderr (s!"jomodb: writing the text log '{settings.file}' failed; logging to stderr instead\n").toUTF8
        writeStderr bytes
        return { st with stream := none, file_broken := true }
  | none =>
      -- Degraded mode (the file could not be opened): the line
      -- goes to stderr so the events are not silently lost.
      writeStderr bytes
      return st

-- ------------------------------------------------------------------
-- Lifecycle and logging
-- ------------------------------------------------------------------

/-- Opens the configured file for appending (creating it if
needed) and adopts the existing file's size for rotation
accounting, so restarts do not defeat the size cap. With an empty
file path the logger is disabled and does nothing. An open
failure is reported on stderr and degrades the logger to stderr
output; construction never fails. -/
def «open» (settings : TextLogSettings) : IO TextLog := do
  let file_configured := !settings.file.isEmpty
  if !file_configured then
    return { settings, file_configured, state := ← Std.Mutex.new {} }
  -- Append, never truncate, and adopt the existing size so a
  -- restart does not defeat the size cap (section 5.2).
  let size ← fileSizeOrZero settings.file
  match ← tryOpenAppend settings.file with
  | some h =>
      return { settings, file_configured,
               state := ← Std.Mutex.new
                 { stream := some h, current_size := size } }
  | none =>
      -- Degrade to stderr rather than failing the open of the
      -- database over a diagnostic file.
      writeStderr (s!"jomodb: cannot open text log '{settings.file}'; logging to stderr instead\n").toUTF8
      return { settings, file_configured,
               state := ← Std.Mutex.new
                 { current_size := size, file_broken := true } }

/-- Closes the live file, flushing it first — the port's stand-in
for the C++ destructor. Idempotent; logging after `close` is a
no-op. Dropping the last reference to the logger also closes the
file (the Lean handle does), so `close` is for callers that need
the file closed at a definite point. -/
def close (logger : TextLog) : IO Unit := do
  logger.state.atomically do
    let st ← get
    if st.closed then
      return
    if let some h := st.stream then
      try h.flush catch _ => pure ()
    set { st with stream := none, closed := true }

/-- True when a file path was configured (the logger may still be
in its degraded stderr mode if the file could not be opened).
False is the disabled, no-op logger. -/
def enabled (logger : TextLog) : Bool :=
  logger.file_configured

/-- Writes one line if `level` passes the configured filter.
`component` is the bracketed tag (db, recovery, checkpoint,
vacuum, wal, deadlock); `message` is the free text, with any
measurements already appended as key=value pairs. The message
must not contain a newline: the format is one event per line.
Thread-safe: concurrent lines never interleave. -/
def log (logger : TextLog) (level : TextLogLevel)
    (component message : String) : IO Unit := do
  -- The disabled logger and filtered-out lines return before any
  -- locking or composing: both checks read only construction-time
  -- state, so they need no synchronization.
  if !logger.file_configured then return
  if level.toNat > logger.settings.min_level.toNat then return
  logger.state.atomically do
    let st ← get
    if st.closed then
      return
    -- Compose the whole line in memory first; it is then written
    -- with a single write under the mutex. (If the local time
    -- cannot be obtained at all — no timezone database — the line
    -- is dropped rather than failing the caller; the C++'s
    -- localtime_r has no equivalent failure mode.)
    let timestamp? ← try
        some <$> formatTimestamp <$> Std.Time.PlainDateTime.now
      catch _ =>
        pure none
    match timestamp? with
    | none => return
    | some timestamp =>
        let line := composeLine timestamp level component message
        let bytes := line.toUTF8
        let mut st := st
        -- Rotate before writing a line that would grow a non-empty
        -- file past the cap. An empty file always takes the line,
        -- so a single line larger than the cap is written whole
        -- into a fresh file rather than split or dropped.
        if st.stream.isSome && st.current_size > 0
            && st.current_size + bytes.size.toUInt64
              > logger.settings.max_file_bytes then
          st ← rotateLocked logger.settings st
        let st' ← writeLineLocked logger.settings st line
        set st'

/-- Level-named conveniences over `log`. -/
def error (logger : TextLog) (component message : String) :
    IO Unit :=
  logger.log .error component message

def warn (logger : TextLog) (component message : String) :
    IO Unit :=
  logger.log .warn component message

def info (logger : TextLog) (component message : String) :
    IO Unit :=
  logger.log .info component message

def debug (logger : TextLog) (component message : String) :
    IO Unit :=
  logger.log .debug component message

end TextLog

end JomoDB
