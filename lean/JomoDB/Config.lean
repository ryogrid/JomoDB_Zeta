/-
Config — port of `src/common/config.hpp` / `src/common/config.cpp`.

The library's configuration, read from a configuration file at open
time (design-mvcc/00-overview.md section 4).

The file format is deliberately minimal (section 4.1): one
`key = value` setting per line, `#` comments, dotted lowercase key
names, no sections and no quoting. Values are non-negative decimal
integers (the unit lives in the key name: `_seconds`, `_ms`,
`_bytes`), `true` / `false`, or a literal string. Comment stripping
is uniform and happens before parsing: a `#` starts a comment
anywhere on a line, including inside a string value, so string
values cannot contain `#`.

Strictness is a feature (section 4.1, OD-2): an unknown key, a
duplicate key, a malformed line, or a value of the wrong shape is a
startup error whose message names the file and the line, and the
open fails. Silently ignoring a mistyped key would leave the
operator believing a setting took effect when it did not.

Discovery (section 4.2): an explicit path handed to the internal
open entry point wins; otherwise the file `<db file path>.conf`
next to the database file is used when it exists; otherwise the
compiled-in defaults below apply. The defaults in `Config` are the
single source of truth — the shipped `jomodb.conf` only restates
them.
-/

namespace JomoDB

/-- The error codes the configuration loader can produce: the subset
of the public `Error` taxonomy carried by the C++ `ErrorState` in a
`ConfigError` (parse failures are `Error::InvalidArgument`; a file
that cannot be opened or read is `Error::Io`). -/
inductive ConfigErrorCode where
  | invalidArgument
  | io
deriving DecidableEq, Repr, Inhabited

/-- Why a configuration load failed (C++ `ConfigError`): the error
code the open will report, paired with a human-readable message.
Section 4.1 requires parse errors to name the file and the line:

    jomodb.db.conf:14: unknown key 'chekpoint.interval_seconds'

`message` is empty only when the code says everything (never for
the errors produced today; the field exists so a caller can always
fall back to the code alone). The C++ struct also carries the OS
error behind `Error::Io`; see PORTING.md for why the port does
not. -/
structure ConfigError where
  code : ConfigErrorCode
  message : String
deriving DecidableEq, Repr, Inhabited

/-- The library's configuration (C++ `Config`): a plain structure
with the compiled-in defaults of section 4.4 as field defaults, so
`Config.defaults` is the compiled-in configuration, and parsing a
file starts from the defaults and overrides the keys the file sets.
Field names are the key names with the dots replaced by
underscores. -/
structure Config where
  /-- Buffer pool frames (4 MiB at the default). Mirrors
  `Options::frame_count`; on the public open path `Options` takes
  precedence over this value (section 4.3): the open entry point
  stamps it into the loaded configuration after discovery. -/
  frame_count : UInt64 := 1024
  /-- Maximum size of a key, in bytes. The public header's
  `kMaxKeySize` is the compiled-in default this value overrides at
  open (section 1). A key too large for a leaf cell is held in
  overflow storage (06-overflow-storage.md). -/
  storage_max_key_bytes : UInt64 := 10737418240  -- 10 GB
  /-- Maximum size of a value, in bytes. The public header's
  `kMaxValueSize` is the compiled-in default this value overrides
  at open (section 1). A value too large for a leaf cell is held in
  overflow storage (06-overflow-storage.md). -/
  storage_max_value_bytes : UInt64 := 10737418240  -- 10 GB
  /-- Scheduler time trigger for checkpoints, in seconds.
  0 disables the time trigger. -/
  checkpoint_interval_seconds : UInt64 := 300
  /-- Scheduler workload trigger for checkpoints: run one once this
  many WAL bytes have been appended since the last completed
  checkpoint. 0 disables the workload trigger. -/
  checkpoint_wal_threshold_bytes : UInt64 := 67108864  -- 64 MiB
  /-- Size of one WAL segment file (03 section 5.2). Creation-time
  only: an existing database keeps the segment size recorded in its
  meta page, and this value is then ignored. -/
  wal_segment_size_bytes : UInt64 := 16777216  -- 16 MiB
  /-- Scheduler time trigger for vacuum, in seconds. 0 disables the
  time trigger. -/
  vacuum_interval_seconds : UInt64 := 600
  /-- Scheduler workload trigger for vacuum: run it when the
  estimated dead-version share of versioned entries reaches this
  percent. 0 disables the workload trigger. -/
  vacuum_dead_percent_threshold : UInt64 := 20
  /-- Scheduler workload trigger for vacuum: run it once this many
  committed deletes have accumulated since the last vacuum round
  (05 section 6). 0 disables this trigger. -/
  vacuum_delete_threshold : UInt64 := 10000
  /-- Vacuum work quantum: maximum number of pages one vacuum round
  rewrites (05 section 6). -/
  vacuum_max_pages : UInt64 := 64
  /-- Vacuum work quantum: maximum duration of one vacuum round, in
  milliseconds (05 section 6). -/
  vacuum_max_ms : UInt64 := 25
  /-- Cap for the scheduler's idle/failure backoff (section 6.3). -/
  scheduler_backoff_max_seconds : UInt64 := 3600
  /-- Period of the deadlock-sweep task
  (02-deadlock-detection.md). -/
  deadlock_detection_interval_ms : UInt64 := 100
  /-- Maximum time a lock request waits before its transaction is
  aborted with a timeout. 0 means wait indefinitely (deadlock
  detection still applies). -/
  tx_lock_wait_timeout_ms : UInt64 := 5000
  /-- Soft limit on the total memory charged to all live
  transactions' staged writes and working state
  (07-memory-limit-and-spill.md). Oversized staged payloads spill to
  a per-transaction spill file instead of failing. 0 disables the
  limit. -/
  memory_transaction_limit_bytes : UInt64 := 268435456  -- 256 MiB
  /-- Path of the text log (section 5). Empty — the default —
  disables the text log entirely. Relative paths are relative to
  the working directory. -/
  log_file : String := ""
  /-- Minimum level written to the text log: one of `error`, `warn`,
  `info`, `debug`. Validated at parse time; any other value is a
  startup error, like any other wrong-shaped value. -/
  log_level : String := "info"
  /-- Rotate the text log before it grows past this size. -/
  log_max_file_bytes : UInt64 := 16777216  -- 16 MiB
  /-- Number of rotated generations kept (`log.file.1` …
  `log.file.4` plus the live file at the default). -/
  log_max_files : UInt64 := 5
  /-- Also mirror every written text-log line to stderr
  (development convenience). -/
  log_stderr : Bool := false
deriving Repr, DecidableEq, Inhabited

namespace Config

/-- The compiled-in defaults (C++ default-constructed `Config`). -/
def defaults : Config := {}

end Config

/-- The result of open-time discovery (C++ `LoadedConfig`): the
effective configuration plus where it came from. `source` is the
path of the file that was read, or empty when the compiled-in
defaults were used; the text log records it at open
(section 5.3). -/
structure LoadedConfig where
  config : Config
  source : String
deriving Repr, Inhabited

namespace Config

-- ------------------------------------------------------------------
-- Small text helpers
-- ------------------------------------------------------------------

/-- The format's whitespace: the ASCII spacing characters. (Not a
locale-dependent test — a configuration file must parse the same
way everywhere.) Note the C++ set does not include `'\n'`: lines
are split on it before trimming. -/
private def isSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c.toNat == 0x0C || c.toNat == 0x0B

private def trimChars (cs : List Char) : List Char :=
  let lead := cs.dropWhile isSpace
  (lead.reverse.dropWhile isSpace).reverse

/-- Builds a parse error in the shape section 4.1 mandates:
`"<file>:<line>: <what is wrong>"`. Parse problems are
`invalidArgument` — the file was read fine; its contents are what
is wrong. -/
private def parseError (source : String) (line : Nat) (detail : String) :
    ConfigError :=
  { code := .invalidArgument, message := s!"{source}:{line}: {detail}" }

/-- Builds an I/O error for a file that could not be opened or
read; the message is the path alone, as in the C++ (the OS error
rides in the code's payload there; see PORTING.md). -/
private def ioError (path : String) : ConfigError :=
  { code := .io, message := path }

-- ------------------------------------------------------------------
-- The key registry (section 4.4)
-- ------------------------------------------------------------------
--
-- The parser is table-driven, as in the C++: each known key names
-- the `Config` field it sets, so the grammar and the structure
-- cannot drift apart — a key that is in no table is an unknown
-- key, full stop. Adding a key is one registry row plus one
-- structure field.

private structure IntSetting where
  key : String
  set : Config → UInt64 → Config

private structure StringSetting where
  key : String
  set : Config → String → Config

private structure BoolSetting where
  key : String
  set : Config → Bool → Config

private def intSettings : List IntSetting := [
  { key := "frame_count", set := fun c v => { c with frame_count := v } },
  { key := "storage.max_key_bytes",
    set := fun c v => { c with storage_max_key_bytes := v } },
  { key := "storage.max_value_bytes",
    set := fun c v => { c with storage_max_value_bytes := v } },
  { key := "checkpoint.interval_seconds",
    set := fun c v => { c with checkpoint_interval_seconds := v } },
  { key := "checkpoint.wal_threshold_bytes",
    set := fun c v => { c with checkpoint_wal_threshold_bytes := v } },
  { key := "wal.segment_size_bytes",
    set := fun c v => { c with wal_segment_size_bytes := v } },
  { key := "vacuum.interval_seconds",
    set := fun c v => { c with vacuum_interval_seconds := v } },
  { key := "vacuum.dead_percent_threshold",
    set := fun c v => { c with vacuum_dead_percent_threshold := v } },
  { key := "vacuum.delete_threshold",
    set := fun c v => { c with vacuum_delete_threshold := v } },
  { key := "vacuum.max_pages",
    set := fun c v => { c with vacuum_max_pages := v } },
  { key := "vacuum.max_ms",
    set := fun c v => { c with vacuum_max_ms := v } },
  { key := "scheduler.backoff_max_seconds",
    set := fun c v => { c with scheduler_backoff_max_seconds := v } },
  { key := "deadlock.detection_interval_ms",
    set := fun c v => { c with deadlock_detection_interval_ms := v } },
  { key := "tx.lock_wait_timeout_ms",
    set := fun c v => { c with tx_lock_wait_timeout_ms := v } },
  { key := "memory.transaction_limit_bytes",
    set := fun c v => { c with memory_transaction_limit_bytes := v } },
  { key := "log.max_file_bytes",
    set := fun c v => { c with log_max_file_bytes := v } },
  { key := "log.max_files",
    set := fun c v => { c with log_max_files := v } },
]

private def stringSettings : List StringSetting := [
  { key := "log.file", set := fun c v => { c with log_file := v } },
  { key := "log.level", set := fun c v => { c with log_level := v } },
]

private def boolSettings : List BoolSetting := [
  { key := "log.stderr", set := fun c v => { c with log_stderr := v } },
]

-- ------------------------------------------------------------------
-- Value parsing and assignment
-- ------------------------------------------------------------------

/-- Parses a non-negative decimal integer. The whole value must be
digits — no sign, no suffix, no embedded spaces (the unit is in
the key name, section 4.1); this mirrors `std::from_chars` on an
unsigned type, which reports a leading `-` or `+` as invalid. The
fold is over `Nat` so that an all-digit value past the `UInt64`
range is reported as out of range, exactly as `from_chars` does,
rather than as malformed. -/
private def parseInteger (value key source : String) (line : Nat) :
    Except ConfigError UInt64 := do
  if value.isEmpty || !value.all Char.isDigit then
    throw (parseError source line
      s!"invalid value '{value}' for key '{key}' (expected a non-negative integer)")
  let n := value.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
  if n > 18446744073709551615 then
    throw (parseError source line
      s!"value '{value}' for key '{key}' is out of range")
  return n.toUInt64

/-- The only legal values of `log.level` (section 4.4). Checked when
the key is assigned so the error names the line that set it. -/
private def isValidLogLevel (value : String) : Bool :=
  value == "error" || value == "warn" || value == "info" || value == "debug"

/-- Applies one `key = value` pair to `config`. `value` is already
trimmed and comment-free. The tables are consulted in the C++
order: integers, strings, booleans, else unknown key. -/
private def applySetting (config : Config) (key value source : String)
    (line : Nat) : Except ConfigError Config := do
  if let some setting := intSettings.find? (·.key == key) then
    let parsed ← parseInteger value key source line
    return setting.set config parsed
  if let some setting := stringSettings.find? (·.key == key) then
    -- A string value is the rest of the line, taken literally
    -- (section 4.1): no quoting, no escapes. It may be empty —
    -- for `log.file` empty is meaningful (the log is off).
    if key == "log.level" && !isValidLogLevel value then
      throw (parseError source line
        s!"invalid value '{value}' for key 'log.level' (expected one of: error, warn, info, debug)")
    return setting.set config value
  if let some setting := boolSettings.find? (·.key == key) then
    if value == "true" then
      return setting.set config true
    if value == "false" then
      return setting.set config false
    throw (parseError source line
      s!"invalid value '{value}' for key '{key}' (expected 'true' or 'false')")
  throw (parseError source line s!"unknown key '{key}'")

-- ------------------------------------------------------------------
-- The three entry points (config.hpp)
-- ------------------------------------------------------------------

/-- Parses configuration text (C++ `parse_config_text`).
`sourceName` is used only in error messages (normally the file the
text came from). Pure: touches no files, so tests exercise the
whole grammar through this. -/
def parseText (text sourceName : String) : Except ConfigError Config :=
  go (text.splitOn "\n") 1 Config.defaults []
where
  -- Walk the text line by line, threading the configuration being
  -- built and the keys already seen (for the duplicate check).
  -- `lineNo` is the 1-based line number, for error messages. (The
  -- C++ loop stops after a trailing newline without inventing a
  -- further line; `splitOn` yields one extra empty element there,
  -- which the empty-line skip absorbs with no observable
  -- difference.)
  go : List String → Nat → Config → List String → Except ConfigError Config
    | [], _, config, _ => .ok config
    | raw :: rest, lineNo, config, seen => do
        -- `#` starts a comment that runs to the end of the line
        -- (section 4.1) — for every line, string values included,
        -- so stripping it first keeps one uniform rule.
        let line := trimChars (raw.toList.takeWhile (· != '#'))
        if line.isEmpty then
          go rest (lineNo + 1) config seen
        else
          -- A setting is a single split on the first `=`.
          match line.span (· != '=') with
          | (_, []) =>
              throw (parseError sourceName lineNo
                "malformed line (expected 'key = value')")
          | (keyChars, _ :: valueChars) =>
              let key := String.ofList (trimChars keyChars)
              let value := String.ofList (trimChars valueChars)
              if key.isEmpty then
                throw (parseError sourceName lineNo
                  "malformed line (expected 'key = value')")
              if seen.contains key then
                throw (parseError sourceName lineNo
                  s!"duplicate key '{key}'")
              let config' ← applySetting config key value sourceName lineNo
              go rest (lineNo + 1) config' (key :: seen)

/-- Decodes raw file bytes to text one byte per character, so the
parser sees exactly the bytes the C++ parser sees (the grammar is
ASCII; bytes at or above 0x80 can only occur inside a string value,
where they are carried through literally). -/
private def bytesToText (bytes : ByteArray) : String :=
  String.ofList (bytes.toList.map fun b => Char.ofNat b.toNat)

/-- Reads and parses one configuration file (C++
`parse_config_file`). A file that cannot be opened or read fails
with `io` (and the path as the message); a file that reads but
does not parse fails with `invalidArgument` and the file:line
message. -/
def parseFile (path : String) : IO (Except ConfigError Config) := do
  let bytes ← try
      IO.FS.readBinFile path
    catch _ =>
      return .error (ioError path)
  return parseText (bytesToText bytes) path

/-- Open-time discovery (C++ `load_config_for_database`,
section 4.2), in order:
1. `explicitPath`, when the host passes one through the internal
   open entry point. A named file that cannot be read is an
   error — an explicit choice is never silently ignored.
2. The file `<db file path>.conf` next to the database file, when
   it exists. A sibling that exists but does not parse is an
   error, not a silent fall back to defaults: the operator put it
   there to be read.
3. The compiled-in defaults. -/
def loadForDatabase (dbFilePath : String) (explicitPath : Option String) :
    IO (Except ConfigError LoadedConfig) := do
  match explicitPath with
  | some path =>
      match ← parseFile path with
      | .error e => return .error e
      | .ok config => return .ok { config, source := path }
  | none =>
      let sibling := dbFilePath ++ ".conf"
      if ← System.FilePath.pathExists ⟨sibling⟩ then
        match ← parseFile sibling with
        | .error e => return .error e
        | .ok config => return .ok { config, source := sibling }
      else
        return .ok { config := Config.defaults, source := "" }

end Config

end JomoDB
