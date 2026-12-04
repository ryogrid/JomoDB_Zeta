/-
Port of `tests/config_test.cpp`: config file tests
(design-mvcc/00-overview.md section 4) — compiled-in defaults, the
`key = value` grammar, open-time discovery order, and every error
class (unknown / duplicate / malformed / wrong-shaped value),
including the file:line shape of the error messages.
Check-for-check correspondence with the C++ file.

Adaptations:
- The C++ `ConfigError` carries the public `ErrorState`; the
  port's carries a `ConfigErrorCode` (`.invalidArgument` / `.io`)
  and the message — the same two facts these checks assert.
- `file_loading`'s check that a missing file's OS error is
  nonzero has no counterpart: the port's `ConfigError` does not
  carry an `os_error` (see the `ConfigError` note in
  `JomoDB/Config.lean` / PORTING.md). The error-code check stands.
- The C++ `write_file` counts two checks (ofstream open / good);
  `IO.FS.writeFile` reports failure by exception, so a write is
  one check here.
- The shipped-conf scenario is behind `JOMODB_CONF_PATH` in the
  C++ build; here the repo's `jomodb.conf` is located by trying
  the paths listed in `shippedConf` (the suite runs from `lean/`
  under `lake exe`, so `../jomodb.conf` is the first candidate).
-/

import JomoDB.Api
import JomoDB.Config
import Test.Harness

namespace Test.ConfigTest

open JomoDB

private def scratchPath (name : String) : IO String :=
  Test.scratchPath "config" name

private def cleanup (path : String) : IO Unit := removeQuiet path

/-- Field-by-field equality is one check, as in the C++ (the
structure's derived equality compares every field). -/
private def sameConfig (h : Harness) (a b : Config) (msg : String) :
    IO Unit :=
  check h (a == b) msg

private def writeFile (h : Harness) (path text : String) : IO Unit := do
  try
    IO.FS.writeFile path text
    check h true s!"config: write {path}"
  catch _ =>
    check h false s!"config: write {path}"

private def messageHas (error : ConfigError) (needle : String) :
    Bool :=
  strContains error.message needle

/-- A parse of `text` (attributed to a fictitious test.conf) must
fail as InvalidArgument with `needle` in the message. -/
private def expectParseError (h : Harness) (text needle : String) :
    IO Unit := do
  match Config.parseText text "test.conf" with
  | .ok _ => check h false s!"config: parse must fail ({needle})"
  | .error e =>
    check h true s!"config: parse fails ({needle})"
    check h (e.code == .invalidArgument)
      s!"config: parse error is InvalidArgument ({needle})"
    check h (messageHas e needle)
      s!"config: parse error names {needle}"

private def defaults (h : Harness) : IO Unit := do
  -- The struct's default member initializers are the registry
  -- defaults of section 4.4.
  let config := Config.defaults
  checkEq h config.frame_count 1024 "config: default frame_count"
  checkEq h config.storage_max_key_bytes 10737418240
    "config: default storage_max_key_bytes"
  checkEq h config.storage_max_value_bytes 10737418240
    "config: default storage_max_value_bytes"
  checkEq h config.checkpoint_interval_seconds 300
    "config: default checkpoint_interval_seconds"
  checkEq h config.checkpoint_wal_threshold_bytes 67108864
    "config: default checkpoint_wal_threshold_bytes"
  checkEq h config.wal_segment_size_bytes 16777216
    "config: default wal_segment_size_bytes"
  checkEq h config.vacuum_interval_seconds 600
    "config: default vacuum_interval_seconds"
  checkEq h config.vacuum_dead_percent_threshold 20
    "config: default vacuum_dead_percent_threshold"
  checkEq h config.vacuum_delete_threshold 10000
    "config: default vacuum_delete_threshold"
  checkEq h config.vacuum_max_pages 64 "config: default vacuum_max_pages"
  checkEq h config.vacuum_max_ms 25 "config: default vacuum_max_ms"
  checkEq h config.scheduler_backoff_max_seconds 3600
    "config: default scheduler_backoff_max_seconds"
  checkEq h config.deadlock_detection_interval_ms 100
    "config: default deadlock_detection_interval_ms"
  checkEq h config.tx_lock_wait_timeout_ms 5000
    "config: default tx_lock_wait_timeout_ms"
  checkEq h config.memory_transaction_limit_bytes 268435456
    "config: default memory_transaction_limit_bytes"
  check h config.log_file.isEmpty "config: default log_file empty"
  checkEq h config.log_level "info" "config: default log_level"
  checkEq h config.log_max_file_bytes 16777216
    "config: default log_max_file_bytes"
  checkEq h config.log_max_files 5 "config: default log_max_files"
  check h (!config.log_stderr) "config: default log_stderr false"
  -- Empty text, and text with only comments and blank lines,
  -- both parse to the defaults.
  match Config.parseText "" "test.conf" with
  | .error _ => check h false "config: empty text parses"
  | .ok c =>
    check h true "config: empty text parses"
    sameConfig h c Config.defaults "config: empty text is defaults"
  match Config.parseText "# nothing here\n\n   \n#x\n" "test.conf" with
  | .error _ => check h false "config: comments-only text parses"
  | .ok c =>
    check h true "config: comments-only text parses"
    sameConfig h c Config.defaults "config: comments-only is defaults"

private def parsing (h : Harness) : IO Unit := do
  let text :=
    "# a comment line\n" ++
    "frame_count = 2048\n" ++
    "  checkpoint.interval_seconds   =   0   \n" ++  -- loose spacing
    "checkpoint.wal_threshold_bytes = 1024 # trailing comment\n" ++
    "storage.max_key_bytes = 4096\n" ++
    "storage.max_value_bytes = 8192\n" ++
    "memory.transaction_limit_bytes = 0\n" ++  -- 0 disables the limit
    "tx.lock_wait_timeout_ms = 0\n" ++
    "log.stderr = true\n" ++
    "log.file = my logs/server log.txt\n" ++  -- string: spaces kept
    "log.level = debug\n" ++
    "vacuum.max_ms = 50\r\n"  -- CRLF line ending
  match Config.parseText text "test.conf" with
  | .error e => check h false s!"config: full text parses ({e.message})"
  | .ok parsed =>
    check h true "config: full text parses"
    checkEq h parsed.frame_count 2048 "config: frame_count 2048"
    checkEq h parsed.checkpoint_interval_seconds 0
      "config: checkpoint_interval_seconds 0"
    checkEq h parsed.checkpoint_wal_threshold_bytes 1024
      "config: checkpoint_wal_threshold_bytes 1024"
    checkEq h parsed.storage_max_key_bytes 4096
      "config: storage_max_key_bytes 4096"
    checkEq h parsed.storage_max_value_bytes 8192
      "config: storage_max_value_bytes 8192"
    checkEq h parsed.memory_transaction_limit_bytes 0
      "config: memory_transaction_limit_bytes 0"
    checkEq h parsed.tx_lock_wait_timeout_ms 0
      "config: tx_lock_wait_timeout_ms 0"
    check h parsed.log_stderr "config: log_stderr true"
    checkEq h parsed.log_file "my logs/server log.txt"
      "config: log_file with spaces"
    checkEq h parsed.log_level "debug" "config: log_level debug"
    checkEq h parsed.vacuum_max_ms 50 "config: vacuum_max_ms 50"
    -- Keys the text does not set keep their defaults.
    checkEq h parsed.wal_segment_size_bytes 16777216
      "config: unset wal_segment_size_bytes keeps default"
    checkEq h parsed.log_max_files 5
      "config: unset log_max_files keeps default"
  -- A string value may itself contain '=' (split is on the
  -- first one) and a trailing comment is stripped from it.
  match Config.parseText "log.file = a=b.txt # note\n" "test.conf" with
  | .error _ => check h false "config: value with '=' parses"
  | .ok c =>
    check h true "config: value with '=' parses"
    checkEq h c.log_file "a=b.txt" "config: value keeps '='"
  -- An explicitly empty string value is legal (for log.file it
  -- means the text log is off).
  match Config.parseText "log.file =\n" "test.conf" with
  | .error _ => check h false "config: empty string value parses"
  | .ok c =>
    check h true "config: empty string value parses"
    check h c.log_file.isEmpty "config: empty string value is empty"
  -- Every registry key at its default value parses to exactly
  -- the compiled-in defaults — this is the shape of the shipped
  -- jomodb.conf.
  let allDefaults :=
    "frame_count = 1024\n" ++
    "storage.max_key_bytes = 10737418240\n" ++
    "storage.max_value_bytes = 10737418240\n" ++
    "checkpoint.interval_seconds = 300\n" ++
    "checkpoint.wal_threshold_bytes = 67108864\n" ++
    "wal.segment_size_bytes = 16777216\n" ++
    "vacuum.interval_seconds = 600\n" ++
    "vacuum.dead_percent_threshold = 20\n" ++
    "vacuum.delete_threshold = 10000\n" ++
    "vacuum.max_pages = 64\n" ++
    "vacuum.max_ms = 25\n" ++
    "scheduler.backoff_max_seconds = 3600\n" ++
    "deadlock.detection_interval_ms = 100\n" ++
    "tx.lock_wait_timeout_ms = 5000\n" ++
    "memory.transaction_limit_bytes = 268435456\n" ++
    "log.file =\n" ++
    "log.level = info\n" ++
    "log.max_file_bytes = 16777216\n" ++
    "log.max_files = 5\n" ++
    "log.stderr = false\n"
  match Config.parseText allDefaults "test.conf" with
  | .error _ => check h false "config: all-defaults text parses"
  | .ok c =>
    check h true "config: all-defaults text parses"
    sameConfig h c Config.defaults "config: all-defaults is defaults"

private def errorClasses (h : Harness) : IO Unit := do
  -- Unknown key: the message names the file, the line (the bad
  -- line is line 3, after a comment and a blank line), and the
  -- key — the section 4.1 example shape.
  expectParseError h "# comment\n\nchekpoint.interval_seconds = 5\n"
    "test.conf:3: unknown key 'chekpoint.interval_seconds'"
  -- Duplicate key, reported at the second occurrence.
  expectParseError h "frame_count = 1\nframe_count = 2\n"
    "test.conf:2: duplicate key 'frame_count'"
  -- Malformed lines: no '=' at all, and an empty key.
  expectParseError h "frame_count 1024\n" "test.conf:1: malformed line"
  expectParseError h "= 1024\n" "test.conf:1: malformed line"
  -- Wrong-shaped integers: text, a sign, trailing junk, an empty
  -- value, and a boolean word.
  expectParseError h "frame_count = abc\n" "'frame_count'"
  expectParseError h "frame_count = -1\n" "'frame_count'"
  expectParseError h "frame_count = 12x\n" "'frame_count'"
  expectParseError h "frame_count =\n" "'frame_count'"
  expectParseError h "log.max_files = true\n" "'log.max_files'"
  -- An integer too large for the value type is its own message.
  expectParseError h "frame_count = 99999999999999999999999999999\n"
    "out of range"
  -- Wrong-shaped boolean.
  expectParseError h "log.stderr = yes\n" "'log.stderr'"
  -- log.level is a string key whose value is an enumeration.
  expectParseError h "log.level = trace\n" "'log.level'"
  expectParseError h "log.level =\n" "'log.level'"

private def discovery (h : Harness) : IO Unit := do
  let dbPath := (← scratchPath "disc") ++ ".db"
  let sibling := dbPath ++ ".conf"
  let explicitPath := (← scratchPath "explicit") ++ ".conf"
  cleanup dbPath
  cleanup sibling
  cleanup explicitPath
  -- Neither an explicit path nor a sibling: compiled-in
  -- defaults, and no source to record.
  match ← Config.loadForDatabase dbPath none with
  | .error _ => check h false "config: discovery none loads"
  | .ok loaded =>
    check h true "config: discovery none loads"
    sameConfig h loaded.config Config.defaults
      "config: discovery none is defaults"
    check h loaded.source.isEmpty "config: discovery none source empty"
  -- A sibling next to the database file is picked up.
  writeFile h sibling "frame_count = 111\n"
  match ← Config.loadForDatabase dbPath none with
  | .error _ => check h false "config: discovery sibling loads"
  | .ok loaded =>
    check h true "config: discovery sibling loads"
    checkEq h loaded.config.frame_count 111
      "config: discovery sibling frame_count"
    checkEq h loaded.source sibling "config: discovery sibling source"
  -- An explicit path wins over the sibling.
  writeFile h explicitPath "frame_count = 222\n"
  match ← Config.loadForDatabase dbPath (some explicitPath) with
  | .error _ => check h false "config: discovery explicit loads"
  | .ok loaded =>
    check h true "config: discovery explicit loads"
    checkEq h loaded.config.frame_count 222
      "config: discovery explicit frame_count"
    checkEq h loaded.source explicitPath
      "config: discovery explicit source"
  -- An explicit path that does not exist is an I/O error, never
  -- a silent fall back.
  match ← Config.loadForDatabase dbPath
      (some (← scratchPath "no-such.conf")) with
  | .ok _ => check h false "config: discovery missing explicit fails"
  | .error e =>
    check h true "config: discovery missing explicit fails"
    check h (e.code == .io) "config: discovery missing explicit is Io"
  -- A sibling that exists but does not parse fails the load
  -- (it was put there to be read).
  writeFile h sibling "bogus.key = 1\n"
  match ← Config.loadForDatabase dbPath none with
  | .ok _ => check h false "config: discovery bad sibling fails"
  | .error e =>
    check h true "config: discovery bad sibling fails"
    check h (e.code == .invalidArgument)
      "config: discovery bad sibling is InvalidArgument"
    check h (messageHas e "unknown key 'bogus.key'")
      "config: discovery bad sibling names the key"
  cleanup sibling
  cleanup explicitPath

private def fileLoading (h : Harness) : IO Unit := do
  let path := (← scratchPath "file") ++ ".conf"
  cleanup path
  -- A missing file is an I/O error. (The C++ also checks the
  -- carried OS error is nonzero; the port's ConfigError carries
  -- no os_error — see the header note.)
  match ← Config.parseFile path with
  | .ok _ => check h false "config: missing file fails"
  | .error e =>
    check h true "config: missing file fails"
    check h (e.code == .io) "config: missing file is Io"
  -- A file on disk round-trips through the parser, and parse
  -- errors in it name the real path.
  writeFile h path "vacuum.max_pages = 7\nlog.level = warn\n"
  match ← Config.parseFile path with
  | .error _ => check h false "config: file parses"
  | .ok parsed =>
    check h true "config: file parses"
    checkEq h parsed.vacuum_max_pages 7 "config: file vacuum_max_pages"
    checkEq h parsed.log_level "warn" "config: file log_level"
  writeFile h path "frame_count = nope\n"
  match ← Config.parseFile path with
  | .ok _ => check h false "config: bad file fails"
  | .error e =>
    check h true "config: bad file fails"
    check h (messageHas e (path ++ ":1:"))
      "config: bad file names path and line"
  cleanup path

/-- The shipped jomodb.conf itself must parse and restate
exactly the compiled-in defaults, field by field — the header
comment in config.hpp claims the file "only restates" the struct
defaults, and this is the check that keeps that true. (Behind
`JOMODB_CONF_PATH` in the C++ build; the candidates below locate
the repo file — see the header note.) -/
private def shippedConf (h : Harness) : IO Unit := do
  let candidates := ["../jomodb.conf", "jomodb.conf",
    "/home/hatch/workspace/JomoDB_Zeta/jomodb.conf"]
  let mut found : Option String := none
  for c in candidates do
    if found.isNone && (← pathExists c) then
      found := some c
  match found with
  | none => pure ()  -- as if the C++ define were unset
  | some path =>
    match ← Config.parseFile path with
    | .error _ => check h false "config: shipped jomodb.conf parses"
    | .ok parsed =>
      check h true "config: shipped jomodb.conf parses"
      sameConfig h parsed Config.defaults
        "config: shipped jomodb.conf is defaults"

def run (h : Harness) : IO Unit := do
  defaults h
  parsing h
  errorClasses h
  discovery h
  fileLoading h
  shippedConf h

end Test.ConfigTest
