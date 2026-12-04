/-
Port of `tests/text_log_test.cpp`: the diagnostic text log
(design-mvcc/07): line format, level filtering, rotation, append
behaviour, and concurrent writers. Check-for-check correspondence
with the C++ file.

Adaptations:
- The C++ logger is scoped RAII; the port's `TextLog.close` is
  called explicitly at exactly the points where the C++ logger's
  scope ends (rotation must be complete and the file readable
  when the checks run).
- `String::starts_with` on the timestamp prefix becomes a byte
  pattern check over the line's UTF-8 bytes (the timestamp is
  ASCII), and line suffixes are compared on extracted bytes:
  `String.drop` does not yield a `String` in this toolchain.
-/
import JomoDB.Api
import JomoDB.TextLog
import Test.Harness

namespace Test.TextLogTest

open JomoDB

private def logPath (name : String) : IO String :=
  Test.scratchPath "textlog" name

private def settingsFor (path : String) : TextLogSettings :=
  { file := path, min_level := .debug }

private def readAll (path : String) : IO String := do
  try IO.FS.readFile ⟨path⟩ catch _ => return ""

/-- Lines of a file's content, excluding the empty tail after a
final newline. An empty file has no lines. -/
private def linesOf (content : String) : List String :=
  if content.isEmpty then []
  else
    let parts := content.splitOn "\n"
    if parts.getLast? == some "" then parts.dropLast else parts

/-- The line ends (from byte 24 on) with exactly this text — the
C++ `line.substr(24) == expected`. -/
private def suffixIs (line expected : String) : Bool :=
  let bytes := line.toUTF8
  bytes.size >= 24 &&
    String.fromUTF8! (bytes.extract 24 bytes.size) == expected

/-- `YYYY-MM-DDTHH:MM:SS.mmm ` — 24 bytes, digits and separators
in fixed positions. -/
private def hasTimestampPrefix (line : String) : Bool :=
  let b := line.toUTF8
  if b.size < 24 then false
  else
    let digit (i : Nat) : Bool := b[i]! >= 48 && b[i]! <= 57
    [0, 1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18, 20, 21, 22].all digit
      && b[4]! == 45 && b[7]! == 45 && b[10]! == 84  -- '-', '-', 'T'
      && b[13]! == 58 && b[16]! == 58 && b[19]! == 46  -- ':', ':', '.'
      && b[23]! == 32  -- ' '

private def formatAndContent (h : Harness) : IO Unit := do
  let path ← logPath "format.log"
  removeQuiet path
  let logger ← TextLog.open (settingsFor path)
  check h logger.enabled "textlog: file logger is enabled"
  logger.info "db" "opened jomodb.db (config=jomodb.db.conf)"
  logger.info "checkpoint"
    "done pages_written=41 fpi=7 wal_truncated_to=8388608 duration_ms=107"
  logger.warn "deadlock" "victim tx=118 aborted (cycle_length=3)"
  logger.error "recovery" "meta page unreadable"
  logger.close
  let content ← readAll path
  let lines := linesOf content
  checkEq h lines.length 4 "textlog: four lines written"
  if lines.length == 4 then
    for line in lines do
      check h (hasTimestampPrefix line) "textlog: timestamp prefix"
    check h (suffixIs lines[0]!
      "INFO  [db] opened jomodb.db (config=jomodb.db.conf)")
      "textlog: line 0"
    check h (suffixIs lines[1]!
      "INFO  [checkpoint] done pages_written=41 fpi=7 wal_truncated_to=8388608 duration_ms=107")
      "textlog: line 1"
    check h (suffixIs lines[2]!
      "WARN  [deadlock] victim tx=118 aborted (cycle_length=3)")
      "textlog: line 2"
    check h (suffixIs lines[3]! "ERROR [recovery] meta page unreadable")
      "textlog: line 3"
  check h (content.endsWith "\n") "textlog: last line ends with newline"
  removeQuiet path

private def levelFiltering (h : Harness) : IO Unit := do
  let path ← logPath "levels.log"
  removeQuiet path
  let logger ← TextLog.open
    { settingsFor path with min_level := .warn }
  logger.debug "db" "debug detail"
  logger.info "db" "info detail"
  logger.warn "db" "warn detail"
  logger.error "db" "error detail"
  logger.close
  let content ← readAll path
  let lines := linesOf content
  checkEq h lines.length 2 "textlog: only warn and error pass"
  check h (strContains content "warn detail") "textlog: warn present"
  check h (strContains content "error detail") "textlog: error present"
  check h (!strContains content "info detail") "textlog: info filtered"
  check h (!strContains content "debug detail")
    "textlog: debug filtered"
  removeQuiet path

private def disabledLoggerIsNoop (h : Harness) : IO Unit := do
  -- Default settings: no file. Nothing may crash and nothing is
  -- enabled (mirror_stderr defaults to false, so nothing is
  -- printed either).
  let logger ← TextLog.open {}
  check h (!logger.enabled) "textlog: disabled logger not enabled"
  logger.error "db" "goes nowhere"
  logger.close
  check h (!logger.enabled) "textlog: still not enabled after use"

private def levelNameParsing (h : Harness) : IO Unit := do
  check h (parseTextLogLevel "error" == some .error)
    "textlog: parse error"
  check h (parseTextLogLevel "warn" == some .warn) "textlog: parse warn"
  check h (parseTextLogLevel "info" == some .info) "textlog: parse info"
  check h (parseTextLogLevel "debug" == some .debug)
    "textlog: parse debug"
  check h (parseTextLogLevel "INFO").isNone
    "textlog: uppercase rejected"
  check h (parseTextLogLevel "warning").isNone
    "textlog: warning rejected"
  check h (parseTextLogLevel "").isNone "textlog: empty rejected"
  checkEq h (textLogLevelName .error) "ERROR" "textlog: name ERROR"
  checkEq h (textLogLevelName .warn) "WARN" "textlog: name WARN"
  checkEq h (textLogLevelName .info) "INFO" "textlog: name INFO"
  checkEq h (textLogLevelName .debug) "DEBUG" "textlog: name DEBUG"

private def rotationKeepsGenerations (h : Harness) : IO Unit := do
  let path ← logPath "rotating.log"
  removeQuiet path
  removeQuiet (path ++ ".1")
  removeQuiet (path ++ ".2")
  removeQuiet (path ++ ".3")
  let logger ← TextLog.open
    { file := path, min_level := .debug, max_file_bytes := 300,
      max_files := 3 }
  for i in [0:40] do
    logger.info "db" s!"rotation line {i} padding-padding"
  logger.close
  check h (← pathExists (path ++ ".1")) "textlog: generation .1 exists"
  check h (← pathExists (path ++ ".2")) "textlog: generation .2 exists"
  check h (!(← pathExists (path ++ ".3")))
    "textlog: generation .3 does not exist"
  check h ((← fileSizeOrZero path) <= 300)
    "textlog: live file within cap"
  check h ((← fileSizeOrZero (path ++ ".1")) <= 300)
    "textlog: generation .1 within cap"
  let live := linesOf (← readAll path)
  check h (!live.isEmpty) "textlog: live file has lines"
  if !live.isEmpty then
    check h (strContains live[live.length - 1]! "rotation line 39")
      "textlog: newest line is last"
  -- Every surviving line is whole: each generation ends with a
  -- newline, starts with a timestamp, and contains a full
  -- message.
  let mut surviving : Nat := 0
  for suffix in ["", ".1", ".2"] do
    let content ← readAll (path ++ suffix)
    check h (content.endsWith "\n")
      s!"textlog: generation '{suffix}' ends with newline"
    for line in linesOf content do
      surviving := surviving + 1
      check h (hasTimestampPrefix line)
        "textlog: surviving line has timestamp"
      check h (strContains line "rotation line")
        "textlog: surviving line has message"
  check h (surviving < 40) "textlog: old lines were rotated away"
  check h (surviving > 0) "textlog: some lines survive"
  removeQuiet path
  removeQuiet (path ++ ".1")
  removeQuiet (path ++ ".2")

private def singleOversizedLine (h : Harness) : IO Unit := do
  let path ← logPath "oversized.log"
  removeQuiet path
  removeQuiet (path ++ ".1")
  let logger ← TextLog.open
    { file := path, min_level := .debug, max_file_bytes := 50,
      max_files := 2 }
  let big := String.ofList (List.replicate 120 'x')
  logger.info "db" big
  logger.info "db" "second"
  logger.close
  -- The oversized line was written whole into its own
  -- generation rather than truncated or dropped.
  let gen1 ← readAll (path ++ ".1")
  check h (strContains gen1 big) "textlog: oversized line kept whole"
  let live := linesOf (← readAll path)
  checkEq h live.length 1 "textlog: live file holds the second line"
  if live.length == 1 then
    check h (strContains live[0]! "second") "textlog: second line live"
  removeQuiet path
  removeQuiet (path ++ ".1")

private def appendPreservesExistingContent (h : Harness) : IO Unit := do
  let path ← logPath "append.log"
  removeQuiet path
  IO.FS.writeFile ⟨path⟩ "pre-existing line\n"
  let logger ← TextLog.open (settingsFor path)
  logger.info "db" "appended line"
  logger.close
  let lines := linesOf (← readAll path)
  checkEq h lines.length 2 "textlog: append keeps existing line"
  if lines.length == 2 then
    checkEq h lines[0]! "pre-existing line" "textlog: first line intact"
    check h (strContains lines[1]! "appended line")
      "textlog: appended line present"
  removeQuiet path

private def appendAdoptsExistingSize (h : Harness) : IO Unit := do
  let path ← logPath "append-size.log"
  removeQuiet path
  removeQuiet (path ++ ".1")
  -- 180 bytes already on disk; the 200-byte cap leaves room for
  -- nothing, so the first new line must rotate the old content
  -- away instead of appending past the cap.
  let old := String.ofList (List.replicate 179 'x') ++ "\n"
  IO.FS.writeFile ⟨path⟩ old
  checkEq h (← fileSizeOrZero path) 180 "textlog: pre-written size"
  let logger ← TextLog.open
    { file := path, min_level := .debug, max_file_bytes := 200,
      max_files := 2 }
  logger.info "db" "fresh line"
  logger.close
  checkEq h (← fileSizeOrZero (path ++ ".1")) 180
    "textlog: old content rotated to .1"
  let live ← readAll path
  check h (strContains live "fresh line") "textlog: fresh line live"
  check h (!live.contains 'x') "textlog: old content not in live file"
  removeQuiet path
  removeQuiet (path ++ ".1")

private def concurrentLinesNeverInterleave (h : Harness) : IO Unit := do
  let path ← logPath "concurrent.log"
  removeQuiet path
  let logger ← TextLog.open
    { file := path, min_level := .debug,
      max_file_bytes := 64 * 1024 * 1024 }
  let mut tasks : Array (Task (Except IO.Error Unit)) := #[]
  for t in [0:4] do
    tasks := tasks.push (← IO.asTask (do
      for i in [0:250] do
        logger.info "worker" s!"msg-{t}-{i}") Task.Priority.dedicated)
  for task in tasks do
    match ← IO.wait task with
    | .ok () => pure ()
    | .error e => check h false s!"textlog: worker finished ({e})"
  logger.close
  let lines := linesOf (← readAll path)
  checkEq h lines.length 1000 "textlog: all 1000 lines present"
  let mut perThread : Array Nat := #[0, 0, 0, 0]
  for line in lines do
    check h (hasTimestampPrefix line)
      "textlog: concurrent line has timestamp"
    -- Exactly one message per line: a torn line would contain
    -- two (or part of one).
    checkEq h (line.splitOn "msg-").length 2
      "textlog: exactly one message per line"
    let chars := line.toList
    match chars.findIdx? (· == 'g') with
    | none => check h false "textlog: line carries a message"
    | some gi =>
      -- The thread digit follows "msg-" (gi indexes the 'g').
      match chars[gi + 2]? with
      | some c =>
        if c.isDigit then
          let t := c.toNat - '0'.toNat
          if t < 4 then
            perThread := perThread.set! t (perThread[t]! + 1)
      | none => pure ()
  for t in [0:4] do
    checkEq h perThread[t]! 250 s!"textlog: thread {t} wrote 250 lines"
  removeQuiet path

def run (h : Harness) : IO Unit := do
  formatAndContent h
  levelFiltering h
  disabledLoggerIsNoop h
  levelNameParsing h
  rotationKeepsGenerations h
  singleOversizedLine h
  appendPreservesExistingContent h
  appendAdoptsExistingSize h
  concurrentLinesNeverInterleave h

end Test.TextLogTest
