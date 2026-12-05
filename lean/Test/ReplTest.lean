/-
Port of `tests/repl_test.cpp`: drives the real jomodb-cli
binary over pipes through scripted sessions — the example
session verbatim, persistence across processes, error
behaviour and EOF rollback, a kill smoke test, invocation
failures, and a CRLF session. Because stdin is a pipe, the
client prints no prompt, so the expected transcripts are
exact byte-for-byte stdout. Check-for-check correspondence
with the C++ file, with the adaptations below.

Adaptations:
- The C++ Session (fork/exec + raw fds) maps to
  `IO.Process.spawn` with piped stdin/stdout; the child
  handle's dependent type never crosses a signature — a
  session is exposed to scenarios only as a bundle of
  closures (`SessionOps`) built inside `withSession`.
- Closing the child's stdin (the EOF signal) drops the
  last reference to the stdin handle taken by
  `Child.takeStdin`, held in a reference inside
  `withSession`'s spawn scope so no other binding keeps
  it alive.
- Output is accumulated by a dedicated reader task into a
  byte buffer (the C++ pump loop); `readUntil` polls it
  with a 20 s bound, `finish` drains to EOF and polls
  `tryWait` for up to ~10 s, as in the C++. The pump reads
  ONE byte at a time: this runtime's `Handle.read n` waits
  until n bytes arrive or EOF, so a chunk-sized read would
  not deliver an interactive reply until the child exited
  (verified empirically against both the CLI and /bin/sh);
  the transcripts here are a few hundred bytes, so the
  byte-wise pump costs nothing measurable.
- kill -9 maps to `Child.kill` (SIGTERM; the CLI installs
  no handler, so the observable behaviour — abrupt death,
  no shutdown — is the same; the C++'s WTERMSIG == SIGKILL
  check itself is not ported, following the crash suite's
  established adaptation). What is checked is the
  post-restart database state.
- The spawn plumbing CHECKs (pipe/fork) collapse into one
  spawn-success check per session.
-/
import JomoDB.Api
import Test.Harness

namespace Test.ReplTest

open JomoDB

private def scratch (name : String) : IO String :=
  Test.scratchPath "repl" name

private def cleanup (base : String) : IO Unit :=
  removeDbFiles base

/-- The CLI binary: the sibling of this test binary named
jomodb-cli, else ./jomodb-cli (the C++ `cli_path`). -/
private def cliPath : IO String := do
  let app ← IO.appPath
  let dir : String := match app.parent with
    | some p => if p.toString.isEmpty then "." else p.toString
    | none => "."
  let sibling := dir ++ "/jomodb-cli"
  if ← System.FilePath.pathExists ⟨sibling⟩ then
    return sibling
  return "./jomodb-cli"

/-- What a scenario can do with a running CLI process. -/
private structure SessionOps where
  send : String → IO Unit
  readUntil : String → Nat → IO Bool
  finish : IO Int
  killAndReap : IO Unit
  pending : IO ByteArray

/-- Occurrences of `needle` in `hay` (non-overlapping, as
in the C++ read_until). -/
private def countOccurrences (hay needle : ByteArray) : Nat :=
  if needle.size == 0 then 0
  else Id.run do
    let mut count := 0
    let mut pos := 0
    while pos + needle.size <= hay.size do
      if hay.extract pos (pos + needle.size) == needle then
        count := count + 1
        pos := pos + needle.size
      else
        pos := pos + 1
    return count

/-- Spawns the CLI on `db` and runs `body` with the session
operations; false when the spawn itself failed. -/
private def withSession (cli db : String)
    (body : SessionOps → IO Unit) : IO Bool := do
  try
    let spawned ← IO.Process.spawn
      { cmd := cli, args := #[db], stdin := .piped,
        stdout := .piped, stderr := .inherit }
    -- The stdin handle lives only inside this inner scope
    -- (and the reference it fills), so clearing the
    -- reference later is the close that signals EOF.
    let parts ← do
      let (stdin, child) ← spawned.takeStdin
      let stdinRef ← IO.mkRef (some stdin)
      pure (stdinRef, child)
    let (stdinRef, child) := parts
    let pendingRef ← IO.mkRef ByteArray.empty
    let eofRef ← IO.mkRef false
    let _ ← IO.asTask (prio := .dedicated) do
      let mut eof := false
      while !eof do
        let chunk ← child.stdout.read 1
        if chunk.size == 0 then
          eofRef.set true
          eof := true
        else
          pendingRef.modify (· ++ chunk)
    let ops : SessionOps :=
      { send := fun text => do
          if let some hd ← stdinRef.get then
            hd.write text.toUTF8
            hd.flush
        readUntil := fun needle count => do
          let needleB := needle.toUTF8
          let deadline := (← IO.monoMsNow) + 20000
          let mut result := false
          let mut done := false
          while !done do
            if countOccurrences (← pendingRef.get) needleB >=
                count then
              result := true
              done := true
            else if ← eofRef.get then
              done := true
            else if (← IO.monoMsNow) >= deadline then
              done := true
            else
              IO.sleep 5
          return result
        finish := do
          stdinRef.set none
          let deadline := (← IO.monoMsNow) + 20000
          while !(← eofRef.get) &&
              (← IO.monoMsNow) < deadline do
            IO.sleep 5
          let mut status : Int := -1
          let mut exited := false
          let mut waited := 0
          while !exited && waited < 200 do
            match ← child.tryWait with
            | some code =>
              status := (code.toNat : Int)
              exited := true
            | none =>
              IO.sleep 50
              waited := waited + 1
          if !exited then
            child.kill
            let _ ← child.wait
          return status
        killAndReap := do
          child.kill
          let _ ← child.wait
          stdinRef.set none
        pending := pendingRef.get }
    body ops
    return true
  catch _ =>
    return false

private def checkTranscript (h : Harness) (scenario : String)
    (actual : ByteArray) (expected : String) : IO Unit := do
  h.checks.modify (· + 1)
  if actual != expected.toUTF8 then
    h.failures.modify (· + 1)
    IO.eprintln
      s!"FAIL {scenario}: transcript mismatch\n--- expected ---\n{expected}--- actual ---\n{String.fromUTF8! actual}---"

/-- Scenarios 1+2: the example session verbatim, then a
second process on the same file. -/
private def exampleAndPersistence (h : Harness)
    (cli : String) : IO Unit := do
  let db ← scratch "example"
  cleanup db
  check h (← withSession cli db fun s => do
    s.send
      ("begin\n" ++
       "put apple red\n" ++
       "put banana yellow\n" ++
       "put cherry dark red\n" ++
       "get apple\n" ++
       "scan a c\n" ++
       "commit\n" ++
       "begin\n" ++
       "del banana\n" ++
       "scan\n" ++
       "rollback\n" ++
       "begin\n" ++
       "get banana\n" ++
       "commit\n" ++
       "quit\n")
    checkEq h (← s.finish) 0 "example: exit status"
    checkTranscript h "example session" (← s.pending)
      ("JomoDB REPL — opened " ++ db ++ " (created)\n" ++
       "ok\n" ++
       "ok\n" ++
       "ok\n" ++
       "ok\n" ++
       "red\n" ++
       "apple = red\n" ++
       "banana = yellow\n" ++
       "(2 entries)\n" ++
       "ok\n" ++
       "ok\n" ++
       "ok\n" ++
       "apple = red\n" ++
       "cherry = dark red\n" ++
       "(2 entries)\n" ++
       "ok\n" ++
       "ok\n" ++
       "yellow\n" ++
       "ok\n" ++
       "bye\n")) "example: spawn"
  check h (← withSession cli db fun s => do
    s.send
      ("begin\n" ++
       "get apple\n" ++
       "get cherry\n" ++
       "scan b\n" ++
       "scan\n" ++
       "commit\n" ++
       "quit\n")
    checkEq h (← s.finish) 0 "persistence: exit status"
    checkTranscript h "persistence" (← s.pending)
      ("JomoDB REPL — opened " ++ db ++ " (recovered)\n" ++
       "ok\n" ++
       "red\n" ++
       "dark red\n" ++
       "banana = yellow\n" ++
       "cherry = dark red\n" ++
       "(2 entries)\n" ++
       "apple = red\n" ++
       "banana = yellow\n" ++
       "cherry = dark red\n" ++
       "(3 entries)\n" ++
       "ok\n" ++
       "bye\n")) "persistence: spawn"
  cleanup db

/-- Scenario 3: error behaviour, then EOF with a
transaction active (rolled back before exit). -/
private def errorsAndEof (h : Harness) (cli : String) :
    IO Unit := do
  let db ← scratch "errors"
  cleanup db
  let bigKey := String.ofList (List.replicate 1025 'k')
  let bigValue := String.ofList (List.replicate 5000 'v')
  check h (← withSession cli db fun s => do
    s.send
      ("put x y\n" ++
       "get x\n" ++
       "commit\n" ++
       "rollback\n" ++
       "begin\n" ++
       "begin\n" ++
       "get nosuch\n" ++
       "del nosuch\n" ++
       "bogus cmd\n" ++
       "put\n" ++
       "get\n" ++
       "del\n" ++
       "scan q z\n" ++
       "\n")
    s.send ("put " ++ bigKey ++ " v\n")
    s.send ("put bigval " ++ bigValue ++ "\n")
    s.send
      ("put marker alive\n" ++
       "commit\n" ++
       "begin\n" ++
       "put temp ephemeral\n")
    checkEq h (← s.finish) 0 "errors: exit status"
    checkTranscript h "errors and EOF" (← s.pending)
      ("JomoDB REPL — opened " ++ db ++ " (created)\n" ++
       "error: no active transaction (use 'begin')\n" ++
       "error: no active transaction (use 'begin')\n" ++
       "error: no active transaction (use 'begin')\n" ++
       "error: no active transaction (use 'begin')\n" ++
       "ok\n" ++
       "error: transaction already active\n" ++
       "(not found)\n" ++
       "(not found)\n" ++
       "error: unknown command 'bogus'\n" ++
       "error: usage: put <key> <value...>\n" ++
       "error: usage: get <key>\n" ++
       "error: usage: del <key>\n" ++
       "(0 entries)\n" ++
       "ok\n" ++
       "ok\n" ++
       "ok\n" ++
       "ok\n" ++
       "ok\n" ++
       "ok\n" ++
       "bye\n")) "errors: spawn"
  check h (← withSession cli db fun s => do
    s.send "begin\nget marker\nget temp\ncommit\nquit\n"
    checkEq h (← s.finish) 0 "eof-rollback: exit status"
    checkTranscript h "EOF rollback" (← s.pending)
      ("JomoDB REPL — opened " ++ db ++ " (recovered)\n" ++
       "ok\n" ++
       "alive\n" ++
       "(not found)\n" ++
       "ok\n" ++
       "bye\n")) "eof-rollback: spawn"
  cleanup db

/-- Scenario 4: kill between put and commit; a restart
shows the uncommitted change absent and the previously
committed data intact. -/
private def kill9Smoke (h : Harness) (cli : String) :
    IO Unit := do
  let db ← scratch "kill9"
  cleanup db
  check h (← withSession cli db fun s => do
    s.send "begin\nput keep committed\ncommit\nquit\n"
    checkEq h (← s.finish) 0 "kill9 setup: exit status"
    checkTranscript h "kill9 setup" (← s.pending)
      ("JomoDB REPL — opened " ++ db ++ " (created)\n" ++
       "ok\nok\nok\nbye\n")) "kill9 setup: spawn"
  check h (← withSession cli db fun s => do
    s.send "begin\n"
    check h (← s.readUntil "ok\n" 1) "kill9: begin ack"
    s.send "put ghost uncommitted\n"
    check h (← s.readUntil "ok\n" 2) "kill9: put ack"
    s.killAndReap) "kill9 victim: spawn"
  check h (← withSession cli db fun s => do
    s.send
      ("begin\n" ++
       "get ghost\n" ++
       "get keep\n" ++
       "scan\n" ++
       "commit\n" ++
       "quit\n")
    checkEq h (← s.finish) 0 "kill9 restart: exit status"
    checkTranscript h "kill9 restart" (← s.pending)
      ("JomoDB REPL — opened " ++ db ++ " (recovered)\n" ++
       "ok\n" ++
       "(not found)\n" ++
       "committed\n" ++
       "keep = committed\n" ++
       "(1 entries)\n" ++
       "ok\n" ++
       "bye\n")) "kill9 restart: spawn"
  cleanup db

/-- Runs the CLI with the given arguments and /dev/null
stdio; its exit code, or -1 when it did not exit
normally. -/
private def runSilent (cli : String) (args : Array String) :
    IO Int := do
  try
    let child ← IO.Process.spawn
      { cmd := cli, args := args, stdin := .null,
        stdout := .null, stderr := .null }
    let code ← child.wait
    return (code.toNat : Int)
  catch _ =>
    return -1

/-- Scenario 5: invocation failures exit 1 without a
session. -/
private def invocationFailures (h : Harness) (cli : String) :
    IO Unit := do
  checkEq h (← runSilent cli #[]) 1 "invocation: no argument"
  checkEq h (← runSilent cli #["/nonexistent-dir/db.db"]) 1
    "invocation: unopenable path"

/-- Scenario 6: a CRLF-scripted session behaves exactly
like the LF one. -/
private def crlfSession (h : Harness) (cli : String) :
    IO Unit := do
  let db ← scratch "crlf"
  cleanup db
  check h (← withSession cli db fun s => do
    s.send
      ("begin\r\n" ++
       "put crlf works\r\n" ++
       "get crlf\r\n" ++
       "commit\r\n" ++
       "quit\r\n")
    checkEq h (← s.finish) 0 "crlf: exit status"
    checkTranscript h "CRLF session" (← s.pending)
      ("JomoDB REPL — opened " ++ db ++ " (created)\n" ++
       "ok\n" ++
       "ok\n" ++
       "works\n" ++
       "ok\n" ++
       "bye\n")) "crlf: spawn"
  cleanup db

def runReplTest (h : Harness) : IO Unit := do
  let cli ← cliPath
  exampleAndPersistence h cli
  errorsAndEof h cli
  kill9Smoke h cli
  invocationFailures h cli
  crlfSession h cli

end Test.ReplTest
