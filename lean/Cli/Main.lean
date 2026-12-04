/-
jomodb-cli — the JomoDB REPL client (jomodb-design/08-client-repl.md);
port of `src/cli/main.cpp`.

A single-threaded read-eval-print loop holding at most one Db and
at most one active Tx. Line input is Lean's `IO.FS.Stream.getLine`
(the C++ uses plain `std::getline`; decision D7's std-only
constraint has its Lean analogue in using only core IO). The
prompt is shown only when stdin is a terminal, so scripted input
over a pipe — how the end-to-end tests drive the client —
produces clean output.

The session's transaction is carried as `Tx.BeginParts` (a
`Type` value) and the `Tx` handle is assembled with
`Tx.ofParts` at each use — the port's Type-1 handle split, as
at every other call site; the assembled handle is a pure record
over the same state reference, so this is the C++'s one handle
in every observable respect.
-/

import JomoDB

open JomoDB

/-- The text printed after the bracketed enumerator name when a
library call fails (08 section 3). Only the TxAborted wording is
fixed by the design; the rest are short descriptions of the
code. -/
def errorMessage : Error → String
  | .notFound => "not found"
  | .txAborted => "transaction aborted and rolled back"
  | .txNotActive => "transaction is not active"
  | .dbClosed => "database is closed"
  | .invalidArgument => "invalid argument"
  | .keyTooLarge => "key too large"
  | .valueTooLarge => "value too large"
  | .bufferFull => "buffer pool full; transaction aborted and rolled back"
  | .io => "I/O error"
  | .corrupt => "database is corrupt"

/-- Writes text to stdout as its UTF-8 bytes (the C++ writes to
`std::cout`; output is flushed once per loop iteration, before
the next line is read, exactly where the C++ flushes). -/
def outText (s : String) : IO Unit := do
  (← IO.getStdout).write s.toUTF8

/-- Writes one line of text to stdout. -/
def outLine (s : String) : IO Unit :=
  outText (s ++ "\n")

/-- Writes raw bytes to stdout (entry keys and values are byte
strings, printed verbatim as the C++ prints them). -/
def outBytes (b : ByteArray) : IO Unit := do
  (← IO.getStdout).write b

/-- Flushes stdout (the C++'s per-iteration `std::cout <<
std::flush`, so a scripted driver sees each response before the
loop blocks waiting for the next line). -/
def flushOut : IO Unit := do
  (← IO.getStdout).flush

/-- Writes one line to stderr (usage and open failures). -/
def errLine (s : String) : IO Unit := do
  let stderr ← IO.getStderr
  stderr.write (s ++ "\n").toUTF8
  stderr.flush

/-- `[Name] message` for a failed library call, on stdout. -/
def printError (e : Error) : IO Unit :=
  outLine s!"[{errorName e}] {errorMessage e}"

/-- Whether an error returned by a Tx method ends the transaction
(07 section 3): success and NotFound leave it alive, and the
argument-validation errors are detected before any change is
made, so they leave it active and untouched; every other error
means the transaction was aborted and rolled back. -/
def finishesTransaction : Error → Bool
  | .notFound | .invalidArgument | .keyTooLarge | .valueTooLarge => false
  | _ => true

/-- The token separators of the C++'s `take_token`: space and
tab. -/
def isSep (c : Char) : Bool :=
  c == ' ' || c == '\t'

/-- Splits off the first whitespace-delimited token of the line
and returns it with the remainder of the line (as characters),
advanced past the token and any following separators, so the
remainder is the rest of the line verbatim (for put, that
remainder is the value, spaces included). -/
def takeToken (cs : List Char) : String × List Char :=
  let cs := cs.dropWhile isSep
  let (tok, rest) := cs.span (fun c => !isSep c)
  (String.ofList tok, rest.dropWhile isSep)

/-- Strips the end-of-line markers from a line read with
`getLine`: Lean's `getLine` keeps the trailing `'\n'` that
`std::getline` discards, and — like the C++ — one trailing
`'\r'` is tolerated so CRLF-scripted input behaves exactly like
LF input. -/
def stripEol (cs : List Char) : List Char :=
  let strip (c : Char) (l : List Char) : List Char :=
    match l.reverse with
    | x :: xs => if x == c then xs.reverse else l
    | [] => l
  strip '\r' (strip '\n' cs)

/-- The session's transaction state: the `Tx.BeginParts` of the
active transaction, if any (see the module header). -/
abbrev SessionTx := Option Tx.BeginParts

/-- Assembles the `Tx` handle for a command from the session
state. -/
def sessionTx (db : Db) (parts : Tx.BeginParts) : Tx :=
  Tx.ofParts db.txDb parts

/-- What the loop does after a command: continue with the
(possibly changed) transaction state, or end the session. -/
inductive Step where
  | cont (tx : SessionTx)
  | quit

/-- Prints a Tx operation's error and drops the handle when the
error finished the transaction (07 section 3); dropping the
handle is the port's explicit `Tx.destroy`, the C++ handle
destructor's counterpart. Returns the transaction state after
the command. -/
def reportTxError (db : Db) (parts : Tx.BeginParts) (e : Error) :
    IO SessionTx := do
  printError e
  if finishesTransaction e then
    (sessionTx db parts).destroy
    return none
  else
    return some parts

def doBegin (db : Db) (tx : SessionTx) : IO SessionTx := do
  match tx with
  | some _ =>
    outLine "error: transaction already active"
    return tx
  | none =>
    match ← db.begin with
    | .error e =>
      printError e.error
      return none
    | .ok parts =>
      outLine "ok"
      return some parts

def doPut (db : Db) (parts : Tx.BeginParts) (rest : List Char) :
    IO SessionTx := do
  let (key, rest) := takeToken rest
  if key.isEmpty then
    outLine "error: usage: put <key> <value...>"
    return some parts
  -- Everything after the key is the value (08 section 3).
  let value := String.ofList rest
  match ← (sessionTx db parts).put key.toUTF8 value.toUTF8 with
  | .ok () =>
    outLine "ok"
    return some parts
  | .error e => reportTxError db parts e.error

def doGet (db : Db) (parts : Tx.BeginParts) (rest : List Char) :
    IO SessionTx := do
  let (key, _) := takeToken rest
  if key.isEmpty then
    outLine "error: usage: get <key>"
    return some parts
  match ← (sessionTx db parts).get key.toUTF8 with
  | .ok value =>
    outBytes value
    outText "\n"
    return some parts
  | .error e =>
    if e.error == .notFound then
      outLine "(not found)"
      return some parts
    else
      reportTxError db parts e.error

def doDel (db : Db) (parts : Tx.BeginParts) (rest : List Char) :
    IO SessionTx := do
  let (key, _) := takeToken rest
  if key.isEmpty then
    outLine "error: usage: del <key>"
    return some parts
  match ← (sessionTx db parts).delete_ key.toUTF8 with
  | .ok () =>
    outLine "ok"
    return some parts
  | .error e =>
    if e.error == .notFound then
      outLine "(not found)"
      return some parts
    else
      reportTxError db parts e.error

def doScan (db : Db) (parts : Tx.BeginParts) (rest : List Char) :
    IO SessionTx := do
  -- scan, scan <start>, or scan <start> <end> (08 section 3);
  -- empty bounds are the API's open-ended forms.
  let (start, rest) := takeToken rest
  let (finish, _) := takeToken rest
  match ← (sessionTx db parts).scanRange start.toUTF8 finish.toUTF8 with
  | .error e => reportTxError db parts e.error
  | .ok entries =>
    for entry in entries do
      outBytes entry.key
      outText " = "
      outBytes entry.value
      outText "\n"
    outLine s!"({entries.size} entries)"
    return some parts

def doCommit (db : Db) (tx : SessionTx) : IO SessionTx := do
  match tx with
  | none =>
    outLine "error: no active transaction (use 'begin')"
    return none
  | some parts =>
    let handle := sessionTx db parts
    let result ← handle.commit
    handle.destroy  -- commit ends the transaction either way
    match result with
    | .ok () => outLine "ok"
    | .error e => printError e.error
    return none

def doRollback (db : Db) (tx : SessionTx) : IO SessionTx := do
  match tx with
  | none =>
    outLine "error: no active transaction (use 'begin')"
    return none
  | some parts =>
    let handle := sessionTx db parts
    let result ← handle.rollback
    handle.destroy  -- rollback ends the transaction either way
    match result with
    | .ok () => outLine "ok"
    | .error e => printError e.error
    return none

def printHelp : IO Unit := do
  outText "commands:\n"
  outText "  begin              start a transaction\n"
  outText "  put <key> <value>  insert or overwrite an entry (the value may contain spaces)\n"
  outText "  get <key>          print an entry's value\n"
  outText "  del <key>          delete an entry\n"
  outText "  scan [start] [end] list entries with start <= key < end\n"
  outText "  commit             commit the active transaction\n"
  outText "  rollback           roll back the active transaction\n"
  outText "  help               print this list\n"
  outText "  quit               roll back any active transaction and exit\n"

/-- Runs one input line; `Step.quit` ends the session (quit /
exit). -/
def dispatch (db : Db) (tx : SessionTx) (line : List Char) :
    IO Step := do
  let (cmd, rest) := takeToken line
  if cmd.isEmpty then
    return .cont tx  -- blank line
  match cmd with
  | "quit" | "exit" => return .quit
  | "help" =>
    printHelp
    return .cont tx
  | "begin" => return .cont (← doBegin db tx)
  | "commit" => return .cont (← doCommit db tx)
  | "rollback" => return .cont (← doRollback db tx)
  | "put" | "get" | "del" | "scan" =>
    match tx with
    | none =>
      outLine "error: no active transaction (use 'begin')"
      return .cont none
    | some parts =>
      match cmd with
      | "put" => return .cont (← doPut db parts rest)
      | "get" => return .cont (← doGet db parts rest)
      | "del" => return .cont (← doDel db parts rest)
      | _ => return .cont (← doScan db parts rest)
  | _ =>
    outLine s!"error: unknown command '{cmd}'"
    return .cont tx

/-- The read-eval-print loop: runs until quit/exit or EOF and
returns the transaction state at that point (the caller rolls
it back as part of the session shutdown). -/
partial def replLoop (db : Db) (stdin : IO.FS.Stream)
    (interactive : Bool) : SessionTx → IO SessionTx
  | tx => do
    if interactive then
      outText "jomodb> "
    -- Flush so a scripted driver sees each response before the
    -- loop blocks waiting for the next line.
    flushOut
    let line ← stdin.getLine
    if line.isEmpty then
      return tx  -- EOF
    match ← dispatch db tx (stripEol line.toList) with
    | .quit => return tx
    | .cont tx => replLoop db stdin interactive tx

/-- Session end (quit / EOF): explicitly roll back any active
transaction, then shut the Db down gracefully (which leaves a
CHECKPOINT record in the WAL and closes the files, 08
section 3), then run the destructor's best-effort close
fallback, exactly the C++ handle's end-of-life sequence. The
calls print nothing, so session transcripts are unchanged. -/
def shutdownSession (db : Db) (tx : SessionTx) : IO Unit := do
  match tx with
  | some parts =>
    let handle := sessionTx db parts
    let _ ← handle.rollback
    handle.destroy
  | none => pure ()
  let _ ← db.shutdown
  db.destroy

def runRepl (db : Db) : IO Unit := do
  let stdin ← IO.getStdin
  let interactive ← posixIsatty 0
  let tx ← replLoop db stdin interactive none
  shutdownSession db tx
  outLine "bye"
  flushOut

def main (args : List String) : IO UInt32 := do
  -- jomodb-cli [--config <file>] <dbfile>
  -- --config names the configuration file the open reads
  -- (00-overview.md section 4.2); without it, the open
  -- discovers `<dbfile>.conf` next to the database, or falls
  -- back to the compiled-in defaults.
  let parsed : Option (String × String) :=
    match args with
    | [path] => some ("", path)
    | ["--config", config, path] => some (config, path)
    | _ => none
  match parsed with
  | none =>
    errLine "usage: jomodb-cli [--config <file>] <dbfile>"
    return 1
  | some (configPath, path) =>
    -- Db::open creates the database iff the file does not exist
    -- (07 section 1), so existence beforehand decides the banner.
    let existed ← System.FilePath.pathExists path
    let options : Options := { Options.defaults with
                               config_path := configPath }
    match ← Db.openWithOptions path options with
    | .error e =>
      errLine s!"jomodb-cli: cannot open '{path}': [{errorName e.error}] {errorMessage e.error}"
      return 1
    | .ok db =>
      outText s!"JomoDB REPL — opened {path}{if existed then " (recovered)" else " (created)"}\n"
      runRepl db
      return 0
