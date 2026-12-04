/-
Port of `tests/disk_test.cpp`: the File class and the disk
manager's page I/O. (The disk manager's raw WAL primitives are
gone: the WAL lives in its own segment files under the log
manager, design-mvcc/03 section 5.) Check-for-check
correspondence with the C++ file.

Adaptation: the C++ checks `!f.is_open()` after `close()`. The
port's `File` is an immutable descriptor value — `close` cannot
change what `isOpen` reports for it — so closedness is checked
observably instead: a read on the closed descriptor fails with
Io (EBADF), which is the same fact from the outside.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.DiskManager
import Test.Harness

namespace Test.DiskTest

open JomoDB

private def scratchPath (name : String) : IO String :=
  Test.scratchPath "disk" name

private def cleanup (base : String) : IO Unit := removeDbFiles base

private def fileBasics (h : Harness) : IO Unit := do
  let path ← scratchPath "file"
  removeQuiet path
  match ← File.open path (oRdWr ||| oCreat ||| oTrunc) with
  | .error e => check h false s!"disk: file open ({e.error})"
  | .ok f => do
    check h true "disk: file open"
    let payload := bytesOf "hello, positioned world"
    match ← f.writeAt 100 payload with
    | .ok () => check h true "disk: write_at"
    | .error _ => check h false "disk: write_at"
    match ← f.size with
    | .ok sz =>
      checkEq h sz (100 + payload.size).toUInt64 "disk: size after write"
    | .error _ => check h false "disk: size after write"
    match ← f.readAt 100 payload.size with
    | .ok out => checkBytes h out payload "disk: read back"
    | .error _ => check h false "disk: read back"
    match ← f.sync with
    | .ok () => check h true "disk: sync"
    | .error _ => check h false "disk: sync"
    match ← f.syncData with
    | .ok () => check h true "disk: sync_data"
    | .error _ => check h false "disk: sync_data"
    -- Reading past the end is a short read: an Io error.
    match ← f.readAt 0 4096 with
    | .ok _ => check h false "disk: short read is Io"
    | .error e => checkEq h e.error Error.io "disk: short read is Io"
    f.close
    -- Closed, observably: a read on the descriptor now fails
    -- (see the header note for why this replaces `!is_open()`).
    match ← f.readAt 0 1 with
    | .ok _ => check h false "disk: closed file read fails"
    | .error e =>
      checkEq h e.error Error.io "disk: closed file read fails"
    f.close  -- idempotent
    removeQuiet path

private def diskManagerPages (h : Harness) : IO Unit := do
  let base ← scratchPath "dm"
  cleanup base
  match ← File.open base (oRdWr ||| oCreat ||| oTrunc) with
  | .error e => check h false s!"disk: dm file open ({e.error})"
  | .ok file => do
    check h true "disk: dm file open"
    let disk : DiskManager := ⟨file⟩
    -- Page write/read round-trip at page granularity.
    let mut image := zeroPage
    for i in [0:kPageSize] do
      image := image.set! i (i % 251).toUInt8
    match ← disk.writePage 3 image with
    | .ok () => check h true "disk: write page 3"
    | .error _ => check h false "disk: write page 3"
    match ← disk.readPage 3 with
    | .ok back => checkBytes h back image "disk: page 3 round-trip"
    | .error _ => check h false "disk: page 3 round-trip"
    match ← disk.syncDb with
    | .ok () => check h true "disk: sync_db"
    | .error _ => check h false "disk: sync_db"
    disk.closeFiles
    cleanup base

def run (h : Harness) : IO Unit := do
  fileBasics h
  diskManagerPages h

end Test.DiskTest
