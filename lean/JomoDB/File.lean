/-
File — port of `src/storage/file.hpp` / `src/storage/file.cpp`:
the disk layer's RAII file class (01-architecture.md section 7,
decision D2), owning one POSIX file descriptor.

Lean's `IO.FS.Handle` offers neither positioned I/O (there is no
seek) nor `fsync`, so — exactly as the C++ confines the platform C
interface to this one class — the port confines it to the small C
shim in `native/posix_io.c`, bound below. The operations are the
same system calls with the same semantics: positioned reads and
writes that loop until the whole span is transferred, the
`::fsync` / `::fdatasync` durability barriers the WAL rule rests
on, and `errno` preserved in `ErrorState.os_error` on failure.
The C++ `sync_fd` has a Darwin branch (`F_FULLFSYNC`); the port's
target is Linux, where the shim calls `::fsync` / `::fdatasync`
directly, as the C++ does there. See PORTING.md.
-/
import JomoDB.Api

namespace JomoDB

-- The shim bindings (native/posix_io.c). Fallible operations
-- return the errno (0 = success) next to their result.

/-- `(fd, errno)`; fd = -1 on failure. -/
@[extern "jomo_posix_open"]
opaque posixOpen (path : @& String) (flags mode : Int32) : IO (Int32 × Int32)

@[extern "jomo_posix_close"]
opaque posixClose (fd : Int32) : IO Unit

/-- `(bytes read, errno)`; the array is short exactly at EOF. -/
@[extern "jomo_posix_pread"]
opaque posixPread (fd : Int32) (offset count : UInt64) :
    IO (ByteArray × Int32)

/-- `(bytes written, errno)`. -/
@[extern "jomo_posix_pwrite"]
opaque posixPwrite (fd : Int32) (offset : UInt64) (data : @& ByteArray) :
    IO (UInt64 × Int32)

/-- `errno`; `dataOnly` selects ::fdatasync. -/
@[extern "jomo_posix_fsync"]
opaque posixFsync (fd : Int32) (dataOnly : Bool) : IO Int32

/-- `(size, errno)`. -/
@[extern "jomo_posix_fsize"]
opaque posixFsize (fd : Int32) : IO (UInt64 × Int32)

/-- `errno` of ::rename. -/
@[extern "jomo_posix_rename"]
opaque posixRename (oldPath newPath : @& String) : IO Int32

/-- `errno` of opening a directory and fsyncing it. -/
@[extern "jomo_posix_sync_dir"]
opaque posixSyncDir (path : @& String) : IO Int32

/-- `errno`; caps RLIMIT_FSIZE (test fault injection — see
`capFileSize`). -/
@[extern "jomo_posix_cap_fsize"]
opaque posixCapFsize (cap : UInt64) : IO Int32

/-- `errno`; restores the limit saved by `posixCapFsize`. -/
@[extern "jomo_posix_restore_fsize"]
opaque posixRestoreFsize : IO Int32

/-- `::isatty(fd)`: true iff the descriptor refers to a terminal.
Used by the REPL (`Cli/Main.lean`) for its prompt decision,
exactly as `src/cli/main.cpp` uses `::isatty(STDIN_FILENO)`. -/
@[extern "jomo_posix_isatty"]
opaque posixIsatty (fd : Int32) : IO Bool

/-- ::open flag constants (Linux values; the port's target
platform, as in the C++ per D16). -/
def oRdOnly : Int32 := 0
def oWrOnly : Int32 := 1
def oRdWr : Int32 := 2
def oCreat : Int32 := 64
def oTrunc : Int32 := 512
def oAppend : Int32 := 1024

/-- `Error.io` with the errno preserved (the C++
`ErrorState{Error::Io, errno_code()}`). -/
private def ioErrno (errno : Int32) : ErrorState :=
  { error := .io, os_error := some errno.toInt }

/-- `Error.io` with an empty `os_error` (the C++
`ErrorState{Error::Io}`): the short-read and zero-progress-write
failures, which have no errno behind them. -/
private def ioEmpty : ErrorState := { error := .io, os_error := none }

/-- An owned POSIX file descriptor (the C++ `File`). `close` is
explicit and idempotent; a descriptor never closed explicitly is
released by the OS at process exit (Lean has no destructor to run
the C++ RAII close — the Db close protocol closes its files
explicitly, as do the tests). -/
structure File where
  fd : Int32 := -1
  deriving Inhabited

namespace File

/-- Opens `path` with ::open `flags` (mode 0644 when creating).
Failures are `Error.io` with errno preserved. -/
def «open» (path : String) (flags : Int32) : IO (Result File) := do
  let (fd, err) ← posixOpen path flags 0o644
  if fd < 0 then
    return .error (ioErrno err)
  return .ok { fd }

def isOpen (f : File) : Bool := f.fd >= 0

/-- Idempotent; errors are discarded (a destructor cannot report —
and neither can this, matching the C++ `close`). -/
def close (f : File) : IO Unit := do
  if f.fd >= 0 then posixClose f.fd

/-- Positioned read of exactly `count` bytes at `offset`. A short
read (EOF before the span is full) is `Error.io` with an empty
os_error, as in the C++: the callers that read pages have already
established the file is large enough, so a short read means the
file shrank under us — a storage-level failure rather than
corruption of a page that was actually read. -/
def readAt (f : File) (offset : UInt64) (count : Nat) :
    IO (Result ByteArray) := do
  let (bytes, err) ← posixPread f.fd offset count.toUInt64
  if err != 0 then
    return .error (ioErrno err)
  if bytes.size < count then
    return .error ioEmpty
  return .ok bytes

/-- Positioned write of the whole array at `offset`. A write that
makes no progress is `Error.io` with an empty os_error, as in the
C++. -/
def writeAt (f : File) (offset : UInt64) (data : ByteArray) :
    IO (Result Unit) := do
  let (written, err) ← posixPwrite f.fd offset data
  if err != 0 then
    return .error (ioErrno err)
  if written < data.size.toUInt64 then
    return .error ioEmpty
  return .ok ()

/-- ::fsync: the durability barrier — the point at which written
bytes reach stable storage. -/
def sync (f : File) : IO (Result Unit) := do
  let err ← posixFsync f.fd false
  if err != 0 then return .error (ioErrno err)
  return .ok ()

/-- ::fdatasync: the same barrier for the file's data (and the
metadata needed to read it back). -/
def syncData (f : File) : IO (Result Unit) := do
  let err ← posixFsync f.fd true
  if err != 0 then return .error (ioErrno err)
  return .ok ()

/-- ::fstat file size. -/
def size (f : File) : IO (Result UInt64) := do
  let (sz, err) ← posixFsize f.fd
  if err != 0 then return .error (ioErrno err)
  return .ok sz

end File

/-- Atomically rename `oldPath` over `newPath` (::rename), for the
D8(b) rebuild swap. -/
def renameFile (oldPath newPath : String) : IO (Result Unit) := do
  let err ← posixRename oldPath newPath
  if err != 0 then return .error (ioErrno err)
  return .ok ()

/-- Test-only fault injection, mirroring the C++ test technique:
cap the process file-size limit (RLIMIT_FSIZE) at `cap` bytes,
with SIGXFSZ ignored so an over-limit write fails with EFBIG
instead of killing the process. `restoreFileSize` undoes the cap
and must be called immediately after the faulted operation, as
the C++ tests do. -/
def capFileSize (cap : UInt64) : IO (Result Unit) := do
  let err ← posixCapFsize cap
  if err != 0 then return .error (ioErrno err)
  return .ok ()

/-- Undoes `capFileSize`. -/
def restoreFileSize : IO (Result Unit) := do
  let err ← posixRestoreFsize
  if err != 0 then return .error (ioErrno err)
  return .ok ()

/-- Fsync the directory containing `path` (D8(b) step 4: the
rename is durable once the directory is synced). -/
def syncParentDir (path : String) : IO (Result Unit) := do
  let dir := match (System.FilePath.mk path).parent with
    | some p => p.toString
    | none => "."
  let dir := if dir.isEmpty then "." else dir
  let err ← posixSyncDir dir
  if err != 0 then return .error (ioErrno err)
  return .ok ()

end JomoDB
