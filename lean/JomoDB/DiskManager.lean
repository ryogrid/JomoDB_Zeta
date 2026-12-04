/-
DiskManager — port of `src/storage/disk_manager.hpp` /
`src/storage/disk_manager.cpp`: owns the DB file, contains no
caching and no policy (01-architecture.md section 1). DB file
access is whole pages at `PageId * 4096`. The WAL lives in its
own segment files and is owned by the log manager; it has not
been part of this class since the Phase 1 migration to the ARIES
log layer (design-mvcc/03).

That is the whole of it: every operation is a delegation to
`File` at the page's offset, and every error is `File`'s error,
propagated unchanged. In particular this class does NOT:

- allocate page ids — allocation is `DbInner`'s, drawing reused
  ids from the free-space map and fresh ids from the meta page's
  `page_count`;
- keep any page accounting — `page_count` lives in the meta
  page, maintained by `DbInner` / checkpoint / recovery;
- grow the file explicitly — a positioned write past EOF extends
  the file, as it does for `File.writeAt`.

See PORTING.md.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.File

namespace JomoDB

/-- The disk manager (the C++ `DiskManager`): the owned DB file
and nothing else. The C++ constructor takes ownership of the
file; here the structure constructor (`DiskManager.mk`, or
`⟨file⟩`) is that constructor — the `File` value is the owned
descriptor. Movability and non-copyability have no counterpart:
a `File` is an `Int32` descriptor in a structure, and ownership
discipline is the caller's, as throughout the port (see the
`File` entry in PORTING.md). -/
structure DiskManager where
  dbFile : File
deriving Inhabited

namespace DiskManager

/-- Reads page `id` (the C++ `read_page`): exactly `kPageSize`
bytes at offset `id * kPageSize`. The C++ fills a caller-owned
span of exactly one page; `File.readAt` returns the bytes as an
owned image of exactly the requested size, with the same
failures — `Error.io` with errno preserved, or an empty
`os_error` on a short read. -/
def readPage (dm : DiskManager) (id : PageId) : IO (Result PageImage) :=
  dm.dbFile.readAt (id * kPageSize.toUInt64) kPageSize

/-- Writes page `id` (the C++ `write_page`): the whole image at
offset `id * kPageSize`. The C++ takes a span of exactly one
page; a `PageImage` is exactly `kPageSize` bytes by the page
layer's contract. Failures are `File.writeAt`'s, unchanged. -/
def writePage (dm : DiskManager) (id : PageId) (data : PageImage) :
    IO (Result Unit) :=
  dm.dbFile.writeAt (id * kPageSize.toUInt64) data

/-- The DB file's durability barrier (the C++ `sync_db`):
`File.sync` (::fsync), errors unchanged. -/
def syncDb (dm : DiskManager) : IO (Result Unit) :=
  dm.dbFile.sync

/-- Closes the DB file (the C++ `close_files`): `File.close`,
idempotent, errors discarded, as there. -/
def closeFiles (dm : DiskManager) : IO Unit :=
  dm.dbFile.close

end DiskManager

end JomoDB
