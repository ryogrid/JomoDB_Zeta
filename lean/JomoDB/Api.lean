/-
Api — the public surface types of `include/jomodb/jomodb.hpp`.

The header is the whole public API of the library: the error
taxonomy and the `std::expected` return style (07-public-api.md
section 3), the open-time `Options` (decision D4), the `Entry`
element of a `scan_range` result, the public constants, and the
handle classes `Db`, `Tx`, and the three stream classes of the
streaming API (design-mvcc/08).

This module carries everything in the header that does not depend
on the internal state types (`DbInner`, `TxState`, and the stream
state structs, all forward-declared in the header and defined by
the implementation). The handle classes themselves are NOT
declared here: a C++ handle is exactly a `shared_ptr<DbInner>`
(plus, for `Tx` and the streams, a `unique_ptr` to its state
struct), so there is no part of them to declare before `DbInner`
exists. They land with the modules that define that state — `Db`
in `JomoDB/Open.lean` (over `openDatabase` there: `Db.lean`
cannot import the open procedures that import it), `Tx` in
`JomoDB/Tx.lean`, the stream classes in `JomoDB/Stream.lean`
(Phases 6, 8, and 9) — and their operations return the
`Result` type defined below. See PORTING.md.

Representation notes (PORTING.md has the full entries):

- Keys and values are `ByteArray`. The C++ spells keys as
  `std::string` / `std::string_view` and values as
  `std::span<const std::byte>` / `std::vector<std::byte>`, all of
  which hold arbitrary bytes — keys in particular have no UTF-8
  requirement (design-mvcc/01 section 3.3) — while a Lean `String`
  is UTF-8 and cannot. Operation parameters and results follow
  the same rule when they land: key and value spans are
  `ByteArray`, and a `scan_range` result (`std::vector<Entry>`)
  is an `Array Entry`.
- The size limits in force for a database come from the loaded
  `Config` (`storage_max_key_bytes` / `storage_max_value_bytes`);
  the constants below state only the compiled-in defaults, as in
  the header.
-/

namespace JomoDB

-- ------------------------------------------------------------------
-- Public constants
-- ------------------------------------------------------------------

/-- Library version, major component (C++ `kVersionMajor`). -/
def kVersionMajor : Int := 0

/-- Library version, minor component (C++ `kVersionMinor`). -/
def kVersionMinor : Int := 1

/-- API-contract size limit for keys: the compiled-in default of
the configured maximum `storage.max_key_bytes` (design-mvcc/01
section 3.3, design-mvcc/06 section 1.1). 10 GiB. A configuration
file overrides the operative limit at open time, so this constant
states the default, not the limit in force for any particular
database. -/
def kMaxKeySize : UInt64 := 10737418240

/-- API-contract size limit for values: the compiled-in default
of the configured maximum `storage.max_value_bytes`
(design-mvcc/01 section 3.3, design-mvcc/06 section 1.1). 10 GiB;
see `kMaxKeySize` on defaults versus the limit in force. -/
def kMaxValueSize : UInt64 := 10737418240

/-- Default buffer pool size in frames (04-buffer-pool.md
section 1); the default of `Options.frame_count`. -/
def kDefaultFrameCount : UInt64 := 1024

-- ------------------------------------------------------------------
-- The error taxonomy (07-public-api.md section 3)
-- ------------------------------------------------------------------

/-- The single public error taxonomy. Each constructor
corresponds to exactly one former return code of the C++
`Error` enum. -/
inductive Error where
  /-- Get/Delete of a non-existent key; the transaction
  continues. -/
  | notFound
  /-- Deadlock victim or lock-wait timeout: the transaction was
  rolled back. -/
  | txAborted
  /-- The Tx already finished (committed / rolled back /
  aborted). -/
  | txNotActive
  /-- The Db is closed. -/
  | dbClosed
  /-- Empty key, start/end misuse. -/
  | invalidArgument
  /-- Key longer than the storable key limit. -/
  | keyTooLarge
  /-- Value longer than the applicable limit. -/
  | valueTooLarge
  /-- No evictable buffer pool frame; the transaction was rolled
  back. -/
  | bufferFull
  /-- A file operation failed. -/
  | io
  /-- Checksum failure / inconsistent files. -/
  | corrupt
deriving DecidableEq, Repr, Inhabited

/-- The enumerator's name without the qualifier ("TxAborted"),
for logging and for the REPL's bracketed error display (C++
`to_string(Error)`). The C++ function also returns "Unknown" for
an out-of-range enum value; a Lean `Error` has no such value, so
the port needs no fallback. -/
def errorName : Error → String
  | .notFound => "NotFound"
  | .txAborted => "TxAborted"
  | .txNotActive => "TxNotActive"
  | .dbClosed => "DbClosed"
  | .invalidArgument => "InvalidArgument"
  | .keyTooLarge => "KeyTooLarge"
  | .valueTooLarge => "ValueTooLarge"
  | .bufferFull => "BufferFull"
  | .io => "Io"
  | .corrupt => "Corrupt"

/-- The error payload carried by every fallible return (C++
`ErrorState`): the taxonomy code plus the OS error behind
`Error::Io` (empty for other codes).

The C++ payload is a `std::error_code` — a value and a category.
The port carries the value only, as `os_error`, and only when the
failure source exposes one (`none` is the empty error code): on
the POSIX target the category is always the system category, and
Lean's IO layer does not expose the raw errno of most failures —
the same limitation recorded in PORTING.md for `ConfigError`. -/
structure ErrorState where
  error : Error
  /-- The OS error number behind `error = .io`; `none` (the
  empty `std::error_code`) unless the code is `.io` and the
  failure source exposed a number. -/
  os_error : Option Int := none
deriving DecidableEq, Repr, Inhabited

/-- The fallible return style of the whole public API (decision
D11): C++ `std::expected<T, ErrorState>`. The payload pairs the
taxonomy code with the OS error behind `Error::Io`, and expected
failures stay out of the exception channel.
`std::expected<void, ErrorState>` — the success-or-error form for
operations with no value — is `Result Unit`. The operations
themselves land with the handle types (Phases 6, 8, and 9),
under `IO` where the C++ operation performs I/O. -/
abbrev Result (α : Type) : Type := Except ErrorState α

-- ------------------------------------------------------------------
-- Open-time options (decision D4)
-- ------------------------------------------------------------------

/-- Open-time options (C++ `Options`): a plain struct with
default member initializers; `Db::open` uses the defaults. -/
structure Options where
  /-- Buffer pool size in frames. On the public open path this
  takes precedence over the loaded configuration's `frame_count`
  (design-mvcc/00 section 4.3): the open entry point stamps it
  into the loaded configuration after discovery — the mirror
  image of the note on `Config.frame_count`. -/
  frame_count : UInt64 := kDefaultFrameCount
  /-- Explicit configuration file path (design-mvcc/00
  section 4.2): when non-empty, this file is the database's
  configuration; when empty, the file `<db file path>.conf` next
  to the database is used if it exists, and otherwise the
  compiled-in defaults apply. A named file that cannot be read
  or parsed fails the open. The C++ spells the path
  `std::string`; as a filesystem path (not a key) it is a Lean
  `String` here, as everywhere else in the port. -/
  config_path : String := ""
deriving Repr, DecidableEq, Inhabited

namespace Options

/-- The defaults `Db::open` uses (C++ default-constructed
`Options`). -/
def defaults : Options := {}

end Options

-- ------------------------------------------------------------------
-- Scan results
-- ------------------------------------------------------------------

/-- One entry of a `Tx::scan_range` result: an owned key/value
copy (C++ `Entry`). The C++ key is a `std::string` and the value
a `std::vector<std::byte>`; both are `ByteArray` here — see the
module header on byte representations. -/
structure Entry where
  key : ByteArray
  value : ByteArray
deriving DecidableEq, Inhabited

end JomoDB
