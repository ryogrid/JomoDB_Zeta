#pragma once

// JomoDB — a simple embedded on-disk key-value store.
//
// The design documents under `jomodb-design/` are the specification;
// where the enhanced design under `design-mvcc/` disagrees with
// them, `design-mvcc/` wins.
//
// Surface: the error taxonomy and the `std::expected` return
// type (07-public-api.md section 3), `Db::open` / `Db::shutdown`
// with the `Options` struct (decision D4), and the transaction
// API (`Db::begin`, `Tx`).

#include <cassert>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <memory>
#include <span>
#include <string>
#include <string_view>
#include <system_error>
#include <vector>

namespace jomodb {

inline constexpr int kVersionMajor = 0;
inline constexpr int kVersionMinor = 1;

// API-contract size limits: the compiled-in defaults of the
// configured maxima `storage.max_key_bytes` /
// `storage.max_value_bytes` (design-mvcc/01 section 3.3,
// design-mvcc/06 section 1.1). Each defaults to 10 GiB; a
// configuration file overrides the operative limit at open
// time, so these constants state the default, not the limit in
// force for any particular database.
inline constexpr std::size_t kMaxKeySize = 10'737'418'240;
inline constexpr std::size_t kMaxValueSize = 10'737'418'240;

// Default buffer pool size in frames (04-buffer-pool.md section 1).
inline constexpr std::size_t kDefaultFrameCount = 1024;

// The single public error taxonomy (07-public-api.md section 3). Each
// enumerator corresponds to exactly one former return code.
enum class Error {
    NotFound,        // Get/Delete of a non-existent key; transaction continues
    TxAborted,       // Deadlock victim or lock-wait timeout: the transaction was rolled back
    TxNotActive,     // The Tx already finished (committed / rolled back / aborted)
    DbClosed,        // The Db is closed
    InvalidArgument, // Empty key, start/end misuse
    KeyTooLarge,     // Key longer than the storable key limit
    ValueTooLarge,   // Value longer than the applicable limit
    BufferFull,      // No evictable buffer pool frame; the transaction was rolled back. Also the designated error when one key's version chain no longer fits in a single leaf page (design-mvcc/01 section 3.3) — vacuum reclaims the space
    Io,              // A file operation failed
    Corrupt,         // Checksum failure / inconsistent files
};

// The enumerator's name without the qualifier ("TxAborted"), for
// logging and for the REPL's bracketed error display.
const char* to_string(Error e) noexcept;

// The error payload carried by every fallible return: the taxonomy
// code plus the OS error behind `Error::Io` (empty for other codes).
struct ErrorState {
    Error error;
    std::error_code os_error{};  // empty unless error == Error::Io
};

// Fallible operations return `std::expected<T, ErrorState>`
// (decision D11): the payload pairs the taxonomy code with the OS
// error behind `Error::Io`, and expected failures stay out of the
// exception channel. `std::expected<void, ErrorState>` is the
// success-or-error form for operations with no value.

// Open-time options (decision D4, option (b) shape). A plain struct
// with default member initializers; `Db::open` uses the defaults.
struct Options {
    std::size_t frame_count = kDefaultFrameCount;
    // Explicit configuration file path (design-mvcc/00-overview.md
    // section 4.2): when non-empty, this file is the database's
    // configuration; when empty, the file `<db file path>.conf`
    // next to the database is used if it exists, and otherwise
    // the compiled-in defaults apply. A named file that cannot be
    // read or parsed fails the open.
    std::string config_path{};
};

struct DbInner;
struct TxState;

// One entry of a `Tx::scan_range` result: an owned key/value copy.
struct Entry {
    std::string key;
    std::vector<std::byte> value;
};

// A transaction (06-transactions-and-locking.md, 07-public-api.md
// section 2). Move-only; not thread-safe — distinct Tx objects are
// fully independent and are the intended unit of parallelism.
// Destroying a still-active Tx rolls it back.
class Tx {
  public:
    Tx(Tx&& other) noexcept;
    Tx& operator=(Tx&& other) noexcept;
    Tx(const Tx&) = delete;
    Tx& operator=(const Tx&) = delete;
    ~Tx();  // rolls back if still active

    // Inserts or overwrites. Takes the key's exclusive lock,
    // waiting if another transaction holds it (design-mvcc/01
    // section 6); on a deadlock-victim or lock-wait-timeout
    // outcome the transaction is rolled back and
    // Error::TxAborted is returned.
    std::expected<void, ErrorState> put(std::string_view key,
                     std::span<const std::byte> val);
    // The value visible to this transaction's snapshot
    // (design-mvcc/01 sections 2 and 5), or Error::NotFound;
    // the transaction continues either way. Reads take no key
    // locks and never block or abort on a lock conflict.
    std::expected<std::vector<std::byte>, ErrorState> get(std::string_view key);
    // Removes `key`. Error::NotFound if it did not exist (the
    // transaction continues). Spelled with a trailing underscore:
    // `delete` is a C++ keyword (decision D14).
    std::expected<void, ErrorState> delete_(std::string_view key);
    // All entries with start <= key < end, ascending. An empty
    // `end` means no upper bound; an empty `start` scans from the
    // first key (decision D6).
    std::expected<std::vector<Entry>, ErrorState> scan_range(std::string_view start,
                                          std::string_view end);
    // Appends the Commit record and flushes the WAL past it — the
    // durability point — then releases all locks.
    std::expected<void, ErrorState> commit();
    // Appends an Abort record, undoes the write set, releases all
    // locks.
    std::expected<void, ErrorState> rollback();

  private:
    friend class Db;
    Tx(std::shared_ptr<DbInner> inner, std::unique_ptr<TxState> state);

    std::shared_ptr<DbInner> inner_;  // keeps DbInner alive
    std::unique_ptr<TxState> state_;
};

// The database handle: a small copyable handle over shared internal
// state (decision D12). All member functions are const and
// thread-safe (07-public-api.md section 4).
class Db {
  public:
    static std::expected<Db, ErrorState> open(std::string_view filepath);
    static std::expected<Db, ErrorState> open_with_options(std::string_view filepath,
                                        const Options& options);

    Db(const Db& other);
    Db& operator=(const Db& other);
    Db(Db&& other) noexcept;
    Db& operator=(Db&& other) noexcept;
    ~Db();

    // Starts a transaction (07 section 2). Always succeeds on an
    // open, healthy Db; Error::DbClosed on a closed one,
    // Error::Io once a WAL failure has poisoned the Db.
    std::expected<Tx, ErrorState> begin() const;

    // Graceful shutdown (07-public-api.md section 1) — the only
    // public termination operation (decision D17): stop the
    // background scheduler, enter the
    // closing state so no new transaction can begin, abort every active transaction,
    // verify that none remains active, then run a final
    // checkpoint (design-mvcc/03 section 4) — which writes back
    // all dirty pages, syncs the DB file, and appends the
    // Begin/End checkpoint records to the WAL — followed by a
    // final meta-page write that sets the clean-shutdown flag
    // and records the log end, and finally close the files. A
    // successful shutdown is idempotent; a failed one reports
    // the first error encountered, leaves the files open, and
    // may be retried.
    // After shutdown, begin() and every Tx operation return
    // Error::DbClosed. If the last handle is destroyed without a
    // successful shutdown, an internal close protocol runs
    // best-effort instead (force-roll-back, flush, file release;
    // its errors are discarded, as a destructor cannot report
    // them).
    std::expected<void, ErrorState> shutdown() const;

  private:
    explicit Db(std::shared_ptr<DbInner> inner);

    std::shared_ptr<DbInner> inner_;
};

}  // namespace jomodb
