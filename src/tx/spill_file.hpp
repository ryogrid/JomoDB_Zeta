#pragma once

// Spill file (design-mvcc/07-memory-limit-and-spill.md section
// 6): the volatile on-disk staging of one transaction's
// oversized payloads. One file per spilling transaction, named
// `filepath + ".spill." + <txid>` next to the DB file, created
// lazily at the transaction's first spill and unlinked at its
// terminal transition.
//
// The file is NEVER fsynced and carries no checksums: it is
// staging inside one open's lifetime, its contents matter only
// to the transaction that wrote them in the process that wrote
// them, and recovery never reads it (07 sections 6.2 and 8).
// An I/O error on a spill write or read is an ordinary
// Error::Io for the operation that caused it; it does NOT
// trigger the WAL's sticky poison (07 section 9.2).

#include <cstddef>
#include <cstdint>
#include <expected>
#include <span>
#include <string>
#include <string_view>
#include <vector>

#include "jomodb/jomodb.hpp"
#include "storage/file.hpp"
#include "storage/page.hpp"  // TxId

namespace jomodb {

class TextLog;

// What a staged write-set entry keeps for a spilled payload
// (07 section 6.3): the record's absolute file offset plus its
// key/value lengths and kind, duplicated from the record header
// so a read can pread exactly the payload and sanity-check the
// header it lands on. A few dozen bytes: charged as
// bookkeeping, never as payload.
struct SpillReference {
    std::uint64_t offset = 0;       // absolute offset of the record header
    std::uint64_t key_length = 0;
    std::uint64_t value_length = 0;  // 0 for a key-only record
    std::uint8_t kind = 0;           // SpillRecordKind
};

enum SpillRecordKind : std::uint8_t {
    kSpillPutPayload = 1,  // key bytes followed by value bytes
    kSpillKeyOnly = 2,     // key bytes only (a Delete's key, or a
                           // retained oversized key of a Put whose
                           // value is staged elsewhere)
};

// The spill granularity of 07 section 5.1: a payload (a Put's
// value, or a key that must be retained) of this many bytes or
// more is a spill candidate; below it, payloads are always
// memory-resident. A named implementation constant, not a
// configuration key (07 OD-1).
inline constexpr std::uint64_t kSpillGranularityBytes = 1'048'576;  // 1 MiB

// The spill file's name for one transaction (07 section 6.1).
std::string spill_file_path(std::string_view db_path, TxId tx);

class SpillFile {
  public:
    // Creates (or truncates) the spill file for `tx` next to the
    // database at `db_path` and writes its self-describing
    // header (07 section 6.3): the JSPILL01 magic, the owning
    // transaction's ID, and reserved zero bytes. Transaction
    // IDs are never reused across opens, so a leftover file's
    // name can never collide with a later open's transaction.
    static std::expected<SpillFile, ErrorState> create(std::string db_path,
                                                       TxId tx);

    SpillFile(SpillFile&&) noexcept = default;
    SpillFile& operator=(SpillFile&&) noexcept = default;
    SpillFile(const SpillFile&) = delete;
    SpillFile& operator=(const SpillFile&) = delete;
    // The destructor only closes the descriptor. Unlinking is
    // explicit (unlink_and_close): a transaction whose commit
    // failed midway leaves its file for the open-time cleanup,
    // by design (07 section 7.3).
    ~SpillFile() = default;

    const std::string& path() const { return path_; }
    TxId owner() const { return owner_; }

    // Appends one spill record holding `key` and (for a Put
    // payload) `value`, and returns its reference. The file is
    // append-only within the transaction: records are written
    // at the tracked end offset and never modified (07 section
    // 6.1). The caller's spans are written straight through —
    // staging never assembles a second copy.
    std::expected<SpillReference, ErrorState> append_put(
        std::span<const std::byte> key, std::span<const std::byte> value);
    // Appends a key-only record (a Delete's spilled key, or the
    // spilled key of a Put whose value is memory-staged).
    std::expected<SpillReference, ErrorState> append_key_only(
        std::span<const std::byte> key);

    // Reads back a record's key or value, whole. Used by the
    // overlay (07 section 7.2) and by commit-time application
    // of keys; values on the commit path are streamed through
    // read_value_at instead, so a huge value is never assembled
    // whole there (07 section 7.3).
    std::expected<std::vector<std::byte>, ErrorState> read_key(
        const SpillReference& ref) const;
    std::expected<std::vector<std::byte>, ErrorState> read_value(
        const SpillReference& ref) const;
    // Positioned partial reads: fills `out` with the key/value
    // bytes starting at `offset` within that byte string. The
    // streaming primitive the commit path's chunk loop and the
    // key comparisons run on.
    std::expected<void, ErrorState> read_key_at(
        const SpillReference& ref, std::uint64_t offset,
        std::span<std::byte> out) const;
    std::expected<void, ErrorState> read_value_at(
        const SpillReference& ref, std::uint64_t offset,
        std::span<std::byte> out) const;

    // Streaming comparisons of a record's key against an
    // in-memory string and against another record's key, in
    // bounded chunks: equality and lexicographic order without
    // materialising either key (07 section 7.2's overlay
    // resolves spilled keys by these).
    std::expected<bool, ErrorState> key_equals(
        const SpillReference& ref, std::string_view target) const;
    std::expected<int, ErrorState> key_compare(
        const SpillReference& ref, std::string_view target) const;
    std::expected<bool, ErrorState> keys_equal(const SpillReference& a,
                                               const SpillReference& b) const;

    // Closes the file and unlinks it (the terminal-transition
    // step of 07 sections 6.1 and 8). Idempotent in effect: a
    // file already gone is success.
    std::expected<void, ErrorState> unlink_and_close();

  private:
    SpillFile(File file, std::string path, TxId owner)
        : file_(std::move(file)), path_(std::move(path)), owner_(owner) {}

    // Validates the record header at `ref.offset` against the
    // reference's duplicated fields (07 section 6.3).
    std::expected<void, ErrorState> check_record_header(
        const SpillReference& ref) const;
    std::expected<SpillReference, ErrorState> append_record(
        std::uint8_t kind, std::span<const std::byte> key,
        std::span<const std::byte> value);

    File file_;
    std::string path_;
    TxId owner_;
    std::uint64_t end_offset_ = 0;  // append point (after the header)
};

// Open-time cleanup (07 section 8): scans the DB file's
// directory for `filepath + ".spill.*"` and unlinks every match
// whose header checks out — the JSPILL01 magic, a plausible
// nonzero owner ID, zero reserved bytes. The name pattern alone
// does not prove this library wrote the file, so a candidate
// that fails the check is LEFT ALONE and its presence is noted
// in the text log (when one is configured). Best-effort: a
// cleanup problem never fails the open it precedes.
void cleanup_spill_files(std::string_view db_path, TextLog* log);

// True when any spill-pattern file exists next to the database
// (valid header or not): shutdown's defensive check of 07
// section 8 — after every live transaction has been rolled
// back, a remaining spill file is a bug to log and unlink
// defensively, not a state.
bool any_spill_file_present(std::string_view db_path);

}  // namespace jomodb
