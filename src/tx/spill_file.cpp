// Spill file: see spill_file.hpp for the model. The on-disk
// shape (07 section 6.3) is a 24-byte header (magic, owner ID,
// reserved) followed by append-only records, each a 17-byte
// header (key length, value length, kind) followed by the key
// bytes and the value bytes. Integers are little-endian, like
// every other format in the library. Nothing is ever fsynced
// (07 section 6.2).

#include "tx/spill_file.hpp"

#include <algorithm>
#include <array>
#include <cstring>
#include <filesystem>
#include <system_error>

#include <fcntl.h>
#include <unistd.h>

#include "common/text_log.hpp"

namespace jomodb {
namespace {

constexpr std::array<char, 8> kSpillMagic{'J', 'S', 'P', 'I',
                                          'L', 'L', '0', '1'};
constexpr std::uint64_t kSpillHeaderSize = 24;   // magic + owner + reserved
constexpr std::uint64_t kRecordHeaderSize = 17;  // key len + value len + kind

// The bounded chunk every streaming read/compare runs through:
// spill payloads are compared and consumed a chunk at a time,
// never assembled whole (07 sections 7.2 and 7.3).
constexpr std::size_t kChunkSize = 8192;

void store_u64(std::byte* out, std::uint64_t value) {
    for (int i = 0; i < 8; ++i) {
        out[i] = static_cast<std::byte>((value >> (8 * i)) & 0xFF);
    }
}

std::uint64_t load_u64(const std::byte* in) {
    std::uint64_t value = 0;
    for (int i = 0; i < 8; ++i) {
        value |= static_cast<std::uint64_t>(std::to_integer<unsigned char>(in[i]))
                 << (8 * i);
    }
    return value;
}

std::expected<void, ErrorState> io_fail() {
    return std::unexpected(ErrorState{Error::Io});
}

// Whether a directory entry's name matches the spill pattern
// for the database whose file name is `db_filename`:
// "<db filename>.spill.<anything>".
bool spill_name_matches(const std::string& name,
                        const std::string& db_filename) {
    const std::string prefix = db_filename + ".spill.";
    return name.size() > prefix.size() &&
           name.compare(0, prefix.size(), prefix) == 0;
}

// The header check of 07 section 8: the candidate at `path` is
// one of this library's spill files when it is a regular file
// of at least header size whose magic matches, whose recorded
// owner ID is plausible (nonzero — transaction IDs start at 1
// and are never reused), and whose reserved field is zero, as
// the writer leaves it. Anything else is not ours to delete.
bool spill_header_valid(const std::string& path) {
    std::error_code ec;
    if (!std::filesystem::is_regular_file(path, ec)) return false;
    auto file = File::open(path, O_RDONLY);
    if (!file) return false;
    std::array<std::byte, kSpillHeaderSize> header{};
    if (!file.value().read_at(0, header)) return false;
    if (std::memcmp(header.data(), kSpillMagic.data(), kSpillMagic.size()) !=
        0) {
        return false;
    }
    const std::uint64_t owner = load_u64(header.data() + 8);
    const std::uint64_t reserved = load_u64(header.data() + 16);
    return owner != 0 && reserved == 0;
}

}  // namespace

std::string spill_file_path(std::string_view db_path, TxId tx) {
    return std::string(db_path) + ".spill." + std::to_string(tx);
}

std::expected<SpillFile, ErrorState> SpillFile::create(std::string db_path,
                                                       TxId tx) {
    const std::string path = spill_file_path(db_path, tx);
    auto file = File::open(path, O_RDWR | O_CREAT | O_TRUNC);
    if (!file) return std::unexpected(file.error());
    std::array<std::byte, kSpillHeaderSize> header{};
    std::memcpy(header.data(), kSpillMagic.data(), kSpillMagic.size());
    store_u64(header.data() + 8, tx);
    store_u64(header.data() + 16, 0);
    auto written = file.value().write_at(0, header);
    if (!written) return std::unexpected(written.error());
    // Deliberately no sync (07 section 6.2).
    SpillFile spill(std::move(file).value(), path, tx);
    spill.end_offset_ = kSpillHeaderSize;
    return spill;
}

std::expected<SpillReference, ErrorState> SpillFile::append_put(
    std::span<const std::byte> key, std::span<const std::byte> value) {
    return append_record(kSpillPutPayload, key, value);
}

std::expected<SpillReference, ErrorState> SpillFile::append_key_only(
    std::span<const std::byte> key) {
    return append_record(kSpillKeyOnly, key, {});
}

std::expected<SpillReference, ErrorState> SpillFile::append_record(
    std::uint8_t kind, std::span<const std::byte> key,
    std::span<const std::byte> value) {
    SpillReference ref;
    ref.offset = end_offset_;
    ref.key_length = key.size();
    ref.value_length = kind == kSpillPutPayload ? value.size() : 0;
    ref.kind = kind;
    std::array<std::byte, kRecordHeaderSize> header{};
    store_u64(header.data(), ref.key_length);
    store_u64(header.data() + 8, ref.value_length);
    header[16] = static_cast<std::byte>(kind);
    std::uint64_t at = end_offset_;
    if (auto w = file_.write_at(at, header); !w) return std::unexpected(w.error());
    at += kRecordHeaderSize;
    if (!key.empty()) {
        if (auto w = file_.write_at(at, key); !w) {
            return std::unexpected(w.error());
        }
        at += key.size();
    }
    if (kind == kSpillPutPayload && !value.empty()) {
        if (auto w = file_.write_at(at, value); !w) {
            return std::unexpected(w.error());
        }
        at += value.size();
    }
    end_offset_ = at;
    return ref;
}

std::expected<void, ErrorState> SpillFile::check_record_header(
    const SpillReference& ref) const {
    std::array<std::byte, kRecordHeaderSize> header{};
    if (auto r = file_.read_at(ref.offset, header); !r) return r;
    if (load_u64(header.data()) != ref.key_length ||
        load_u64(header.data() + 8) != ref.value_length ||
        header[16] != static_cast<std::byte>(ref.kind)) {
        // The reference does not describe the record it lands
        // on: the file was damaged under us (07 section 6.3's
        // sanity check). Reported as an I/O failure of the
        // operation, never as database corruption — the spill
        // file is not database state.
        return io_fail();
    }
    return {};
}

std::expected<void, ErrorState> SpillFile::read_key_at(
    const SpillReference& ref, std::uint64_t offset,
    std::span<std::byte> out) const {
    if (offset + out.size() > ref.key_length) return io_fail();
    return file_.read_at(ref.offset + kRecordHeaderSize + offset, out);
}

std::expected<void, ErrorState> SpillFile::read_value_at(
    const SpillReference& ref, std::uint64_t offset,
    std::span<std::byte> out) const {
    if (ref.kind != kSpillPutPayload || offset + out.size() > ref.value_length) {
        return io_fail();
    }
    return file_.read_at(
        ref.offset + kRecordHeaderSize + ref.key_length + offset, out);
}

std::expected<std::vector<std::byte>, ErrorState> SpillFile::read_key(
    const SpillReference& ref) const {
    if (auto ok = check_record_header(ref); !ok) {
        return std::unexpected(ok.error());
    }
    std::vector<std::byte> out(static_cast<std::size_t>(ref.key_length));
    if (!out.empty()) {
        if (auto r = read_key_at(ref, 0, out); !r) {
            return std::unexpected(r.error());
        }
    }
    return out;
}

std::expected<std::vector<std::byte>, ErrorState> SpillFile::read_value(
    const SpillReference& ref) const {
    if (auto ok = check_record_header(ref); !ok) {
        return std::unexpected(ok.error());
    }
    std::vector<std::byte> out(static_cast<std::size_t>(ref.value_length));
    if (!out.empty()) {
        if (auto r = read_value_at(ref, 0, out); !r) {
            return std::unexpected(r.error());
        }
    }
    return out;
}

std::expected<int, ErrorState> SpillFile::key_compare(
    const SpillReference& ref, std::string_view target) const {
    if (auto ok = check_record_header(ref); !ok) {
        return std::unexpected(ok.error());
    }
    std::array<std::byte, kChunkSize> buffer{};
    std::uint64_t done = 0;
    const std::uint64_t shared =
        std::min(ref.key_length, static_cast<std::uint64_t>(target.size()));
    while (done < shared) {
        const std::size_t chunk = static_cast<std::size_t>(
            std::min<std::uint64_t>(kChunkSize, shared - done));
        if (auto r = read_key_at(ref, done, std::span<std::byte>(buffer.data(), chunk));
            !r) {
            return std::unexpected(r.error());
        }
        const int cmp = std::memcmp(buffer.data(), target.data() + done, chunk);
        if (cmp != 0) return cmp < 0 ? -1 : 1;
        done += chunk;
    }
    if (ref.key_length == target.size()) return 0;
    return ref.key_length < target.size() ? -1 : 1;
}

std::expected<bool, ErrorState> SpillFile::key_equals(
    const SpillReference& ref, std::string_view target) const {
    auto cmp = key_compare(ref, target);
    if (!cmp) return std::unexpected(cmp.error());
    return cmp.value() == 0;
}

std::expected<bool, ErrorState> SpillFile::keys_equal(
    const SpillReference& a, const SpillReference& b) const {
    if (a.key_length != b.key_length) return false;
    if (auto ok = check_record_header(a); !ok) {
        return std::unexpected(ok.error());
    }
    if (auto ok = check_record_header(b); !ok) {
        return std::unexpected(ok.error());
    }
    std::array<std::byte, kChunkSize> buffer_a{};
    std::array<std::byte, kChunkSize> buffer_b{};
    std::uint64_t done = 0;
    while (done < a.key_length) {
        const std::size_t chunk = static_cast<std::size_t>(
            std::min<std::uint64_t>(kChunkSize, a.key_length - done));
        if (auto r = read_key_at(a, done, std::span<std::byte>(buffer_a.data(), chunk));
            !r) {
            return std::unexpected(r.error());
        }
        if (auto r = read_key_at(b, done, std::span<std::byte>(buffer_b.data(), chunk));
            !r) {
            return std::unexpected(r.error());
        }
        if (std::memcmp(buffer_a.data(), buffer_b.data(), chunk) != 0) {
            return false;
        }
        done += chunk;
    }
    return true;
}

std::expected<void, ErrorState> SpillFile::unlink_and_close() {
    file_.close();
    if (::unlink(path_.c_str()) != 0 && errno != ENOENT) {
        return std::unexpected(
            ErrorState{Error::Io, {errno, std::generic_category()}});
    }
    return {};
}

void cleanup_spill_files(std::string_view db_path, TextLog* log) {
    const std::filesystem::path db(db_path);
    const std::string filename = db.filename().string();
    const std::filesystem::path dir =
        db.parent_path().empty() ? std::filesystem::path(".") : db.parent_path();
    std::error_code ec;
    for (const auto& entry : std::filesystem::directory_iterator(dir, ec)) {
        const std::string name = entry.path().filename().string();
        if (!spill_name_matches(name, filename)) continue;
        const std::string full = entry.path().string();
        if (spill_header_valid(full)) {
            // A previous crashed open's leftover (07 section 8):
            // at this moment no transaction of this open exists,
            // so every header-valid match is garbage by
            // construction.
            ::unlink(full.c_str());
        } else if (log != nullptr) {
            log->warn("db", "left spill-like file " + full +
                                " in place (header check failed)");
        }
    }
}

bool any_spill_file_present(std::string_view db_path) {
    const std::filesystem::path db(db_path);
    const std::string filename = db.filename().string();
    const std::filesystem::path dir =
        db.parent_path().empty() ? std::filesystem::path(".") : db.parent_path();
    std::error_code ec;
    for (const auto& entry : std::filesystem::directory_iterator(dir, ec)) {
        if (spill_name_matches(entry.path().filename().string(), filename)) {
            return true;
        }
    }
    return false;
}

}  // namespace jomodb
