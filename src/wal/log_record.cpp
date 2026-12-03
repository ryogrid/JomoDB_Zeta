#include "wal/log_record.hpp"

#include <cstring>

#include "common/crc32c.hpp"

namespace jomodb {
namespace {

// Little-endian field writers/readers, shared by every record
// body below. The writers append to a byte vector; the Reader is
// a bounds-checked cursor over a body span — any overrun is a
// structural defect (Error::Corrupt at the decode call site).

void put_u16(std::vector<std::byte>& out, std::uint16_t v) {
    out.push_back(static_cast<std::byte>(v & 0xFF));
    out.push_back(static_cast<std::byte>((v >> 8) & 0xFF));
}

void put_u32(std::vector<std::byte>& out, std::uint32_t v) {
    put_u16(out, static_cast<std::uint16_t>(v & 0xFFFF));
    put_u16(out, static_cast<std::uint16_t>((v >> 16) & 0xFFFF));
}

void put_u64(std::vector<std::byte>& out, std::uint64_t v) {
    put_u32(out, static_cast<std::uint32_t>(v & 0xFFFF'FFFFu));
    put_u32(out, static_cast<std::uint32_t>((v >> 32) & 0xFFFF'FFFFu));
}

void put_bytes(std::vector<std::byte>& out, std::span<const std::byte> data) {
    out.insert(out.end(), data.begin(), data.end());
}

std::uint16_t load_u16(std::span<const std::byte> in, std::size_t off) {
    return static_cast<std::uint16_t>(
        std::to_integer<unsigned>(in[off]) |
        (std::to_integer<unsigned>(in[off + 1]) << 8));
}

std::uint32_t load_u32(std::span<const std::byte> in, std::size_t off) {
    return static_cast<std::uint32_t>(load_u16(in, off)) |
           (static_cast<std::uint32_t>(load_u16(in, off + 2)) << 16);
}

std::uint64_t load_u64(std::span<const std::byte> in, std::size_t off) {
    return static_cast<std::uint64_t>(load_u32(in, off)) |
           (static_cast<std::uint64_t>(load_u32(in, off + 4)) << 32);
}

struct Reader {
    std::span<const std::byte> bytes;
    std::size_t pos = 0;

    bool u8(std::uint8_t& out) {
        if (pos + 1 > bytes.size()) return false;
        out = std::to_integer<std::uint8_t>(bytes[pos]);
        pos += 1;
        return true;
    }
    bool u16(std::uint16_t& out) {
        if (pos + 2 > bytes.size()) return false;
        out = load_u16(bytes, pos);
        pos += 2;
        return true;
    }
    bool u32(std::uint32_t& out) {
        if (pos + 4 > bytes.size()) return false;
        out = load_u32(bytes, pos);
        pos += 4;
        return true;
    }
    bool u64(std::uint64_t& out) {
        if (pos + 8 > bytes.size()) return false;
        out = load_u64(bytes, pos);
        pos += 8;
        return true;
    }
    bool take(std::size_t n, std::span<const std::byte>& out) {
        if (pos + n > bytes.size()) return false;
        out = bytes.subspan(pos, n);
        pos += n;
        return true;
    }
    bool take_vec(std::size_t n, std::vector<std::byte>& out) {
        std::span<const std::byte> slice;
        if (!take(n, slice)) return false;
        out.assign(slice.begin(), slice.end());
        return true;
    }
    bool done() const { return pos == bytes.size(); }
    std::size_t remaining() const { return bytes.size() - pos; }
};

// The span list shared by Update and CLR bodies (03 sections 2.3
// and 2.4): page ID, span count, then per span the offset, the
// two lengths, and the before/after bytes.
void put_spans(std::vector<std::byte>& out, const LogRecord& record) {
    put_u64(out, record.page_id);
    put_u16(out, static_cast<std::uint16_t>(record.spans.size()));
    for (const LogSpan& span : record.spans) {
        put_u16(out, span.offset);
        put_u16(out, static_cast<std::uint16_t>(span.before.size()));
        put_u16(out, static_cast<std::uint16_t>(span.after.size()));
        put_bytes(out, span.before);
        put_bytes(out, span.after);
    }
}

// Parses the span list into `record`. Beyond the structural
// checks, this enforces the format rule redo and undo rely on,
// in the splice model's coordinates (03 section 2.3): a span's
// offset and before length address the BEFORE image — redo
// splices each span's after bytes into the before-range the
// offset names, walking the spans in order — so the spans must
// ascend without overlapping in before-image coordinates and
// every before-range must stay inside the 4 KiB page. The
// after lengths are deliberately NOT checked against the page
// in these coordinates: a length-changing span shifts where
// later after-ranges land in the after image, so an after
// length that looks out of page against its before-coordinate
// offset can be exactly right once the earlier spans' deltas
// are applied (an early delete makes room for a later span's
// growth). Whether a list actually splices onto a page — total
// length preserved, result exactly one page — is the splice's
// own check at application time.
bool read_spans(Reader& reader, LogRecord& record) {
    if (!reader.u64(record.page_id)) return false;
    std::uint16_t count = 0;
    if (!reader.u16(count)) return false;
    record.spans.clear();
    record.spans.reserve(count);
    std::uint32_t before_end = 0;  // end of the previous span's
                                   // before-image range
    for (std::uint16_t i = 0; i < count; ++i) {
        LogSpan span;
        std::uint16_t before_len = 0;
        std::uint16_t after_len = 0;
        if (!reader.u16(span.offset) || !reader.u16(before_len) ||
            !reader.u16(after_len)) {
            return false;
        }
        if (span.offset < before_end) {
            return false;  // descending or overlapping (before image)
        }
        if (static_cast<std::uint32_t>(span.offset) + before_len >
            kPageSize) {
            return false;  // the before-range leaves the page
        }
        if (!reader.take_vec(before_len, span.before) ||
            !reader.take_vec(after_len, span.after)) {
            return false;
        }
        before_end = span.offset + before_len;
        record.spans.push_back(std::move(span));
    }
    return true;
}

}  // namespace

std::vector<std::byte> encode_log_record(const LogRecord& record) {
    std::vector<std::byte> out;
    out.reserve(kLogRecordMinSize + record.spans.size() * 6);
    put_u32(out, 0);  // length placeholder, patched below
    out.push_back(static_cast<std::byte>(record.type));
    put_u64(out, record.tx_id);
    put_u64(out, record.prev_lsn);
    switch (record.type) {
        case LogRecordType::kCommit:
        case LogRecordType::kAbort:
        case LogRecordType::kEnd:
        case LogRecordType::kBeginCheckpoint:
            break;  // empty bodies
        case LogRecordType::kUpdate:
            put_spans(out, record);
            break;
        case LogRecordType::kCLR:
            put_u64(out, record.undo_next_lsn);
            put_spans(out, record);
            break;
        case LogRecordType::kPageImage:
        case LogRecordType::kPageRewrite:
            put_u64(out, record.page_id);
            put_bytes(out, record.page_image);
            break;
        case LogRecordType::kEndCheckpoint:
            put_u64(out, record.begin_checkpoint_lsn);
            put_u64(out, record.redo_start_lsn);
            put_u64(out, record.root_page_id);
            put_u64(out, record.page_count);
            put_u32(out, static_cast<std::uint32_t>(record.att.size()));
            for (const AttEntry& entry : record.att) {
                put_u64(out, entry.tx_id);
                out.push_back(static_cast<std::byte>(entry.status));
                put_u64(out, entry.first_lsn);
                put_u64(out, entry.last_lsn);
            }
            put_u32(out, static_cast<std::uint32_t>(record.dpt.size()));
            for (const DptEntry& entry : record.dpt) {
                put_u64(out, entry.page_id);
                put_u64(out, entry.rec_lsn);
            }
            break;
        case LogRecordType::kFsmSnapshot:
            put_u32(out, record.chunk_index);
            put_u32(out, record.chunk_count);
            out.push_back(record.final_chunk ? std::byte{1}
                                             : std::byte{0});
            put_u64(out, record.fsm_first_page_id);
            put_u32(out,
                    static_cast<std::uint32_t>(record.fsm_entries.size()));
            for (const FsmSnapshotEntry& entry : record.fsm_entries) {
                put_u16(out, entry.free_bytes);
                put_u16(out, entry.garbage_bytes);
                out.push_back(static_cast<std::byte>(entry.kind));
                out.push_back(static_cast<std::byte>(entry.state));
            }
            break;
    }
    const auto total =
        static_cast<std::uint32_t>(out.size() + 4);  // + CRC field
    out[0] = static_cast<std::byte>(total & 0xFF);
    out[1] = static_cast<std::byte>((total >> 8) & 0xFF);
    out[2] = static_cast<std::byte>((total >> 16) & 0xFF);
    out[3] = static_cast<std::byte>((total >> 24) & 0xFF);
    put_u32(out, crc32c(out));
    return out;
}

std::expected<DecodedRecord, ErrorState> decode_log_record(
    std::span<const std::byte> bytes) {
    if (bytes.size() < kLogRecordMinSize) {
        return std::unexpected(ErrorState{Error::Corrupt});
    }
    const std::uint32_t total = load_u32(bytes, 0);
    if (total < kLogRecordMinSize || total > bytes.size()) {
        return std::unexpected(ErrorState{Error::Corrupt});
    }
    const std::span<const std::byte> whole = bytes.first(total);
    const std::uint32_t stored_crc = load_u32(whole, total - 4);
    if (crc32c(whole.first(total - 4)) != stored_crc) {
        return std::unexpected(ErrorState{Error::Corrupt});
    }
    const std::uint8_t type_byte = std::to_integer<std::uint8_t>(whole[4]);
    if (type_byte < 1 || type_byte > 10) {
        return std::unexpected(ErrorState{Error::Corrupt});
    }
    DecodedRecord decoded;
    decoded.total_length = total;
    LogRecord& record = decoded.record;
    record.type = static_cast<LogRecordType>(type_byte);
    record.tx_id = load_u64(whole, 5);
    record.prev_lsn = load_u64(whole, 13);
    // The body is everything between the fixed header and the CRC.
    Reader reader{whole.subspan(kLogRecordHeaderSize,
                                total - kLogRecordHeaderSize - 4),
                  0};
    switch (record.type) {
        case LogRecordType::kCommit:
        case LogRecordType::kAbort:
        case LogRecordType::kEnd:
        case LogRecordType::kBeginCheckpoint:
            break;  // empty bodies; the done() check pins the length
        case LogRecordType::kUpdate:
            if (!read_spans(reader, record) || record.spans.empty()) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
            break;
        case LogRecordType::kCLR:
            // A CLR may carry no spans (the dummy CLR of 03
            // section 2.6), so no non-emptiness check here.
            if (!reader.u64(record.undo_next_lsn) ||
                !read_spans(reader, record)) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
            break;
        case LogRecordType::kPageImage:
        case LogRecordType::kPageRewrite: {
            std::span<const std::byte> image;
            if (!reader.u64(record.page_id) ||
                !reader.take(kPageSize, image)) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
            std::memcpy(record.page_image.data(), image.data(),
                        kPageSize);
            break;
        }
        case LogRecordType::kEndCheckpoint: {
            std::uint32_t att_count = 0;
            std::uint32_t dpt_count = 0;
            if (!reader.u64(record.begin_checkpoint_lsn) ||
                !reader.u64(record.redo_start_lsn) ||
                !reader.u64(record.root_page_id) ||
                !reader.u64(record.page_count) ||
                !reader.u32(att_count)) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
            // A count read from the stream must fit in the
            // bytes actually present (an ATT entry takes 25)
            // before it sizes an allocation.
            if (att_count > reader.remaining() / 25) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
            record.att.clear();
            record.att.reserve(att_count);
            for (std::uint32_t i = 0; i < att_count; ++i) {
                AttEntry entry;
                std::uint8_t status = 0;
                if (!reader.u64(entry.tx_id) || !reader.u8(status) ||
                    status > 2 || !reader.u64(entry.first_lsn) ||
                    !reader.u64(entry.last_lsn)) {
                    return std::unexpected(ErrorState{Error::Corrupt});
                }
                entry.status = static_cast<AttStatus>(status);
                record.att.push_back(entry);
            }
            if (!reader.u32(dpt_count)) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
            if (dpt_count > reader.remaining() / 16) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
            record.dpt.clear();
            record.dpt.reserve(dpt_count);
            for (std::uint32_t i = 0; i < dpt_count; ++i) {
                DptEntry entry;
                if (!reader.u64(entry.page_id) ||
                    !reader.u64(entry.rec_lsn)) {
                    return std::unexpected(ErrorState{Error::Corrupt});
                }
                record.dpt.push_back(entry);
            }
            break;
        }
        case LogRecordType::kFsmSnapshot: {
            std::uint8_t final_flag = 0;
            std::uint32_t entry_count = 0;
            if (!reader.u32(record.chunk_index) ||
                !reader.u32(record.chunk_count) ||
                !reader.u8(final_flag) || final_flag > 1 ||
                !reader.u64(record.fsm_first_page_id) ||
                !reader.u32(entry_count)) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
            // The chunk fields must be self-consistent (03
            // section 2.6): indices count from 0, and the final
            // marker is set exactly on the last chunk.
            if (record.chunk_count == 0 ||
                record.chunk_index >= record.chunk_count ||
                (final_flag == 1) !=
                    (record.chunk_index + 1 == record.chunk_count)) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
            if (entry_count > reader.remaining() / 6) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
            record.final_chunk = final_flag == 1;
            record.fsm_entries.clear();
            record.fsm_entries.reserve(entry_count);
            for (std::uint32_t i = 0; i < entry_count; ++i) {
                FsmSnapshotEntry entry;
                if (!reader.u16(entry.free_bytes) ||
                    !reader.u16(entry.garbage_bytes) ||
                    !reader.u8(entry.kind) ||
                    !reader.u8(entry.state)) {
                    return std::unexpected(ErrorState{Error::Corrupt});
                }
                record.fsm_entries.push_back(entry);
            }
            break;
        }
    }
    if (!reader.done()) {
        return std::unexpected(ErrorState{Error::Corrupt});
    }
    return decoded;
}

}  // namespace jomodb
