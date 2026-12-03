#include "storage/page.hpp"

#include <algorithm>
#include <cstring>
#include <vector>

#include "common/crc32c.hpp"

namespace jomodb {
namespace {

// All multi-byte integers in both files are little-endian (02
// section 1). The helpers assemble/disassemble byte by byte so the
// code does not depend on host layout beyond that rule.
std::uint16_t load_u16(std::span<const std::byte> img, std::size_t off) {
    return static_cast<std::uint16_t>(
        std::to_integer<unsigned>(img[off]) |
        (std::to_integer<unsigned>(img[off + 1]) << 8));
}

std::uint32_t load_u32(std::span<const std::byte> img, std::size_t off) {
    return static_cast<std::uint32_t>(load_u16(img, off)) |
           (static_cast<std::uint32_t>(load_u16(img, off + 2)) << 16);
}

std::uint64_t load_u64(std::span<const std::byte> img, std::size_t off) {
    return static_cast<std::uint64_t>(load_u32(img, off)) |
           (static_cast<std::uint64_t>(load_u32(img, off + 4)) << 32);
}

void store_u16(std::span<std::byte> img, std::size_t off, std::uint16_t v) {
    img[off] = static_cast<std::byte>(v & 0xFF);
    img[off + 1] = static_cast<std::byte>((v >> 8) & 0xFF);
}

void store_u32(std::span<std::byte> img, std::size_t off, std::uint32_t v) {
    store_u16(img, off, static_cast<std::uint16_t>(v & 0xFFFF));
    store_u16(img, off + 2, static_cast<std::uint16_t>((v >> 16) & 0xFFFF));
}

void store_u64(std::span<std::byte> img, std::size_t off, std::uint64_t v) {
    store_u32(img, off, static_cast<std::uint32_t>(v & 0xFFFF'FFFFu));
    store_u32(img, off + 4,
              static_cast<std::uint32_t>((v >> 32) & 0xFFFF'FFFFu));
}

// Header field offsets (02 section 3.1, with the high-key
// fields revised by design-mvcc/06 section 4.2: the stored
// length stays at 24, the checksum at 28, and the formerly
// reserved bytes at 32..47 become the high key's total length
// and chain head).
constexpr std::size_t kOffType = 0;
constexpr std::size_t kOffFlags = 1;
constexpr std::size_t kOffLevel = 2;
constexpr std::size_t kOffCellCount = 4;
constexpr std::size_t kOffContentStart = 6;
constexpr std::size_t kOffPageLsn = 8;
constexpr std::size_t kOffRightLink = 16;
constexpr std::size_t kOffHighKeyLen = 24;
constexpr std::size_t kOffChecksum = 28;
constexpr std::size_t kOffHighKeyTotal = 32;
constexpr std::size_t kOffHighKeyChainHead = 40;

// Internal cell field offsets (design-mvcc/06 section 4.2).
constexpr std::size_t kIntOffTotalLength = 0;
constexpr std::size_t kIntOffChainHead = 8;
constexpr std::size_t kIntOffChild = 16;
constexpr std::size_t kIntOffStored = 24;

// The stored byte count of an internal cell's separator,
// derived from its total length (design-mvcc/06 section 1.2:
// stored = min(S, KEY_PREFIX_BYTES), with no separate stored
// length field — the representation is a pure function of the
// total).
std::size_t internal_stored_size(std::uint64_t total_length) {
    return static_cast<std::size_t>(
        std::min<std::uint64_t>(total_length, kKeyPrefixBytes));
}

constexpr std::uint8_t kFlagInitialized = 1;

// Leaf cell fixed-part field offsets (design-mvcc/06 section
// 3.1): seven 8-byte fields, then the stored key bytes, then the
// stored value bytes.
constexpr std::size_t kLeafOffKeyLength = 0;
constexpr std::size_t kLeafOffKeyChainHead = 8;
constexpr std::size_t kLeafOffValueLength = 16;
constexpr std::size_t kLeafOffValueChainHead = 24;
constexpr std::size_t kLeafOffCreator = 32;
constexpr std::size_t kLeafOffDeleter = 40;
constexpr std::size_t kLeafOffVersionChainHead = 48;

// The stored byte counts of a leaf cell, derived from its fixed
// part (design-mvcc/06 section 1.2: the representation is a pure
// function of the lengths and the chain heads — there are no
// flag bits to disagree with them). A key whose chain head is
// set stores only its prefix; a value whose chain head is set
// stores nothing.
std::size_t leaf_stored_key_size(std::uint64_t key_length,
                                 PageId key_chain_head) {
    return key_chain_head == 0 ? static_cast<std::size_t>(key_length)
                               : kKeyPrefixBytes;
}
std::size_t leaf_stored_value_size(std::uint64_t value_length,
                                   PageId value_chain_head) {
    return value_chain_head == 0 ? static_cast<std::size_t>(value_length)
                                 : 0;
}

std::uint32_t page_checksum(std::span<const std::byte, kPageSize> img) {
    Crc32c crc;
    crc.update(img.subspan(0, kOffChecksum));
    constexpr std::array<std::byte, 4> zeros{};
    crc.update(zeros);
    crc.update(img.subspan(kOffChecksum + 4,
                            kPageSize - (kOffChecksum + 4)));
    return crc.value();
}

}  // namespace

// ------------------------------------------------------------------
// Tree page (the meta page codec lives in storage/meta_page.cpp)
// ------------------------------------------------------------------

void TreePage::init(std::span<std::byte, kPageSize> image, PageType type,
                    std::uint16_t level, const KeyDescriptor& high_key) {
    // The header carries the stored length explicitly, so a
    // complete high key is stored whole whatever its length;
    // a chained one stores exactly the prefix (design-mvcc/06
    // section 4.2). (Internal CELLS differ: they carry no
    // stored length, so their stored size is derived — see
    // internal_stored_size.)
    assert(high_key.stored.size() ==
           (high_key.total_length == 0
                ? 0
                : high_key.chain_head != 0
                      ? kKeyPrefixBytes
                      : static_cast<std::size_t>(high_key.total_length)));
    std::fill(image.begin(), image.end(), std::byte{0});
    image[kOffType] = static_cast<std::byte>(type);
    image[kOffFlags] = static_cast<std::byte>(kFlagInitialized);
    store_u16(image, kOffLevel, level);
    store_u16(image, kOffCellCount, 0);
    store_u16(image, kOffContentStart, static_cast<std::uint16_t>(kPageSize));
    store_u16(image, kOffHighKeyLen,
              static_cast<std::uint16_t>(high_key.stored.size()));
    store_u64(image, kOffHighKeyTotal, high_key.total_length);
    store_u64(image, kOffHighKeyChainHead, high_key.chain_head);
    if (!high_key.stored.empty()) {
        std::copy(high_key.stored.begin(), high_key.stored.end(),
                  image.begin() + static_cast<std::ptrdiff_t>(kHeaderSize));
    }
}

bool TreePage::verify_checksum(std::span<const std::byte, kPageSize> image) {
    return load_u32(image, kOffChecksum) == page_checksum(image);
}

void TreePage::seal_checksum() {
    store_u32(image_, kOffChecksum, page_checksum(image_));
}

PageType TreePage::type() const {
    return static_cast<PageType>(std::to_integer<unsigned>(image_[kOffType]));
}

std::uint16_t TreePage::level() const { return load_u16(image_, kOffLevel); }

std::uint16_t TreePage::cell_count() const {
    return load_u16(image_, kOffCellCount);
}

std::uint16_t TreePage::content_start() const {
    return load_u16(image_, kOffContentStart);
}

Lsn TreePage::page_lsn() const { return load_u64(image_, kOffPageLsn); }

Lsn TreePage::page_lsn_of(std::span<const std::byte, kPageSize> image) {
    return load_u64(image, kOffPageLsn);
}

void TreePage::set_page_lsn(Lsn lsn) { store_u64(image_, kOffPageLsn, lsn); }

PageId TreePage::right_link() const {
    return load_u64(image_, kOffRightLink);
}

void TreePage::set_right_link(PageId page) {
    store_u64(image_, kOffRightLink, page);
}

std::uint16_t TreePage::high_key_length() const {
    return load_u16(image_, kOffHighKeyLen);
}

std::span<const std::byte> TreePage::high_key() const {
    // The stored length is an on-page field: a damaged page can
    // claim more bytes than the page holds. Clamp to the page —
    // a well-formed page's high key always fits, so the clamp is
    // a no-op there, and a damaged page yields a truncated (but
    // in-bounds) span instead of an out-of-page view. The same
    // defensive clamping is applied throughout the cell parsing
    // below (slot_offset, cell_size_at, cell_content, leaf_cell,
    // internal_cell): the parsers run on pages whose damage the
    // open path deliberately tolerates (03 section 3.2), so no
    // on-page count, offset, or length may be trusted past the
    // page end.
    const std::size_t stored = std::min<std::size_t>(
        high_key_length(), kPageSize - kHeaderSize);
    return std::span<const std::byte>(image_).subspan(kHeaderSize,
                                                      stored);
}

std::uint64_t TreePage::high_key_total_length() const {
    return load_u64(image_, kOffHighKeyTotal);
}

PageId TreePage::high_key_chain_head() const {
    return load_u64(image_, kOffHighKeyChainHead);
}

KeyDescriptor TreePage::high_key_descriptor() const {
    return KeyDescriptor{high_key(), high_key_total_length(),
                         high_key_chain_head()};
}

std::uint16_t TreePage::free_space() const {
    const std::size_t slots_end = slots_begin() + kSlotSize * cell_count();
    return static_cast<std::uint16_t>(content_start() - slots_end);
}

std::size_t TreePage::live_content_bytes() const {
    std::size_t total = 0;
    for (std::size_t i = 0; i < cell_count(); ++i) {
        total += cell_size_at(slot_offset(i));
    }
    return total;
}

bool TreePage::fits(std::size_t cell_content_size) const {
    const std::size_t used = kHeaderSize + high_key_length() +
                             kSlotSize * (cell_count() + 1) +
                             live_content_bytes() + cell_content_size;
    return used <= kPageSize;
}

std::uint16_t TreePage::slot_offset(std::size_t slot) const {
    // The slot array's position derives from on-page fields (the
    // high-key length and, through the caller's loop bound, the
    // cell count); on a damaged page the entry can fall outside
    // the page. Report offset 0 then — parsing proceeds on
    // in-bounds bytes (the header, misread as a cell) and the
    // damage surfaces through the ordinary value checks, never
    // through an out-of-page read.
    const std::size_t pos = slots_begin() + kSlotSize * slot;
    if (pos + kSlotSize > kPageSize) return 0;
    return load_u16(image_, pos);
}

void TreePage::write_slot(std::size_t slot, std::uint16_t offset) {
    const std::size_t pos = slots_begin() + kSlotSize * slot;
    if (pos + kSlotSize > kPageSize) return;
    store_u16(image_, pos, offset);
}

std::size_t TreePage::cell_size_at(std::uint16_t offset) const {
    // The offset comes from the slot array and the length fields
    // from the cell itself — both are on-page data. A cell whose
    // fixed part does not fit at its offset, or whose declared
    // stored bytes run past the page end, is damaged: report
    // only what genuinely remains in the page.
    if (offset >= kPageSize) return 0;
    const std::size_t remaining = kPageSize - offset;
    if (type() == PageType::kLeaf) {
        if (remaining < kLeafCellOverhead) return 0;
        const std::uint64_t k = load_u64(image_, offset + kLeafOffKeyLength);
        const PageId k_head = load_u64(image_, offset + kLeafOffKeyChainHead);
        const std::uint64_t v =
            load_u64(image_, offset + kLeafOffValueLength);
        const PageId v_head =
            load_u64(image_, offset + kLeafOffValueChainHead);
        const std::size_t size =
            kLeafCellOverhead +
            std::min(leaf_stored_key_size(k, k_head), kPageSize) +
            std::min(leaf_stored_value_size(v, v_head), kPageSize);
        return std::min(size, remaining);
    }
    if (remaining < kInternalCellOverhead) return 0;
    const std::uint64_t total = load_u64(image_, offset + kIntOffTotalLength);
    return std::min(kInternalCellOverhead + internal_stored_size(total),
                    remaining);
}

std::span<const std::byte> TreePage::cell_content(std::size_t slot) const {
    const std::uint16_t off = slot_offset(slot);
    // slot_offset and cell_size_at are both page-bounded, so the
    // subspan is always inside the page.
    return std::span<const std::byte>(image_).subspan(off, cell_size_at(off));
}

TreePage::LeafCell TreePage::leaf_cell(std::size_t slot) const {
    const std::span<const std::byte> content = cell_content(slot);
    LeafCell cell;
    if (content.size() < kLeafCellOverhead) {
        // The cell's fixed part does not fit in the page (damaged
        // slot offset or length fields): decode as an empty cell
        // rather than reading past the content.
        return cell;
    }
    cell.key_length = load_u64(content, kLeafOffKeyLength);
    cell.key_chain_head = load_u64(content, kLeafOffKeyChainHead);
    cell.value_length = load_u64(content, kLeafOffValueLength);
    cell.value_chain_head = load_u64(content, kLeafOffValueChainHead);
    cell.creator = load_u64(content, kLeafOffCreator);
    cell.deleter = load_u64(content, kLeafOffDeleter);
    cell.version_chain_head = load_u64(content, kLeafOffVersionChainHead);
    // The stored sizes derive from the declared total lengths:
    // on a damaged page they can exceed the bytes the cell
    // actually has in the page. Clamp both spans to the content
    // (a well-formed cell never triggers the clamp) so the
    // returned views always stay inside the page.
    const std::size_t avail = content.size() - kLeafCellOverhead;
    const std::size_t stored_key =
        std::min(leaf_stored_key_size(cell.key_length, cell.key_chain_head),
                 avail);
    const std::size_t stored_value = std::min(
        leaf_stored_value_size(cell.value_length, cell.value_chain_head),
        avail - stored_key);
    cell.key = content.subspan(kLeafCellOverhead, stored_key);
    cell.value = content.subspan(kLeafCellOverhead + stored_key,
                                 stored_value);
    return cell;
}

TreePage::InternalCell TreePage::internal_cell(std::size_t slot) const {
    const std::span<const std::byte> content = cell_content(slot);
    InternalCell cell;
    if (content.size() < kInternalCellOverhead) {
        // As in leaf_cell: a fixed part that does not fit means
        // a damaged page; decode as an empty cell.
        return cell;
    }
    cell.key_length = load_u64(content, kIntOffTotalLength);
    cell.key_chain_head = load_u64(content, kIntOffChainHead);
    cell.child = load_u64(content, kIntOffChild);
    cell.key = content.subspan(
        kInternalCellOverhead,
        std::min(internal_stored_size(cell.key_length),
                 content.size() - kInternalCellOverhead));
    return cell;
}

bool TreePage::insert_cell(std::size_t pos,
                           std::span<const std::byte> content) {
    assert(pos <= cell_count());
    if (content.size() + kSlotSize > free_space()) {
        if (!fits(content.size())) return false;
        compact();
    }
    if (content.size() > content_start()) {
        // The content cannot start below offset 0; on a damaged
        // page (a content_start field smaller than the cell)
        // refuse the insert rather than computing a wrapped
        // start and copying out of page.
        return false;
    }
    const std::uint16_t new_start = static_cast<std::uint16_t>(
        content_start() - content.size());
    if (new_start < slots_begin() + kSlotSize * cell_count()) {
        // The new content would overwrite the slot array: the
        // page's layout fields disagree (damage), refuse.
        return false;
    }
    std::copy(content.begin(), content.end(),
              image_.begin() + static_cast<std::ptrdiff_t>(new_start));
    for (std::size_t i = cell_count(); i > pos; --i) {
        write_slot(i, slot_offset(i - 1));
    }
    write_slot(pos, new_start);
    store_u16(image_, kOffCellCount,
              static_cast<std::uint16_t>(cell_count() + 1));
    store_u16(image_, kOffContentStart, new_start);
    return true;
}

bool TreePage::insert_leaf_cell(std::size_t pos,
                                const LeafCellData& cell) {
    // The stored bytes are what the cell carries in this page,
    // and the read side derives their size from the totals and
    // chain heads (leaf_stored_key_size / leaf_stored_value_size
    // above), so the spans handed in must be exactly the stored
    // representation of design-mvcc/06 section 3.1: the whole
    // string when there is no chain, the 64-byte prefix (keys)
    // or nothing (values) when there is.
    assert(cell.key_chain_head != 0 ||
           cell.key_length == cell.key.size());
    assert(cell.value_chain_head != 0 ||
           cell.value_length == cell.value.size());
    assert(cell.key_chain_head == 0 ||
           cell.key.size() == kKeyPrefixBytes);
    assert(cell.value_chain_head == 0 || cell.value.empty());
    assert(cell.key.size() <= kKeyInlineMax);
    assert(cell.value.size() <= kAbsoluteMaxValueSize);
    std::vector<std::byte> content(kLeafCellOverhead + cell.key.size() +
                                   cell.value.size());
    store_u64(content, kLeafOffKeyLength, cell.key_length);
    store_u64(content, kLeafOffKeyChainHead, cell.key_chain_head);
    store_u64(content, kLeafOffValueLength, cell.value_length);
    store_u64(content, kLeafOffValueChainHead, cell.value_chain_head);
    store_u64(content, kLeafOffCreator, cell.creator);
    store_u64(content, kLeafOffDeleter, cell.deleter);
    store_u64(content, kLeafOffVersionChainHead, cell.version_chain_head);
    std::copy(cell.key.begin(), cell.key.end(),
              content.begin() +
                  static_cast<std::ptrdiff_t>(kLeafCellOverhead));
    std::copy(cell.value.begin(), cell.value.end(),
              content.begin() + static_cast<std::ptrdiff_t>(
                                    kLeafCellOverhead + cell.key.size()));
    return insert_cell(pos, content);
}

void TreePage::set_leaf_deleter(std::size_t slot, TxId deleter) {
    assert(slot < cell_count());
    // Refuse when the slot ENTRY itself lies outside the page:
    // slot_offset() reports its 0 sentinel then, and writing at
    // 0 + field offset would land in the page header. A slot
    // entry that is in the page but whose offset points at
    // damaged content is the separate case the bounds check
    // below covers.
    const std::size_t entry = slots_begin() + kSlotSize * slot;
    if (entry + kSlotSize > kPageSize) return;  // damaged page
    const std::size_t at = slot_offset(slot) + kLeafOffDeleter;
    if (at + sizeof(std::uint64_t) > kPageSize) return;  // damaged page
    store_u64(image_, at, deleter);
}

void TreePage::set_leaf_version_chain_head(std::size_t slot, PageId head) {
    assert(slot < cell_count());
    // As in set_leaf_deleter: an out-of-page slot entry means
    // slot_offset() is the 0 sentinel, not a real cell offset.
    const std::size_t entry = slots_begin() + kSlotSize * slot;
    if (entry + kSlotSize > kPageSize) return;  // damaged page
    const std::size_t at = slot_offset(slot) + kLeafOffVersionChainHead;
    if (at + sizeof(std::uint64_t) > kPageSize) return;  // damaged page
    store_u64(image_, at, head);
}

bool TreePage::insert_internal_cell(std::size_t pos,
                                    const KeyDescriptor& key, PageId child) {
    assert(pos >= 1);
    assert(key.total_length >= 1);  // separators are never empty
    assert(key.stored.size() == internal_stored_size(key.total_length));
    assert(key.chain_head != 0 || key.stored.size() == key.total_length);
    std::vector<std::byte> content(kInternalCellOverhead +
                                   key.stored.size());
    store_u64(content, kIntOffTotalLength, key.total_length);
    store_u64(content, kIntOffChainHead, key.chain_head);
    store_u64(content, kIntOffChild, child);
    std::copy(key.stored.begin(), key.stored.end(),
              content.begin() +
                  static_cast<std::ptrdiff_t>(kInternalCellOverhead));
    return insert_cell(pos, content);
}

bool TreePage::set_leftmost_child(PageId child) {
    if (cell_count() > 0) {
        // The pseudo-cell's content size is fixed; overwrite in place.
        // Refuse when slot 0's ENTRY itself lies outside the
        // page (slot_offset() would report its 0 sentinel and
        // the write would land in the page header).
        const std::size_t entry = slots_begin();
        if (entry + kSlotSize > kPageSize) return false;
        const std::size_t at = slot_offset(0) + kIntOffChild;
        if (at + sizeof(std::uint64_t) > kPageSize) return false;
        store_u64(image_, at, child);
        return true;
    }
    std::array<std::byte, kInternalCellOverhead> content{};
    store_u64(content, kIntOffTotalLength, 0);
    store_u64(content, kIntOffChainHead, 0);
    store_u64(content, kIntOffChild, child);
    return insert_cell(0, content);
}

void TreePage::erase_cell(std::size_t pos) {
    assert(pos < cell_count());
    for (std::size_t i = pos; i + 1 < cell_count(); ++i) {
        write_slot(i, slot_offset(i + 1));
    }
    store_u16(image_, kOffCellCount,
              static_cast<std::uint16_t>(cell_count() - 1));
}

// ------------------------------------------------------------------
// Overflow page (design-mvcc/06 section 2.1)
// ------------------------------------------------------------------

namespace {

// Overflow header field offsets (design-mvcc/06 section 2.1).
constexpr std::size_t kOvOffKind = 2;
constexpr std::size_t kOvOffPayloadLength = 4;
constexpr std::size_t kOvOffPageLsn = 8;
constexpr std::size_t kOvOffNextPage = 16;
constexpr std::size_t kOvOffTotalLength = 24;
constexpr std::size_t kOvOffPreviousBatch = 32;
constexpr std::size_t kOvOffChecksum = 60;
constexpr std::size_t kOvOffPayload = 64;

constexpr std::uint8_t kOvFlagInitialized = 1;
// Flags bit 1: a streamed chain page (design-mvcc/06 section
// 2.1, design-mvcc/08 section 3.2).
constexpr std::uint8_t kOvFlagStreamed = 2;

std::uint32_t overflow_checksum(
    std::span<const std::byte, kPageSize> img) {
    Crc32c crc;
    crc.update(img.subspan(0, kOvOffChecksum));
    constexpr std::array<std::byte, 4> zeros{};
    crc.update(zeros);
    crc.update(img.subspan(kOvOffChecksum + 4,
                            kPageSize - (kOvOffChecksum + 4)));
    return crc.value();
}

}  // namespace

void OverflowPage::init(std::span<std::byte, kPageSize> image,
                        std::uint16_t kind, PageId next_page,
                        std::uint64_t total_length,
                        std::span<const std::byte> payload,
                        PageId previous_batch_head, bool streamed) {
    assert(kind == kChainKindValue || kind == kChainKindKey ||
           kind == kChainKindVersion);
    assert(payload.size() <= kOverflowPayloadSize);
    std::fill(image.begin(), image.end(), std::byte{0});
    image[kOffType] = static_cast<std::byte>(kOverflowPageType);
    image[kOffFlags] = static_cast<std::byte>(
        kOvFlagInitialized | (streamed ? kOvFlagStreamed : 0));
    store_u16(image, kOvOffKind, kind);
    store_u16(image, kOvOffPayloadLength,
              static_cast<std::uint16_t>(payload.size()));
    store_u64(image, kOvOffNextPage, next_page);
    store_u64(image, kOvOffTotalLength, total_length);
    store_u64(image, kOvOffPreviousBatch, previous_batch_head);
    if (!payload.empty()) {
        std::copy(payload.begin(), payload.end(),
                  image.begin() + static_cast<std::ptrdiff_t>(kOvOffPayload));
    }
}

bool OverflowPage::verify_checksum(
    std::span<const std::byte, kPageSize> image) {
    return load_u32(image, kOvOffChecksum) == overflow_checksum(image);
}

void OverflowPage::seal_checksum() {
    store_u32(image_, kOvOffChecksum, overflow_checksum(image_));
}

std::uint16_t OverflowPage::kind() const {
    return load_u16(image_, kOvOffKind);
}

std::uint16_t OverflowPage::payload_length() const {
    return load_u16(image_, kOvOffPayloadLength);
}

Lsn OverflowPage::page_lsn() const { return load_u64(image_, kOvOffPageLsn); }

void OverflowPage::set_page_lsn(Lsn lsn) {
    store_u64(image_, kOvOffPageLsn, lsn);
}

PageId OverflowPage::next_page() const {
    return load_u64(image_, kOvOffNextPage);
}

void OverflowPage::set_next_page(PageId next) {
    store_u64(image_, kOvOffNextPage, next);
}

bool OverflowPage::streamed() const {
    return (std::to_integer<unsigned>(image_[kOffFlags]) &
            kOvFlagStreamed) != 0;
}

std::uint64_t OverflowPage::total_length() const {
    return load_u64(image_, kOvOffTotalLength);
}

PageId OverflowPage::previous_batch_head() const {
    return load_u64(image_, kOvOffPreviousBatch);
}

void OverflowPage::set_previous_batch_head(PageId head) {
    store_u64(image_, kOvOffPreviousBatch, head);
}

std::span<const std::byte> OverflowPage::payload() const {
    // The payload length is an on-page field; clamp it to the
    // payload area so a damaged page cannot produce a view past
    // the page end (a well-formed page never triggers the clamp).
    const std::size_t stored =
        std::min<std::size_t>(payload_length(), kOverflowPayloadSize);
    return std::span<const std::byte>(image_).subspan(kOvOffPayload,
                                                      stored);
}

bool verify_page_checksum(std::span<const std::byte, kPageSize> image) {
    if (OverflowPage::is_overflow_image(image)) {
        return OverflowPage::verify_checksum(image);
    }
    return TreePage::verify_checksum(image);
}

void seal_page_checksum(std::span<std::byte, kPageSize> image) {
    if (OverflowPage::is_overflow_image(image)) {
        OverflowPage(image).seal_checksum();
    } else {
        TreePage(image).seal_checksum();
    }
}

void TreePage::compact() {
    const std::size_t count = cell_count();
    std::vector<std::uint16_t> new_offsets(count);
    PageImage scratch{};
    std::size_t write = kPageSize;
    for (std::size_t i = 0; i < count; ++i) {
        const std::uint16_t off = slot_offset(i);
        const std::size_t size = cell_size_at(off);
        if (size > write) {
            // The live cells claim more bytes than the page
            // holds (damaged count/offset/length fields): leave
            // the page untouched rather than wrapping the write
            // cursor out of the scratch image.
            return;
        }
        write -= size;
        std::copy(image_.begin() + off,
                  image_.begin() + static_cast<std::ptrdiff_t>(off + size),
                  scratch.begin() + static_cast<std::ptrdiff_t>(write));
        new_offsets[i] = static_cast<std::uint16_t>(write);
    }
    std::copy(scratch.begin() + write, scratch.begin() + kPageSize,
              image_.begin() + write);
    for (std::size_t i = 0; i < count; ++i) {
        write_slot(i, new_offsets[i]);
    }
    store_u16(image_, kOffContentStart, write);
}

}  // namespace jomodb
