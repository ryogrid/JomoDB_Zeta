#pragma once

// Page layer: constants and the slotted tree page layout of
// 02-files-and-pages.md, with the leaf cell format of
// design-mvcc/01 section 3.1 as revised by design-mvcc/06
// section 3.1 (versioned cells: a 56-byte fixed part carrying
// the total key/value lengths, the overflow chain heads, the
// creator/deleter transaction IDs, and the version chain head
// of 01 section 3.4's spill batches), the internal cell and
// high-key formats of design-mvcc/06 section 4.2 (separator
// descriptors: total length, chain head, stored prefix), and
// the overflow page format of design-mvcc/06 section 2.1. This
// layer knows byte formats only — no files, no buffer pool, no
// tree logic (the tree's descent / split logic builds on these
// primitives). The meta page codec lives in
// storage/meta_page.hpp (format version 2 there).

#include <array>
#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

#include "jomodb/jomodb.hpp"

namespace jomodb {

using PageId = std::uint64_t;
using Lsn = std::uint64_t;
using TxId = std::uint64_t;

// Fixed constants (02-files-and-pages.md section 5).
// kMaxKeySize and kMaxValueSize are API-contract constants and
// live in the public header.
inline constexpr std::size_t kPageSize = 4096;
inline constexpr std::size_t kHeaderSize = 64;
inline constexpr std::size_t kSlotSize = 2;
// The leaf cell's fixed part (design-mvcc/06 section 3.1): key
// total length, key chain head, value total length, value chain
// head, creator TxId, deleter TxId, version chain head — seven
// 8-byte fields. The version chain head (design-mvcc/01 section
// 3.4) names the key's newest spill batch and is meaningful
// only on the OLDEST cell of a key's in-leaf segment; it is 0
// in every other cell.
inline constexpr std::size_t kLeafCellOverhead = 56;
// The version-spill placement budget (design-mvcc/01 section
// 3.4): a group-growing operation whose result would exceed
// the high mark first spills the group's oldest versions into
// one overflow batch, down to at most the low mark. Placement
// policy, not format — a database written under one budget
// reads correctly under another.
inline constexpr std::size_t kVersionSpillHighBytes = 1536;
inline constexpr std::size_t kVersionSpillLowBytes = 768;
// The internal cell's fixed part (design-mvcc/06 section 4.2):
// separator total length, separator chain head, child PageID —
// three 8-byte fields, then the stored separator bytes.
inline constexpr std::size_t kInternalCellOverhead = 24;
// Overflow thresholds (design-mvcc/06 section 1.2): a key of at
// most kKeyInlineMax bytes is stored whole in its cell; a longer
// key stores only its first kKeyPrefixBytes bytes in the cell
// and the rest in a key overflow chain. A value of at most
// kValueInlineMax bytes is stored in its cell, and only in the
// newest version of its key (design-mvcc/06 section 3.4); any
// other value lives whole in a value overflow chain. The
// thresholds are format constants, not configuration.
inline constexpr std::size_t kKeyInlineMax = 1024;
inline constexpr std::size_t kKeyPrefixBytes = 64;
inline constexpr std::size_t kValueInlineMax = 1024;
// The largest value any leaf can hold: an otherwise empty
// rightmost leaf (no high key) with a 1-byte key — header + one
// slot + the cell's fixed part + the key byte. (Under the old
// 4-byte cell overhead this was 4,025; the version metadata of
// design-mvcc/01 section 3.1 costs 52 of those bytes.)
inline constexpr std::size_t kAbsoluteMaxValueSize =
    kPageSize - kHeaderSize - kSlotSize - kLeafCellOverhead - 1;

inline constexpr PageId kNoPage = 0;  // null PageId (right link "none")

using PageImage = std::array<std::byte, kPageSize>;

// Overflow pages (design-mvcc/06 section 2.1): page type 3,
// a 64-byte header (mirroring the tree header's field positions
// where they coincide, so the page LSN handling stays uniform)
// and 4,032 payload bytes per page. The chain-kind field
// distinguishes the two chain families of section 2.3.
inline constexpr std::uint8_t kOverflowPageType = 3;
inline constexpr std::size_t kOverflowHeaderSize = 64;
inline constexpr std::size_t kOverflowPayloadSize =
    kPageSize - kOverflowHeaderSize;  // 4,032
inline constexpr std::uint16_t kChainKindValue = 1;
inline constexpr std::uint16_t kChainKindKey = 2;
// A version chain (design-mvcc/01 section 3.4): one spill
// batch — a byte string of version records, newest first. The
// batch's first page also carries the previous-batch head in
// the overflow header's offset-32 field (design-mvcc/06
// section 2.1).
inline constexpr std::uint16_t kChainKindVersion = 3;

// A stored key descriptor (design-mvcc/06 sections 3.1, 4.2 and
// 4.4): the bytes physically stored in a cell or a page header,
// the total length of the byte string they denote, and the
// overflow chain holding the rest of the string (0 iff the
// stored bytes are the whole string). A total length of 0
// denotes "no string" (the leftmost pseudo-cell, a page with no
// high key); real keys and separators are never empty. The
// representation is a pure function of the string and the
// section 1.2 thresholds: stored length is the total length
// when the chain head is 0, else kKeyPrefixBytes.
struct KeyDescriptor {
    std::span<const std::byte> stored;
    std::uint64_t total_length = 0;
    PageId chain_head = 0;

    bool complete() const { return chain_head == 0; }
};

// The owned form of a version's value representation
// (design-mvcc/06 sections 1.2 and 3.1): the bytes stored in
// the version's cell (the whole value when chain_head is 0,
// nothing when it is not), the value's total length, and the
// value overflow chain's head PageID (0 iff the value is
// stored in the cell).
struct ValueData {
    std::vector<std::byte> stored;
    std::uint64_t total_length = 0;
    PageId chain_head = 0;

    bool operator==(const ValueData&) const = default;
};

// ------------------------------------------------------------------
// Tree page (pages >= 2; pages 0 and 1 are the meta copies,
// storage/meta_page.hpp), 02-files-and-pages.md section 3.
// ------------------------------------------------------------------

enum class PageType : std::uint8_t {
    kLeaf = 1,
    kInternal = 2,
    kOverflow = 3,  // design-mvcc/06 section 2.1; OverflowPage below
};

// A view over one page image. Does not own the bytes; the caller (the
// buffer pool guard, or a local image) keeps them alive.
class TreePage {
  public:
    explicit TreePage(std::span<std::byte, kPageSize> image)
        : image_(image) {}

    // Formats `image` as an empty page of the given type and level
    // with the given high key (a descriptor with total length 0 =
    // no high key, the rightmost node on its level). The checksum
    // field is left zero; whoever writes the page to disk seals it
    // first (the buffer pool's write-back seals its copy; see 04
    // section 5). Precondition: the descriptor's stored bytes are
    // the first min(total_length, kKeyPrefixBytes) bytes of the
    // high key (its whole length when the chain head is 0).
    static void init(std::span<std::byte, kPageSize> image, PageType type,
                     std::uint16_t level, const KeyDescriptor& high_key);

    // The checksum covers the whole page with the checksum field
    // treated as zero (02 section 3.1).
    static bool verify_checksum(
        std::span<const std::byte, kPageSize> image);
    void seal_checksum();

    // Header fields.
    PageType type() const;
    std::uint16_t level() const;
    std::uint16_t cell_count() const;
    std::uint16_t content_start() const;
    Lsn page_lsn() const;
    void set_page_lsn(Lsn lsn);
    // The page LSN of an image the caller holds only const (a
    // captured before-image in the WAL capture path, a PageImage
    // record's payload in recovery): the same field page_lsn()
    // reads, without needing a mutable view.
    static Lsn page_lsn_of(std::span<const std::byte, kPageSize> image);
    PageId right_link() const;
    void set_right_link(PageId page);
    // The high key's STORED length and bytes (design-mvcc/06
    // section 4.2: the stored prefix at offset 64, its length at
    // offset 24), and the descriptor fields the header also
    // carries (total length at offset 32, chain head at 40).
    std::uint16_t high_key_length() const;
    std::span<const std::byte> high_key() const;
    std::uint64_t high_key_total_length() const;
    PageId high_key_chain_head() const;
    KeyDescriptor high_key_descriptor() const;

    // The free gap between the end of the slot array and
    // content_start. Holes left by erased cells are not included.
    std::uint16_t free_space() const;
    // Sum of the live cell content sizes (holes excluded).
    std::size_t live_content_bytes() const;
    // Would a cell of this content size fit, compacting first if
    // needed? (02 section 5's fit rule, at page granularity.)
    bool fits(std::size_t cell_content_size) const;

    // Cells, in slot (= key) order.
    std::span<const std::byte> cell_content(std::size_t slot) const;

    // One leaf cell, decoded (design-mvcc/06 section 3.1). The
    // total lengths are the full key/value lengths; `key` and
    // `value` are the bytes stored in this cell — the whole key
    // or value when the matching chain head is 0, a key prefix
    // (or nothing, for a value) when it is not.
    struct LeafCell {
        std::uint64_t key_length = 0;
        PageId key_chain_head = 0;
        std::uint64_t value_length = 0;
        PageId value_chain_head = 0;
        TxId creator = 0;
        TxId deleter = 0;
        // The newest spill batch of this key's version group
        // (design-mvcc/01 section 3.4); meaningful only on the
        // group's oldest cell, 0 elsewhere.
        PageId version_chain_head = 0;
        std::span<const std::byte> key;
        std::span<const std::byte> value;
    };
    LeafCell leaf_cell(std::size_t slot) const;

    // The write-side form of a leaf cell: everything
    // insert_leaf_cell needs. The key/value spans are the STORED
    // bytes; the totals are the full lengths (equal to the span
    // sizes whenever the matching chain head is 0).
    struct LeafCellData {
        std::span<const std::byte> key;
        std::span<const std::byte> value;
        std::uint64_t key_length = 0;
        std::uint64_t value_length = 0;
        PageId key_chain_head = 0;
        PageId value_chain_head = 0;
        TxId creator = 0;
        TxId deleter = 0;
        PageId version_chain_head = 0;
    };

    // One internal cell, decoded (design-mvcc/06 section 4.2):
    // `key` is the stored separator bytes (empty for slot 0, the
    // pseudo-cell), key_length the separator string's total
    // length, key_chain_head its overflow chain (0 iff the
    // separator is fully stored).
    struct InternalCell {
        std::span<const std::byte> key;
        std::uint64_t key_length = 0;
        PageId key_chain_head = 0;
        PageId child = 0;

        KeyDescriptor descriptor() const {
            return KeyDescriptor{key, key_length, key_chain_head};
        }
    };
    InternalCell internal_cell(std::size_t slot) const;

    // Inserts a cell at slot position `pos` (0..cell_count), shifting
    // later slots up. Compacts the page first if the free gap is too
    // small but the live bytes fit. Returns false if the cell does
    // not fit even after compaction — the tree treats that as the
    // split trigger (03 section 5), so it is not an error here.
    // NOTES (Phase 1 choice, design-silent): the bool result keeps
    // "page full" out of the error taxonomy at this layer.
    bool insert_leaf_cell(std::size_t pos, const LeafCellData& cell);
    // Rewrites the deleter field of the leaf cell at `slot` in
    // place (design-mvcc/01 section 5.3: a Delete only ever marks;
    // undo only ever unmarks). The field sits at a fixed offset
    // in the cell's fixed part, so no other byte moves.
    void set_leaf_deleter(std::size_t slot, TxId deleter);
    // Rewrites the version chain head of the leaf cell at
    // `slot` in place (design-mvcc/01 section 3.4): the spill,
    // batch-copy and vacuum paths move a group's batch link
    // between cells — onto the new oldest cell when the old one
    // leaves, or onto the cell a spill leaves behind — without
    // disturbing any other byte of the cell.
    void set_leaf_version_chain_head(std::size_t slot, PageId head);
    // Separator cells live in slots 1..n; slot 0 is the pseudo-cell
    // (see set_leftmost_child). Precondition: pos >= 1, and the
    // descriptor's stored bytes are the separator's first
    // min(total_length, kKeyPrefixBytes) bytes.
    bool insert_internal_cell(std::size_t pos, const KeyDescriptor& key,
                              PageId child);
    // Writes slot 0's pseudo-cell (total length 0, no chain, child
    // only). Creates it if the page is empty; afterwards overwrites
    // the child in place (the content size is fixed at
    // kInternalCellOverhead bytes).
    bool set_leftmost_child(PageId child);

    // Removes the slot; the content bytes become a hole until the
    // next compaction (02 section 3).
    void erase_cell(std::size_t pos);

    // Rewrites cell contents contiguously against the end of the
    // page, in slot order, reclaiming holes.
    void compact();

  private:
    std::size_t slots_begin() const { return kHeaderSize + high_key_length(); }
    std::uint16_t slot_offset(std::size_t slot) const;
    void write_slot(std::size_t slot, std::uint16_t offset);
    std::size_t cell_size_at(std::uint16_t offset) const;
    bool insert_cell(std::size_t pos, std::span<const std::byte> content);

    std::span<std::byte, kPageSize> image_;
};

// ------------------------------------------------------------------
// Overflow page (design-mvcc/06 section 2.1): one contiguous run
// of one byte string's bytes. Write-once: a page is created with
// its final content and never modified afterwards, so this codec
// has an init and field readers but no mutators beyond the page
// LSN stamp the publication path shares with tree pages. The
// exceptions are the previous-batch head of a version chain's
// first page (design-mvcc/06 section 2.2): the severing and
// batch-copy paths rewrite that one field, always as a logged
// system PageRewrite of the whole page — and the next pointer
// of a streamed chain's page (design-mvcc/08 section 3.2),
// written once, before the page's publication, by the chain
// writer that is assembling it.
// ------------------------------------------------------------------

class OverflowPage {
  public:
    explicit OverflowPage(std::span<std::byte, kPageSize> image)
        : image_(image) {}

    // Formats `image` as an overflow page holding `payload`
    // (at most kOverflowPayloadSize bytes) of the chain of kind
    // `kind` (kChainKindValue / kChainKindKey /
    // kChainKindVersion), with `next_page` naming the chain's
    // next page (0 = last) and `total_length` the whole string's
    // length (identical in every page of the chain).
    // `previous_batch_head` is the version-chain link of
    // design-mvcc/06 section 2.1: meaningful only on a version
    // chain's FIRST page (the caller passes 0 for every other
    // page and kind). The checksum field is left zero; the
    // buffer pool's write-back seals it, as for tree pages.
    // `streamed` sets flags bit 1 (design-mvcc/06 section 2.1,
    // design-mvcc/08 section 3.2): the page belongs to a value
    // chain a stream_put is assembling incrementally, and its
    // `total_length` argument is then the CUMULATIVE length —
    // the bytes stored up to and including this page — not the
    // whole string's length.
    static void init(std::span<std::byte, kPageSize> image,
                     std::uint16_t kind, PageId next_page,
                     std::uint64_t total_length,
                     std::span<const std::byte> payload,
                     PageId previous_batch_head = 0,
                     bool streamed = false);

    // The checksum covers the whole page with the checksum field
    // (at offset 60) treated as zero (design-mvcc/06 section 2.1).
    static bool verify_checksum(
        std::span<const std::byte, kPageSize> image);
    void seal_checksum();

    static bool is_overflow_image(
        std::span<const std::byte, kPageSize> image) {
        return image[0] == static_cast<std::byte>(kOverflowPageType);
    }

    std::uint16_t kind() const;
    std::uint16_t payload_length() const;
    Lsn page_lsn() const;
    void set_page_lsn(Lsn lsn);
    PageId next_page() const;
    // The streamed-chain writer's one post-format field write
    // (design-mvcc/08 section 3.2): a page's next pointer is set
    // at the moment its successor is allocated, immediately
    // before the page's publication — after publication the
    // page is never modified, like every overflow page.
    void set_next_page(PageId next);
    std::uint64_t total_length() const;
    // Flags bit 1 (design-mvcc/06 section 2.1): this page
    // belongs to a streamed chain, so its total-length field
    // holds the cumulative length through this page rather
    // than the whole string's length. Every reader that
    // consults the total-length field consults this bit first.
    bool streamed() const;
    // The previous-batch head (offset 32): the next older
    // batch's head PageID on a version chain's first page, 0
    // for "no older batch" and on every other page.
    PageId previous_batch_head() const;
    void set_previous_batch_head(PageId head);
    std::span<const std::byte> payload() const;

  private:
    std::span<std::byte, kPageSize> image_;
};

// Checksum verification / sealing for a page of either format,
// dispatched on the type byte: the buffer pool's write-back and
// load paths are format-agnostic apart from this (the page LSN
// sits at offset 8 in both layouts). An image whose type byte is
// not 3 is treated as a tree page, exactly as before.
bool verify_page_checksum(std::span<const std::byte, kPageSize> image);
void seal_page_checksum(std::span<std::byte, kPageSize> image);

}  // namespace jomodb
