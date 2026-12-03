// Phase 1 unit tests: page format encode/decode round-trips,
// compaction, and checksum behaviour (09 Phase 1 acceptance).
// Plain main() + checks, standard library only.

#include <cstdio>
#include <cstring>
#include <string>
#include <string_view>
#include <vector>

#include "common/crc32c.hpp"
#include "storage/meta_page.hpp"
#include "storage/page.hpp"

namespace {

int failures = 0;

#define CHECK(cond)                                                     \
    do {                                                                \
        if (!(cond)) {                                                  \
            std::fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__,          \
                         __LINE__, #cond);                              \
            ++failures;                                                 \
        }                                                               \
    } while (0)

using namespace jomodb;

std::vector<std::byte> bytes_of(std::string_view s) {
    std::vector<std::byte> out;
    for (const char c : s) out.push_back(static_cast<std::byte>(c));
    return out;
}

std::string string_of(std::span<const std::byte> b) {
    std::string out;
    for (const std::byte c : b) out.push_back(static_cast<char>(c));
    return out;
}

// The page-layer write form of a cell whose key and value are
// stored whole (no overflow chains — chain heads 0, totals equal
// to the stored spans), with the given creator/deleter.
TreePage::LeafCellData whole_cell(std::span<const std::byte> key,
                                  std::span<const std::byte> value,
                                  TxId creator = 0, TxId deleter = 0) {
    TreePage::LeafCellData data;
    data.key = key;
    data.value = value;
    data.key_length = key.size();
    data.value_length = value.size();
    data.creator = creator;
    data.deleter = deleter;
    return data;
}

void store_u32_at(PageImage& img, std::size_t off, std::uint32_t v) {
    for (int i = 0; i < 4; ++i)
        img[off + i] = static_cast<std::byte>((v >> (8 * i)) & 0xFF);
}

void store_u64_at(PageImage& img, std::size_t off, std::uint64_t v) {
    for (int i = 0; i < 8; ++i)
        img[off + i] = static_cast<std::byte>((v >> (8 * i)) & 0xFF);
}

void meta_round_trip() {
    MetaPage meta;
    meta.generation = 11;
    meta.root_page_id = 7;
    meta.page_count = 42;
    meta.next_tx_id = 9;
    meta.last_checkpoint_lsn = 1000;
    meta.redo_start_lsn = 900;
    meta.log_start_lsn = 800;
    meta.log_segment_size = kLogSegmentSize;
    meta.fsm_snapshot_lsn = 950;
    meta.created_with_version = 3;
    meta.clean_shutdown = true;
    meta.log_end_at_shutdown = 1234;
    PageImage image;
    encode_meta_page(meta, image);
    auto decoded = decode_meta_page(image);
    CHECK(decoded.has_value());
    if (decoded) {
        CHECK(decoded.value().generation == 11);
        CHECK(decoded.value().root_page_id == 7);
        CHECK(decoded.value().page_count == 42);
        CHECK(decoded.value().next_tx_id == 9);
        CHECK(decoded.value().last_checkpoint_lsn == 1000);
        CHECK(decoded.value().redo_start_lsn == 900);
        CHECK(decoded.value().log_start_lsn == 800);
        CHECK(decoded.value().log_segment_size == kLogSegmentSize);
        CHECK(decoded.value().fsm_snapshot_lsn == 950);
        CHECK(decoded.value().created_with_version == 3);
        CHECK(decoded.value().clean_shutdown);
        CHECK(decoded.value().log_end_at_shutdown == 1234);
    }
    // A flipped byte anywhere in the covered range breaks the checksum.
    PageImage flipped = image;
    flipped[100] = flipped[100] ^ std::byte{0xFF};
    CHECK(!decode_meta_page(flipped).has_value());
    CHECK(decode_meta_page(flipped).error().error == Error::Corrupt);
    // So does a corrupted magic (the checksum catches it first).
    PageImage bad_magic = image;
    bad_magic[0] = std::byte{'X'};
    CHECK(!decode_meta_page(bad_magic).has_value());
}

// A format-1 meta page (the old single-copy layout: magic
// "JomoDB01", version 1, root/page_count/next_tx_id at the old
// offsets, checksum over [0, 4084)) must not decode: format 2
// rejects version 1 rather than migrating it (03 section 6.1).
void meta_v1_is_rejected() {
    PageImage image{};
    std::memcpy(image.data(), "JomoDB01", 8);
    store_u32_at(image, 8, 1);       // format version 1
    store_u32_at(image, 12, 4096);   // page size
    store_u64_at(image, 16, 1);      // root page ID (old offset)
    store_u64_at(image, 24, 2);      // page count (old offset)
    store_u64_at(image, 32, 1);      // next tx ID (old offset)
    const std::uint32_t crc =
        crc32c(std::span<const std::byte>(image).subspan(0, 4084));
    store_u32_at(image, 4084, crc);
    auto decoded = decode_meta_page(image);
    CHECK(!decoded.has_value());
    CHECK(decoded.error().error == Error::Corrupt);
}

PageImage meta_image_with(std::uint64_t generation, PageId root) {
    MetaPage meta;
    meta.generation = generation;
    meta.root_page_id = root;
    meta.page_count = 42;
    meta.next_tx_id = 9;
    meta.log_segment_size = kLogSegmentSize;
    PageImage image;
    encode_meta_page(meta, image);
    return image;
}

// Copy selection (03 section 6.5, rung 1): of two valid copies the
// higher generation wins; a torn copy loses to the surviving one
// whatever its generation; two torn copies are both-invalid.
void meta_copy_selection() {
    {
        auto selection = select_meta_page(meta_image_with(5, 7),
                                          meta_image_with(3, 8));
        CHECK(selection.any_valid());
        CHECK(selection.a_valid && selection.b_valid);
        CHECK(selection.newest_copy == MetaCopy::kA);
        CHECK(selection.meta.generation == 5);
        CHECK(selection.meta.root_page_id == 7);
    }
    {
        auto selection = select_meta_page(meta_image_with(3, 7),
                                          meta_image_with(5, 8));
        CHECK(selection.newest_copy == MetaCopy::kB);
        CHECK(selection.meta.generation == 5);
        CHECK(selection.meta.root_page_id == 8);
    }
    {
        // Copy B torn (a flipped byte in its covered range): copy
        // A wins despite holding the older generation.
        PageImage torn_b = meta_image_with(9, 8);
        torn_b[200] = torn_b[200] ^ std::byte{0xFF};
        auto selection = select_meta_page(meta_image_with(3, 7), torn_b);
        CHECK(selection.any_valid());
        CHECK(selection.a_valid && !selection.b_valid);
        CHECK(selection.newest_copy == MetaCopy::kA);
        CHECK(selection.meta.generation == 3);
    }
    {
        PageImage torn_a = meta_image_with(9, 7);
        torn_a[200] = torn_a[200] ^ std::byte{0xFF};
        PageImage torn_b = meta_image_with(10, 8);
        torn_b[300] = torn_b[300] ^ std::byte{0xFF};
        auto selection = select_meta_page(torn_a, torn_b);
        CHECK(selection.both_invalid());
        CHECK(!selection.a_valid && !selection.b_valid);
    }
    {
        // The publish sequence itself: creation leaves A at
        // generation 0 and B at generation 1; each publish writes
        // the alternate copy with generation + 1, and selection
        // tracks the latest throughout.
        PageImage a = meta_image_with(0, 7);
        PageImage b = meta_image_with(1, 7);
        CHECK(select_meta_page(a, b).newest_copy == MetaCopy::kB);
        a = meta_image_with(2, 7);
        auto s2 = select_meta_page(a, b);
        CHECK(s2.newest_copy == MetaCopy::kA && s2.meta.generation == 2);
        b = meta_image_with(3, 7);
        auto s3 = select_meta_page(a, b);
        CHECK(s3.newest_copy == MetaCopy::kB && s3.meta.generation == 3);
    }
}

void leaf_round_trip() {
    PageImage image;
    const auto hk = bytes_of("m");
    TreePage::init(image, PageType::kLeaf, 0,
                   KeyDescriptor{hk, hk.size(), 0});
    TreePage page(image);
    CHECK(page.type() == PageType::kLeaf);
    CHECK(page.level() == 0);
    CHECK(page.cell_count() == 0);
    CHECK(page.high_key_length() == 1);
    CHECK(string_of(page.high_key()) == "m");
    CHECK(page.content_start() == kPageSize);

    // Insert in sorted slot order (the page layer inserts at the
    // caller's position): b, then a before it, then c after.
    const auto kb = bytes_of("b"), vb = bytes_of("two");
    const auto ka = bytes_of("a"), va = bytes_of("one");
    const auto kc = bytes_of("c"), vc = bytes_of("three");
    CHECK(page.insert_leaf_cell(0, whole_cell(kb, vb, /*creator=*/7)));
    CHECK(page.insert_leaf_cell(0, whole_cell(ka, va, /*creator=*/7)));
    CHECK(page.insert_leaf_cell(2, whole_cell(kc, vc, /*creator=*/9,
                                              /*deleter=*/11)));
    CHECK(page.cell_count() == 3);
    CHECK(string_of(page.leaf_cell(0).key) == "a");
    CHECK(string_of(page.leaf_cell(0).value) == "one");
    CHECK(string_of(page.leaf_cell(1).key) == "b");
    CHECK(string_of(page.leaf_cell(1).value) == "two");
    CHECK(string_of(page.leaf_cell(2).key) == "c");
    CHECK(string_of(page.leaf_cell(2).value) == "three");
    // The version fields round-trip: totals, chain heads (0 =
    // stored whole), creator, deleter.
    CHECK(page.leaf_cell(0).key_length == 1);
    CHECK(page.leaf_cell(0).value_length == 3);
    CHECK(page.leaf_cell(0).key_chain_head == 0);
    CHECK(page.leaf_cell(0).value_chain_head == 0);
    CHECK(page.leaf_cell(0).creator == 7);
    CHECK(page.leaf_cell(0).deleter == 0);
    CHECK(page.leaf_cell(2).creator == 9);
    CHECK(page.leaf_cell(2).deleter == 11);
    // The deleter can be set and cleared in place (the delete
    // mark of design-mvcc/01 section 5.3 and its undo).
    page.set_leaf_deleter(0, 13);
    CHECK(page.leaf_cell(0).deleter == 13);
    page.set_leaf_deleter(0, 0);
    CHECK(page.leaf_cell(0).deleter == 0);
    // The version chain head (design-mvcc/01 section 3.4's
    // spill-batch link) round-trips through the cell codec and
    // can be moved in place, without disturbing the cell's
    // other fields.
    CHECK(page.leaf_cell(0).version_chain_head == 0);
    page.set_leaf_version_chain_head(0, 42);
    CHECK(page.leaf_cell(0).version_chain_head == 42);
    CHECK(page.leaf_cell(0).creator == 7);
    page.set_leaf_version_chain_head(0, 0);
    CHECK(page.leaf_cell(0).version_chain_head == 0);
    // Free space: 4096 - header(64) - high key(1) - 3 slots(6)
    // - contents ((56+1+3) + (56+1+3) + (56+1+5) = 182).
    CHECK(page.free_space() == 4096 - 64 - 1 - 6 - 182);

    // An empty value is legal and distinct from absence.
    const auto kd = bytes_of("d");
    CHECK(page.insert_leaf_cell(
        3, whole_cell(kd, std::span<const std::byte>{})));
    CHECK(page.cell_count() == 4);
    CHECK(page.leaf_cell(3).value.empty());

    // Header fields round-trip.
    page.set_page_lsn(12345);
    page.set_right_link(77);
    CHECK(page.page_lsn() == 12345);
    CHECK(page.right_link() == 77);
}

void leaf_capacity_boundary() {
    // Worst legal case: a 1,024-byte high key, a 1,024-byte key
    // and a 1,926-byte value fill the page exactly (the 56-byte
    // versioned fixed part of design-mvcc/01 section 3.1 leaves
    // 4096 - 64 - 1024 - 2 - 56 - 1024 = 1926 for the value);
    // one byte more does not fit.
    PageImage image;
    const std::vector<std::byte> hk(1024, std::byte{'h'});
    TreePage::init(image, PageType::kLeaf, 0,
                   KeyDescriptor{hk, hk.size(), 0});
    TreePage page(image);
    const std::vector<std::byte> key(1024, std::byte{'k'});
    const std::vector<std::byte> value(1926, std::byte{'v'});
    CHECK(page.insert_leaf_cell(0, whole_cell(key, value)));
    CHECK(page.free_space() == 0);
    const std::vector<std::byte> key2(1024, std::byte{'x'});
    CHECK(!page.insert_leaf_cell(1, whole_cell(key2, value)));

    // The same insert with a 1,927-byte value fails on an empty page.
    PageImage image2;
    TreePage::init(image2, PageType::kLeaf, 0,
                   KeyDescriptor{hk, hk.size(), 0});
    TreePage page2(image2);
    const std::vector<std::byte> value2(1927, std::byte{'v'});
    CHECK(!page2.insert_leaf_cell(0, whole_cell(key, value2)));
}

void erase_and_compact() {
    PageImage image;
    TreePage::init(image, PageType::kLeaf, 0, KeyDescriptor{});
    TreePage page(image);
    const std::string keys = "abcd";
    for (std::size_t i = 0; i < keys.size(); ++i) {
        const auto k = bytes_of(std::string_view(&keys[i], 1));
        const std::vector<std::byte> v(900, static_cast<std::byte>('0' + i));
        CHECK(page.insert_leaf_cell(i, whole_cell(k, v)));
    }
    // Erase b and c: their content bytes become holes (957 bytes
    // each) inside the content region; the free gap does not grow.
    page.erase_cell(1);  // b
    page.erase_cell(1);  // c (shifted into slot 1)
    CHECK(page.cell_count() == 2);
    CHECK(string_of(page.leaf_cell(0).key) == "a");
    CHECK(string_of(page.leaf_cell(1).key) == "d");
    CHECK(page.live_content_bytes() == 2 * (56 + 1 + 900));
    const std::uint16_t gap_before = page.free_space();
    CHECK(gap_before == 4096 - 64 - 2 * 2 - 4 * (56 + 1 + 900));

    // A 500-byte value does not fit in the gap (holes do not count)
    // but fits after compaction reclaims the holes.
    const auto ke = bytes_of("e");
    const std::vector<std::byte> big(500, std::byte{'z'});
    CHECK(big.size() + 56 + 1 + kSlotSize > gap_before);
    CHECK(page.insert_leaf_cell(2, whole_cell(ke, big)));
    CHECK(page.cell_count() == 3);
    CHECK(string_of(page.leaf_cell(0).key) == "a");
    CHECK(string_of(page.leaf_cell(1).key) == "d");
    CHECK(page.leaf_cell(1).value.size() == 900);
    CHECK(string_of(page.leaf_cell(2).key) == "e");
    CHECK(page.leaf_cell(2).value.size() == 500);
    // After compaction the contents are contiguous.
    CHECK(page.content_start() ==
          kPageSize - page.live_content_bytes());
}

void internal_round_trip() {
    PageImage image;
    TreePage::init(image, PageType::kInternal, 1, KeyDescriptor{});
    TreePage page(image);
    CHECK(page.type() == PageType::kInternal);
    CHECK(page.level() == 1);
    CHECK(page.set_leftmost_child(5));
    CHECK(page.cell_count() == 1);
    CHECK(page.internal_cell(0).child == 5);
    CHECK(page.internal_cell(0).key.empty());

    const auto kk = bytes_of("k"), ka = bytes_of("a");
    CHECK(page.insert_internal_cell(1, KeyDescriptor{kk, kk.size(), 0}, 9));
    CHECK(page.insert_internal_cell(1, KeyDescriptor{ka, ka.size(), 0}, 7));  // shifts "k" to slot 2
    CHECK(page.cell_count() == 3);
    CHECK(page.internal_cell(0).child == 5);
    CHECK(string_of(page.internal_cell(1).key) == "a");
    CHECK(page.internal_cell(1).child == 7);
    CHECK(string_of(page.internal_cell(2).key) == "k");
    CHECK(page.internal_cell(2).child == 9);

    // The leftmost child can be re-pointed in place.
    CHECK(page.set_leftmost_child(6));
    CHECK(page.internal_cell(0).child == 6);
    CHECK(page.cell_count() == 3);
}

void checksum_behaviour() {
    PageImage image;
    TreePage::init(image, PageType::kLeaf, 0, KeyDescriptor{});
    TreePage page(image);
    const auto k = bytes_of("key"), v = bytes_of("value");
    CHECK(page.insert_leaf_cell(0, whole_cell(k, v)));
    page.seal_checksum();
    CHECK(TreePage::verify_checksum(image));

    // A flipped byte in the cell area is caught.
    PageImage flipped = image;
    flipped[kPageSize - 1] = flipped[kPageSize - 1] ^ std::byte{1};
    CHECK(!TreePage::verify_checksum(flipped));
    // And one in the header.
    PageImage flipped_header = image;
    flipped_header[8] = flipped_header[8] ^ std::byte{1};
    CHECK(!TreePage::verify_checksum(flipped_header));
}

}  // namespace

int main() {
    CHECK(crc32c(std::as_bytes(std::span(std::string_view("123456789")))) ==
          0xE306'9283u);

    meta_round_trip();
    meta_v1_is_rejected();
    meta_copy_selection();
    leaf_round_trip();
    leaf_capacity_boundary();
    erase_and_compact();
    internal_round_trip();
    checksum_behaviour();

    if (failures != 0) {
        std::fprintf(stderr, "page_test: %d check(s) failed\n", failures);
        return 1;
    }
    std::puts("page_test: all checks passed");
    return 0;
}
