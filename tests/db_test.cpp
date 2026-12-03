// Phase 1 unit tests: Db::open create path and plain open path,
// create/shutdown/reopen identity of the meta and root pages, corrupt
// file detection, Options handling, and the page allocator via
// DbInner (09 Phase 1 acceptance). Plain main() + checks.

#include <cstdio>
#include <cstring>
#include <string>

#include <fcntl.h>
#include <unistd.h>

#include "common/crc32c.hpp"
#include "core/db_inner.hpp"
#include "storage/file.hpp"
#include "jomodb/jomodb.hpp"
#include "storage/meta_page.hpp"
#include "storage/page.hpp"
#include "recovery/recovery.hpp"
#include "wal/log_manager.hpp"
#include "test_cleanup.hpp"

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

std::string scratch_path(const char* name) {
    return "/tmp/jomodb-db-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    jomodb_test::remove_db_files(base);
}

bool exists(const std::string& path) { return ::access(path.c_str(), F_OK) == 0; }

PageImage read_raw_page(const std::string& db_path, PageId id) {
    auto file = File::open(db_path, O_RDONLY);
    CHECK(file.has_value());
    PageImage image{};
    if (file) {
        CHECK(file.value().read_at(id * kPageSize, image).has_value());
    }
    return image;
}

// The meta state an open would load: both copies read raw, the
// selection applied.
MetaSelection read_meta_selection(const std::string& db_path) {
    return select_meta_page(read_raw_page(db_path, kMetaCopyAPageId),
                            read_raw_page(db_path, kMetaCopyBPageId));
}

void flip_byte(const std::string& path, std::uint64_t offset) {
    auto file = File::open(path, O_RDWR);
    CHECK(file.has_value());
    if (!file) return;
    std::byte b{};
    CHECK(file.value().read_at(offset, std::span<std::byte>(&b, 1))
              .has_value());
    b = b ^ std::byte{0xFF};
    CHECK(file.value().write_at(offset, std::span<const std::byte>(&b, 1))
              .has_value());
    file.value().close();
}

void create_shutdown_reopen_identity() {
    const std::string base = scratch_path("identity");
    cleanup(base);
    PageImage meta_a_before, meta_b_before, root_before;
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        CHECK(exists(base));
        CHECK(exists(base + ".wal.0000000001"));
        if (db) {
            CHECK(db.value().shutdown().has_value());
            CHECK(db.value().shutdown().has_value());  // idempotent
        }
    }
    // Pages 0 and 1 are the two meta copies; the root leaf is the
    // first tree page, page 2.
    meta_a_before = read_raw_page(base, kMetaCopyAPageId);
    meta_b_before = read_raw_page(base, kMetaCopyBPageId);
    root_before = read_raw_page(base, kFirstTreePageId);
    {
        auto selection = read_meta_selection(base);
        CHECK(selection.any_valid());
        CHECK(selection.a_valid && selection.b_valid);
        if (selection.any_valid()) {
            // Creation wrote generation 0 to A and 1 to B; the
            // initial checkpoint published generation 2 to A, and
            // shutdown's checkpoint + clean-shutdown certificate
            // published 3 to B and 4 to A (design-mvcc/03 section
            // 6.1's alternating protocol).
            CHECK(selection.newest_copy == MetaCopy::kA);
            CHECK(selection.meta.generation == 4);
            CHECK(selection.meta.root_page_id == kFirstTreePageId);
            CHECK(selection.meta.page_count == 3);
            CHECK(selection.meta.next_tx_id == 1);
            CHECK(selection.meta.clean_shutdown);
        }
        TreePage root(root_before);
        CHECK(TreePage::verify_checksum(root_before));
        CHECK(root.type() == PageType::kLeaf);
        CHECK(root.level() == 0);
        CHECK(root.cell_count() == 0);
    }
    // Reopen (the fast path: no recovery work, no meta publish)
    // and shut down again: the root page is byte-identical and
    // the meta state describes the same database — only the
    // generations and checkpoint LSNs advance, as the protocol
    // intends.
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (db) CHECK(db.value().shutdown().has_value());
    }
    CHECK(read_raw_page(base, kFirstTreePageId) == root_before);
    {
        auto selection = read_meta_selection(base);
        CHECK(selection.any_valid());
        CHECK(selection.a_valid && selection.b_valid);
        if (selection.any_valid()) {
            CHECK(selection.meta.root_page_id == kFirstTreePageId);
            CHECK(selection.meta.page_count == 3);
            CHECK(selection.meta.next_tx_id == 1);
            CHECK(selection.meta.clean_shutdown);
            CHECK(selection.meta.generation > 4);
        }
    }
    cleanup(base);
}

void exactly_one_file_is_corrupt() {
    const std::string base = scratch_path("onefile");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (db) CHECK(db.value().shutdown().has_value());
    }
    // The WAL side of the pair is the segment set; these
    // databases are small enough to hold exactly one segment.
    ::unlink((base + ".wal.0000000001").c_str());
    auto missing_wal = Db::open(base);
    CHECK(!missing_wal.has_value());
    CHECK(missing_wal.error().error == Error::Corrupt);

    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (db) CHECK(db.value().shutdown().has_value());
    }
    ::unlink(base.c_str());
    auto missing_db = Db::open(base);
    CHECK(!missing_db.has_value());
    CHECK(missing_db.error().error == Error::Corrupt);
    cleanup(base);
}

void flipped_bytes_are_corrupt() {
    const std::string base = scratch_path("flip");
    cleanup(base);
    // The setup sessions end by handle destruction, NOT
    // shutdown(): no clean-shutdown certificate exists, so the
    // opens below run the full recovery path.
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
    }
    // A flipped byte in BOTH meta copies (inside the reserved
    // area; the checksum catches it): one torn copy would be
    // served by the other. With both gone the open falls to the
    // 03 section 6.5 ladder, which stands on the last
    // EndCheckpoint in the retained log — so corrupt that too
    // (a byte inside the creation checkpoint's EndCheckpoint
    // record, found by walking the segment), and nothing remains
    // to reconstruct from: the open fails with Corrupt.
    flip_byte(base, 100);
    flip_byte(base, kPageSize + 100);
    {
        auto reader = LogReader::open(base, kLogSegmentSize);
        CHECK(reader.has_value());
        if (reader) {
            auto found = find_last_end_checkpoint(reader.value());
            CHECK(found.has_value() && found.value().has_value());
            if (found && found.value()) {
                flip_byte(base + ".wal.0000000001",
                          found.value().value().first + 10);
            }
        }
    }
    auto bad_meta = Db::open(base);
    CHECK(!bad_meta.has_value());
    CHECK(bad_meta.error().error == Error::Corrupt);

    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
    }
    // A flipped byte in the root page: the plain open path verifies
    // the root checksum.
    flip_byte(base, kFirstTreePageId * kPageSize + 8);
    auto bad_root = Db::open(base);
    CHECK(!bad_root.has_value());
    CHECK(bad_root.error().error == Error::Corrupt);
    cleanup(base);
}

void options_and_allocator() {
    const std::string base = scratch_path("alloc");
    cleanup(base);

    auto bad_options = Db::open_with_options(base, Options{.frame_count = 0});
    CHECK(!bad_options.has_value());
    CHECK(bad_options.error().error == Error::InvalidArgument);
    CHECK(!exists(base));  // validation happens before any file is made

    {
        auto inner = DbInner::create(base, Options{.frame_count = 4});
        CHECK(inner.has_value());
        if (inner) {
            DbInner& db = *inner.value();
            // Tree pages start at page 2 (pages 0 and 1 are the
            // meta copies): the root is 2, and allocation hands
            // out 3, 4, ... — never a meta page.
            CHECK(db.root_page_id() == kFirstTreePageId);
            CHECK(db.page_count() == 3);
            auto page = db.allocate_page();
            CHECK(page.has_value());
            CHECK(page.value() == 3);
            CHECK(db.page_count() == 4);
            CHECK(db.meta_snapshot().page_count == 4);
            CHECK(db.shutdown().has_value());
        }
    }
    // The allocation is durable in the meta page. Generations:
    // creation wrote 0 (A) and 1 (B), the initial checkpoint
    // published 2 (A), the allocation 3 (B), and shutdown's
    // checkpoint + certificate 4 (A) and 5 (B).
    {
        auto selection = read_meta_selection(base);
        CHECK(selection.any_valid());
        if (selection.any_valid()) {
            CHECK(selection.meta.page_count == 4);
            CHECK(selection.meta.generation == 5);
            CHECK(selection.newest_copy == MetaCopy::kB);
        }
    }
    // Reopening sees the grown page count and can allocate
    // further. Page 3 was allocated but never published — no
    // log record names it and nothing references it — so the
    // open-time FSM rebuild (design-mvcc/05 section 7) has
    // reclaimed it as Free, and the first allocation reuses it
    // (05 section 5.5: reuse before extension, page count
    // unmoved); the next allocation extends again.
    {
        auto inner = DbInner::open_existing(base, Options{});
        CHECK(inner.has_value());
        if (inner) {
            DbInner& db = *inner.value();
            CHECK(db.page_count() == 4);
            auto page = db.allocate_page();
            CHECK(page.has_value());
            CHECK(page.value() == 3);
            CHECK(db.page_count() == 4);
            auto extended = db.allocate_page();
            CHECK(extended.has_value());
            CHECK(extended.value() == 4);
            CHECK(db.page_count() == 5);
            CHECK(db.shutdown().has_value());
        }
    }
    cleanup(base);
}

void store_u32_at(PageImage& img, std::size_t off, std::uint32_t v) {
    for (int i = 0; i < 4; ++i)
        img[off + i] = static_cast<std::byte>((v >> (8 * i)) & 0xFF);
}

void store_u64_at(PageImage& img, std::size_t off, std::uint64_t v) {
    for (int i = 0; i < 8; ++i)
        img[off + i] = static_cast<std::byte>((v >> (8 * i)) & 0xFF);
}

// A format-1 database file is rejected at open with
// Error::Corrupt — no migration (03 section 6.1). The file below
// is a well-formed v1 database (its meta page's checksum is valid
// under the v1 rules): rejection must come from the format checks,
// not from incidental corruption.
void version1_file_is_rejected() {
    const std::string base = scratch_path("v1");
    cleanup(base);
    {
        auto file = File::open(base, O_RDWR | O_CREAT);
        CHECK(file.has_value());
        if (!file) return;
        PageImage meta_image{};
        std::memcpy(meta_image.data(), "JomoDB01", 8);
        store_u32_at(meta_image, 8, 1);     // format version 1
        store_u32_at(meta_image, 12, 4096);
        store_u64_at(meta_image, 16, 1);    // root at page 1 (v1)
        store_u64_at(meta_image, 24, 2);    // page count (v1)
        store_u64_at(meta_image, 32, 1);    // next tx ID (v1)
        const std::uint32_t crc = crc32c(
            std::span<const std::byte>(meta_image).subspan(0, 4084));
        store_u32_at(meta_image, 4084, crc);
        CHECK(file.value().write_at(0, meta_image).has_value());
        PageImage root_image;
        TreePage::init(root_image, PageType::kLeaf, /*level=*/0,
                       KeyDescriptor{});
        TreePage(root_image).seal_checksum();
        CHECK(file.value().write_at(kPageSize, root_image).has_value());
        file.value().close();
    }
    {
        auto wal = File::open(base + ".wal", O_RDWR | O_CREAT);
        CHECK(wal.has_value());
        if (wal) wal.value().close();
    }
    auto db = Db::open(base);
    CHECK(!db.has_value());
    CHECK(db.error().error == Error::Corrupt);
    cleanup(base);
}

}  // namespace

int main() {
    create_shutdown_reopen_identity();
    exactly_one_file_is_corrupt();
    flipped_bytes_are_corrupt();
    options_and_allocator();
    version1_file_is_rejected();

    if (failures != 0) {
        std::fprintf(stderr, "db_test: %d check(s) failed\n", failures);
        return 1;
    }
    std::puts("db_test: all checks passed");
    return 0;
}
