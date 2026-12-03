// Free space map tests (design-mvcc/05, snapshot format in 03
// section 2.6):
//
//   - allocation reuses freed pages before extending the file:
//     a freed overflow chain's pages come back out of
//     DbInner::allocate_page / allocate_pages lowest-first, and
//     page_count does not move until the free set is empty;
//   - the FSM survives a restart through the checkpoint's
//     FsmSnapshot records: after a checkpoint the meta page
//     names a snapshot (fsm_snapshot_lsn != 0), and the entry
//     array an open ends up with is identical across two
//     consecutive opens (the loaded snapshot, corrected by the
//     reachability pass, is a fixed point);
//   - the open-time rebuild recovers leaked chain pages: a
//     chain written and never referenced (the crash window of
//     06 section 5.3) is Free after the next open and its pages
//     are the first ones allocation hands out again;
//   - the snapshot chunk emitter/loader at its boundaries:
//     split/assemble round-trips at small counts, every
//     completeness-rule violation of 03 section 2.6 rejected,
//     and the loader over a real log, including a coverage
//     beyond the page count and an incomplete chunk set;
//   - a torn snapshot set falls back to the rebuild: one
//     corrupted byte inside a chunk record costs the snapshot
//     (and, the record sitting inside the shutdown checkpoint,
//     the fast path) but the open succeeds, the data is intact,
//     and the rebuilt FSM is sane.
//
// Plain main() + checks, in the style of the other suites.

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <optional>
#include <string>
#include <vector>

#include <unistd.h>

#include "core/db_inner.hpp"
#include "jomodb/jomodb.hpp"
#include "storage/free_space_map.hpp"
#include "storage/meta_page.hpp"
#include "storage/page.hpp"
#include "tree/overflow_chain.hpp"
#include "tree/page_change_sink.hpp"
#include "tree/tree.hpp"
#include "wal/log_manager.hpp"
#include "wal/log_record.hpp"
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
    return "/tmp/jomodb-fsm-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    jomodb_test::remove_db_files(base);
    ::unlink((base + ".conf").c_str());
    ::unlink((base + ".log").c_str());
}

std::span<const std::byte> bytes_of(std::string_view s) {
    return {reinterpret_cast<const std::byte*>(s.data()), s.size()};
}

std::vector<std::byte> pattern(std::size_t size, unsigned seed) {
    std::vector<std::byte> out(size);
    for (std::size_t i = 0; i < size; ++i) {
        out[i] = static_cast<std::byte>((i * 31 + seed) & 0xFF);
    }
    return out;
}

void commit_put(Db& db, const std::string& key,
                std::span<const std::byte> val) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return;
    CHECK(tx.value().put(key, val).has_value());
    CHECK(tx.value().commit().has_value());
}

std::optional<std::vector<std::byte>> committed_get(
    Db& db, const std::string& key) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return std::nullopt;
    auto value = tx.value().get(key);
    CHECK(tx.value().commit().has_value());
    if (!value) return std::nullopt;
    return value.value();
}

// A PageChangeSink that publishes chain pages the way the
// transaction layer's sink does (a tx-0 PageImage record, the
// dirty-page-table note, the FSM registration), minus the
// transaction bookkeeping this suite does not exercise. The
// tree callbacks are not used by chain writing.
class PublishSink final : public PageChangeSink {
  public:
    explicit PublishSink(DbInner& inner) : inner_(inner) {}

    std::expected<void, ErrorState> data_page_changed(
        PageGuard&, const PageImage&) override {
        return {};
    }
    std::expected<void, ErrorState> structural_page_changed(
        PageGuard&, const PageImage&) override {
        return {};
    }
    std::expected<void, ErrorState> page_created(
        PageGuard& guard) override {
        LogRecord record;
        record.type = LogRecordType::kPageImage;
        record.page_id = guard.page_id();
        const auto bytes = guard.bytes();
        std::copy(bytes.begin(), bytes.end(), record.page_image.begin());
        auto published = inner_.append_log_record(record);  // tx 0
        if (!published) return std::unexpected(published.error());
        inner_.pool.note_page_record(guard.page_id(), published.value());
        guard.mark_dirty();
        inner_.note_page_kind(guard.page_id(),
                              DbInner::PageKind::kOverflow,
                              DbInner::PageState::kInUse);
        return {};
    }

  private:
    DbInner& inner_;
};

// The current meta page, read straight off the DB file (both
// copies, the selection rule of 03 section 6.5).
MetaPage read_current_meta(const std::string& base) {
    PageImage a{};
    PageImage b{};
    FILE* f = std::fopen(base.c_str(), "rb");
    CHECK(f != nullptr);
    if (f) {
        CHECK(std::fread(static_cast<void*>(a.data()), 1, kPageSize,
                         f) == kPageSize);
        CHECK(std::fseek(f, static_cast<long>(kPageSize), SEEK_SET) ==
              0);
        CHECK(std::fread(static_cast<void*>(b.data()), 1, kPageSize,
                         f) == kPageSize);
        std::fclose(f);
    }
    const MetaSelection selection = select_meta_page(a, b);
    CHECK(selection.any_valid());
    return selection.meta;
}

// ------------------------------------------------------------------
// Allocation reuses freed pages before extending the file.
// ------------------------------------------------------------------
void allocation_reuses_freed_pages() {
    const std::string base = scratch_path("reuse");
    cleanup(base);
    auto inner = DbInner::create(base, Options{.frame_count = 64});
    CHECK(inner.has_value());
    if (!inner) return;
    DbInner& in = *inner.value();
    PublishSink sink(in);
    OverflowChains chains(in);

    // A 9,000-byte chain: three overflow pages (4,032 bytes of
    // payload each). Fresh database, empty free set: the pages
    // extend the file.
    const std::vector<std::byte> bytes = pattern(9000, 7);
    auto head = chains.write_chain(sink, kChainKindValue, bytes);
    CHECK(head.has_value());
    if (!head) return;
    const PageId first = head.value();
    const std::uint64_t grown = in.page_count();
    CHECK(grown == first + 3);
    for (PageId id = first; id < first + 3; ++id) {
        const auto entry = in.fsm().entry(id);
        CHECK(entry && entry->kind == FsmKind::kOverflow &&
              entry->state == FsmState::kInUse);
    }

    // Free the chain: all three pages become Free, and the free
    // set is exactly them (the root is InTree, the meta pages
    // carry no state).
    CHECK(chains.free_chain(first).has_value());
    CHECK(in.fsm().free_page_count() == 3);
    for (PageId id = first; id < first + 3; ++id) {
        const auto entry = in.fsm().entry(id);
        CHECK(entry && entry->state == FsmState::kFree);
    }

    // The single allocator hands back the lowest freed page and
    // the file does not grow.
    auto one = in.allocate_page();
    CHECK(one.has_value() && one.value() == first);
    CHECK(in.page_count() == grown);
    // The batch allocator takes the remaining two, lowest first.
    auto batch = in.allocate_pages(2);
    CHECK(batch.has_value());
    if (batch) {
        CHECK(batch.value() ==
              std::vector<PageId>({first + 1, first + 2}));
    }
    CHECK(in.page_count() == grown);
    CHECK(in.fsm().free_page_count() == 0);
    // With the free set empty the allocator extends again.
    auto extended = in.allocate_page();
    CHECK(extended.has_value() && extended.value() == grown);
    CHECK(in.page_count() == grown + 1);

    CHECK(in.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// The FSM survives restart via the checkpoint's snapshot.
// ------------------------------------------------------------------
void snapshot_survives_restart() {
    const std::string base = scratch_path("restart");
    cleanup(base);
    const std::vector<std::byte> big = pattern(5000, 21);
    {
        auto db = Db::open_with_options(base, Options{});
        CHECK(db.has_value());
        if (!db) return;
        commit_put(db.value(), "alpha", bytes_of("one"));
        commit_put(db.value(), "beta", big);       // chained value
        commit_put(db.value(), "alpha", bytes_of("two"));  // dead v1
        commit_put(db.value(), "gamma", bytes_of("g"));
        auto tx = db.value().begin();
        CHECK(tx.has_value());
        if (tx) {
            CHECK(tx.value().delete_("gamma").has_value());
            CHECK(tx.value().commit().has_value());
        }
        CHECK(db.value().shutdown().has_value());
    }

    std::vector<FsmEntry> first_open;
    PageId chain_head = kNoPage;
    {
        auto inner = DbInner::open_existing(base, Options{});
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        // The shutdown checkpoint named a snapshot.
        CHECK(in.meta_snapshot().fsm_snapshot_lsn != 0);
        first_open = in.fsm().entries();
        CHECK(first_open.size() == in.page_count());
        // The root's entry is a tree entry, in the tree.
        const auto root_entry = in.fsm().entry(in.root_page_id());
        CHECK(root_entry &&
              (root_entry->kind == FsmKind::kTreeLeaf ||
               root_entry->kind == FsmKind::kTreeInternal) &&
              (root_entry->state == FsmState::kInTree ||
               root_entry->state == FsmState::kEmpty));
        // Beta's value chain is reached and InUse, both pages.
        Tree tree(in);
        std::vector<Tree::VersionInfo> chain;
        auto visited = tree.visit_chain(
            "beta", [&](const std::vector<Tree::VersionInfo>& c) {
                chain = c;
            });
        CHECK(visited.has_value());
        CHECK(chain.size() == 1);
        if (chain.size() == 1) {
            chain_head = chain[0].value_chain_head;
            CHECK(chain_head != kNoPage);
            const auto head_entry = in.fsm().entry(chain_head);
            CHECK(head_entry && head_entry->kind == FsmKind::kOverflow &&
                  head_entry->state == FsmState::kInUse);
            auto guard = in.pool.fetch(chain_head, LatchMode::kRead);
            CHECK(guard.has_value());
            if (guard) {
                const PageId next =
                    OverflowPage(guard.value().bytes()).next_page();
                CHECK(next != kNoPage);
                const auto next_entry = in.fsm().entry(next);
                CHECK(next_entry &&
                      next_entry->kind == FsmKind::kOverflow &&
                      next_entry->state == FsmState::kInUse);
            }
        }
        CHECK(in.shutdown().has_value());
    }
    {
        // A second open lands on exactly the same entry array:
        // snapshot load + reachability correction is a fixed
        // point for an unchanged database.
        auto inner = DbInner::open_existing(base, Options{});
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        CHECK(in.meta_snapshot().fsm_snapshot_lsn != 0);
        CHECK(in.fsm().entries() == first_open);
        CHECK(in.shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// The rebuild recovers leaked chain pages (06 section 5.3).
// ------------------------------------------------------------------
void rebuild_recovers_leaked_chain() {
    const std::string base = scratch_path("leaked");
    cleanup(base);
    PageId head = kNoPage;
    std::uint64_t grown = 0;
    {
        auto inner = DbInner::create(base, Options{.frame_count = 64});
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        PublishSink sink(in);
        OverflowChains chains(in);
        // A chain that is written and published but never
        // referenced by any cell: the leak of 06 section 5.3 (a
        // crash in the window between chain publication and the
        // referencing update's commit leaves exactly this).
        auto written =
            chains.write_chain(sink, kChainKindValue, pattern(9000, 3));
        CHECK(written.has_value());
        if (!written) return;
        head = written.value();
        grown = in.page_count();
        // No shutdown: the destructor's internal close is the
        // crash (it takes no checkpoint).
    }
    {
        auto inner = DbInner::open_existing(base, Options{});
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        CHECK(in.page_count() == grown);
        // The whole leaked chain is Free after the open's
        // reachability rebuild — nothing references it.
        for (PageId id = head; id < head + 3; ++id) {
            const auto entry = in.fsm().entry(id);
            CHECK(entry && entry->state == FsmState::kFree);
            const auto kind = in.page_kind(id);
            CHECK(kind && kind->state == DbInner::PageState::kFree);
        }
        // And allocation reuses the lowest leaked page first.
        auto reused = in.allocate_page();
        CHECK(reused.has_value() && reused.value() == head);
        CHECK(in.page_count() == grown);
        CHECK(in.shutdown().has_value());
    }
    cleanup(base);
}

// ------------------------------------------------------------------
// Chunk emitter / loader boundaries (03 section 2.6).
// ------------------------------------------------------------------
FsmChunkView view_of(const FsmChunkData& chunk, std::uint32_t index,
                     std::uint32_t count) {
    FsmChunkView view;
    view.chunk_index = index;
    view.chunk_count = count;
    view.final_chunk = index + 1 == count;
    view.first_page_id = chunk.first_page_id;
    view.entries = chunk.entries;
    return view;
}

std::vector<FsmChunkView> views_of(
    const std::vector<FsmChunkData>& chunks) {
    std::vector<FsmChunkView> views;
    for (std::size_t i = 0; i < chunks.size(); ++i) {
        views.push_back(view_of(chunks[i], static_cast<std::uint32_t>(i),
                                static_cast<std::uint32_t>(chunks.size())));
    }
    return views;
}

void chunk_boundaries() {
    // The per-chunk budget: capped at 4,096 entries, and sized
    // off half a segment below that.
    CHECK(fsm_snapshot_entries_per_chunk(16ull * 1024 * 1024) == 4096);
    CHECK(fsm_snapshot_entries_per_chunk(8192) == 672);

    // Split/assemble round-trips over the boundary counts.
    for (const std::size_t total : {0, 1, 2, 3, 5, 8}) {
        std::vector<FsmEntry> entries(total);
        for (std::size_t i = 0; i < total; ++i) {
            entries[i] = FsmEntry{static_cast<std::uint16_t>(100 + i),
                                  static_cast<std::uint16_t>(i),
                                  FsmKind::kOverflow, FsmState::kInUse};
        }
        for (const std::size_t per : {1, 2, 3}) {
            auto assembled =
                assemble_fsm_snapshot(views_of(
                    split_fsm_snapshot(entries, kFirstTreePageId, per)));
            CHECK(assembled.has_value());
            if (!assembled) continue;
            if (total <= kFirstTreePageId) {
                // The covered range is empty: the array is just
                // the two meta slots.
                CHECK(assembled->size() == kFirstTreePageId);
            } else {
                CHECK(assembled->size() == total);
                for (std::size_t i = kFirstTreePageId; i < total; ++i) {
                    CHECK((*assembled)[i] == entries[i]);
                }
            }
            CHECK((*assembled)[0].kind == FsmKind::kNone);
        }
    }

    // Every completeness-rule violation is rejected.
    const auto good = split_fsm_snapshot(
        std::vector<FsmEntry>(8, FsmEntry{1, 2, FsmKind::kTreeLeaf,
                                          FsmState::kInTree}),
        kFirstTreePageId, 2);  // 3 chunks over pages 2..7
    CHECK(good.size() == 3);
    {  // a missing middle chunk
        auto views = views_of(good);
        views.erase(views.begin() + 1);
        CHECK(!assemble_fsm_snapshot(views));
    }
    {  // out-of-order indices
        auto views = views_of(good);
        std::swap(views[0].chunk_index, views[1].chunk_index);
        CHECK(!assemble_fsm_snapshot(views));
    }
    {  // inconsistent chunk counts
        auto views = views_of(good);
        views[1].chunk_count = 2;
        CHECK(!assemble_fsm_snapshot(views));
    }
    {  // the first chunk does not start at the first tree page
        auto views = views_of(good);
        views[0].first_page_id = 3;
        CHECK(!assemble_fsm_snapshot(views));
    }
    {  // a gap between ranges
        auto views = views_of(good);
        views[1].first_page_id += 1;
        CHECK(!assemble_fsm_snapshot(views));
    }
    {  // the final marker on a non-final chunk
        auto views = views_of(good);
        views[0].final_chunk = true;
        CHECK(!assemble_fsm_snapshot(views));
    }
    {  // no final marker on the last chunk
        auto views = views_of(good);
        views[2].final_chunk = false;
        CHECK(!assemble_fsm_snapshot(views));
    }
    {  // an empty non-sole chunk
        auto views = views_of(good);
        views[1].entries.clear();
        views[2].first_page_id = views[1].first_page_id;
        CHECK(!assemble_fsm_snapshot(views));
    }
    CHECK(!assemble_fsm_snapshot({}));
    {  // a sole empty chunk is well-formed (an empty range)
        FsmChunkView view;
        view.chunk_index = 0;
        view.chunk_count = 1;
        view.final_chunk = true;
        view.first_page_id = kFirstTreePageId;
        auto assembled = assemble_fsm_snapshot({view});
        CHECK(assembled && assembled->size() == kFirstTreePageId);
    }

    // The loader over a real log.
    const std::string base = scratch_path("chunks");
    cleanup(base);
    auto inner = DbInner::create(base, Options{.frame_count = 16});
    CHECK(inner.has_value());
    if (!inner) return;
    DbInner& in = *inner.value();
    std::vector<FsmEntry> array(10);
    for (PageId id = kFirstTreePageId; id < 10; ++id) {
        array[id] = FsmEntry{static_cast<std::uint16_t>(100 + id),
                             static_cast<std::uint16_t>(id),
                             FsmKind::kOverflow, FsmState::kInUse};
    }
    const auto chunks = split_fsm_snapshot(array, kFirstTreePageId, 3);
    CHECK(chunks.size() == 3);
    auto append_chunk = [&](const FsmChunkData& chunk,
                            std::uint32_t index, std::uint32_t count,
                            bool final) {
        LogRecord record;
        record.type = LogRecordType::kFsmSnapshot;
        record.chunk_index = index;
        record.chunk_count = count;
        record.final_chunk = final;
        record.fsm_first_page_id = chunk.first_page_id;
        for (const FsmEntry& entry : chunk.entries) {
            record.fsm_entries.push_back(FsmSnapshotEntry{
                entry.free_bytes, entry.garbage_bytes,
                static_cast<std::uint8_t>(entry.kind),
                static_cast<std::uint8_t>(entry.state)});
        }
        return in.append_log_record(record);
    };
    Lsn first_lsn = 0;
    for (std::size_t i = 0; i < chunks.size(); ++i) {
        auto lsn = append_chunk(chunks[i], static_cast<std::uint32_t>(i),
                                3, i + 1 == chunks.size());
        CHECK(lsn.has_value());
        if (i == 0 && lsn) first_lsn = lsn.value();
    }
    CHECK(in.log.flush_up_to(in.log.next_lsn()).has_value());
    {
        auto reader = LogReader::open(base, in.log.segment_size());
        CHECK(reader.has_value());
        if (!reader) return;
        auto loaded = load_fsm_snapshot(reader.value(), first_lsn, 10);
        CHECK(loaded.has_value());
        if (loaded) {
            CHECK(loaded->size() == 10);
            for (PageId id = kFirstTreePageId; id < 10; ++id) {
                CHECK((*loaded)[id] == array[id]);
            }
        }
        // Coverage beyond the meta page's page count: unusable.
        CHECK(!load_fsm_snapshot(reader.value(), first_lsn, 9));
        // No snapshot at LSN 0, by definition.
        CHECK(!load_fsm_snapshot(reader.value(), 0, 10));
    }
    {  // An incomplete set (first chunk only, stream ends) is
       // unusable.
        FsmChunkData lone;
        lone.first_page_id = kFirstTreePageId;
        lone.entries = {array[2], array[3]};
        auto lsn = append_chunk(lone, 0, 2, /*final=*/false);
        CHECK(lsn.has_value());
        CHECK(in.log.flush_up_to(in.log.next_lsn()).has_value());
        auto reader = LogReader::open(base, in.log.segment_size());
        CHECK(reader.has_value());
        if (reader && lsn) {
            CHECK(!load_fsm_snapshot(reader.value(), lsn.value(), 100));
        }
    }
    CHECK(in.shutdown().has_value());
    cleanup(base);
}

// ------------------------------------------------------------------
// A torn snapshot set falls back to the rebuild.
// ------------------------------------------------------------------
void torn_snapshot_falls_back() {
    const std::string base = scratch_path("torn");
    cleanup(base);
    const std::vector<std::byte> big = pattern(5000, 5);
    {
        auto db = Db::open_with_options(base, Options{});
        CHECK(db.has_value());
        if (!db) return;
        commit_put(db.value(), "k1", bytes_of("v1"));
        commit_put(db.value(), "big", big);
        commit_put(db.value(), "k2", bytes_of("v2"));
        CHECK(db.value().shutdown().has_value());
    }
    const MetaPage meta = read_current_meta(base);
    CHECK(meta.fsm_snapshot_lsn != 0);
    if (meta.fsm_snapshot_lsn == 0) return;
    {  // Corrupt one byte inside the first chunk record: its
       // CRC fails, the log's valid prefix ends in front of it,
       // and the snapshot — sitting inside the shutdown
       // checkpoint, ahead of its End record — is gone with the
       // fast path. Everything before it is untouched.
        const std::uint64_t segment = meta.log_segment_size;
        const std::string seg_file = wal_segment_file_name(
            base, meta.fsm_snapshot_lsn / segment + 1);
        const long offset =
            static_cast<long>(meta.fsm_snapshot_lsn % segment) + 24;
        FILE* f = std::fopen(seg_file.c_str(), "r+b");
        CHECK(f != nullptr);
        if (!f) return;
        CHECK(std::fseek(f, offset, SEEK_SET) == 0);
        const int byte = std::fgetc(f);
        CHECK(byte != EOF);
        CHECK(std::fseek(f, offset, SEEK_SET) == 0);
        CHECK(std::fputc(byte ^ 0xFF, f) != EOF);
        std::fclose(f);
    }
    {
        // The open succeeds by the recovery path, the data is
        // intact, and the session's shutdown writes a fresh,
        // valid snapshot.
        auto db = Db::open_with_options(base, Options{});
        CHECK(db.has_value());
        if (!db) return;
        auto got = committed_get(db.value(), "big");
        CHECK(got && got.value() == big);
        got = committed_get(db.value(), "k1");
        CHECK(got && got.value() ==
                         std::vector<std::byte>(bytes_of("v1").begin(),
                                                bytes_of("v1").end()));
        CHECK(db.value().shutdown().has_value());
    }
    {
        // The rebuilt FSM is sane: full coverage, the root in
        // the tree, the chained value's pages InUse.
        auto inner = DbInner::open_existing(base, Options{});
        CHECK(inner.has_value());
        if (!inner) return;
        DbInner& in = *inner.value();
        CHECK(in.meta_snapshot().fsm_snapshot_lsn != 0);
        const auto entries = in.fsm().entries();
        CHECK(entries.size() == in.page_count());
        const auto root_entry = in.fsm().entry(in.root_page_id());
        CHECK(root_entry &&
              (root_entry->state == FsmState::kInTree ||
               root_entry->state == FsmState::kEmpty));
        std::size_t in_use_overflow = 0;
        for (const FsmEntry& entry : entries) {
            if (entry.kind == FsmKind::kOverflow &&
                entry.state == FsmState::kInUse) {
                ++in_use_overflow;
            }
        }
        CHECK(in_use_overflow >= 2);  // the 5,000-byte value's chain
        CHECK(in.shutdown().has_value());
    }
    cleanup(base);
}

}  // namespace

int main() {
    allocation_reuses_freed_pages();
    snapshot_survives_restart();
    rebuild_recovers_leaked_chain();
    chunk_boundaries();
    torn_snapshot_falls_back();
    if (failures != 0) {
        std::fprintf(stderr, "fsm_test: %d failure(s)\n", failures);
        return 1;
    }
    std::printf("fsm_test: all checks passed\n");
    return 0;
}
