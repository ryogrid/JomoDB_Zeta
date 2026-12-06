// Phase 1 unit tests: buffer pool fetch/new_page, Clock victim
// selection under a scripted access pattern, dirty write-back,
// BufferFull, and checksum rejection on load (09 Phase 1 acceptance).
// Plain main() + checks, standard library only.

#include <atomic>
#include <chrono>
#include <condition_variable>
#include <cstdio>
#include <mutex>
#include <optional>
#include <string>
#include <thread>
#include <utility>
#include <vector>

#include <fcntl.h>
#include <unistd.h>

#include "storage/buffer_pool.hpp"
#include "storage/disk_manager.hpp"
#include "storage/file.hpp"
#include "storage/page.hpp"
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
    return "/tmp/jomodb-pool-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    jomodb_test::remove_db_files(base);
}

// A fresh disk manager over fresh files, with the given pages
// pre-written as sealed empty leaves carrying page LSN = id * 10, so
// tests can tell pages (and versions of pages) apart.
struct Fixture {
    std::string base;
    DiskManager disk;
};

Fixture make_fixture(const char* name, const std::vector<PageId>& pages) {
    const std::string base = scratch_path(name);
    cleanup(base);
    auto db_file = File::open(base, O_RDWR | O_CREAT | O_TRUNC);
    CHECK(db_file.has_value());
    DiskManager disk(std::move(db_file).value());
    for (const PageId id : pages) {
        PageImage image;
        TreePage::init(image, PageType::kLeaf, 0, KeyDescriptor{});
        TreePage page(image);
        page.set_page_lsn(id * 10);
        page.seal_checksum();
        CHECK(disk.write_page(id, image).has_value());
    }
    return Fixture{base, std::move(disk)};
}

Lsn disk_page_lsn(DiskManager& disk, PageId id) {
    PageImage image;
    auto read = disk.read_page(id, image);
    CHECK(read.has_value());
    return TreePage(image).page_lsn();
}

Lsn guard_page_lsn(PageGuard& guard) {
    return TreePage(guard.bytes()).page_lsn();
}

// Scripted Clock scenario on 3 frames (04 section 4). Load order
// fills frames 0,1,2 with pages 1,2,3 (hand back at 0, all ref bits
// set by the loads). The next miss sweeps a full revolution clearing
// ref bits, then evicts frame 0 (page 1). The miss after that starts
// at hand 1 and evicts page 2 — observable because page 2 is dirty:
// its new content reaches the disk exactly at that eviction. A
// recording WAL hook verifies it is called with page 2's LSN before
// the write lands. A final beat makes Clock's second chance
// decisive: the sweep reaches a just-touched page first, clears its
// ref bit, and evicts the next frame instead.
void clock_eviction_order() {
    Fixture fx = make_fixture("clock", {1, 2, 3, 4, 5});
    // Recording WAL hook: remembers every LSN it was called with,
    // plus the on-disk LSN of page 2 at the moment it was called
    // for page 2's write-back (LSN 222).
    std::vector<Lsn> hook_lsns;
    Lsn disk_lsn_at_hook_222 = 0;
    auto recording_hook = [&](Lsn lsn) -> std::expected<void, ErrorState> {
        hook_lsns.push_back(lsn);
        if (lsn == 222) {
            PageImage image;
            if (fx.disk.read_page(2, image).has_value()) {
                disk_lsn_at_hook_222 = TreePage(image).page_lsn();
            }
        }
        return {};
    };
    BufferPool pool(fx.disk, 3, recording_hook);

    {
        auto g = pool.fetch(1, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 10);
    }
    {
        auto g = pool.fetch(2, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 20);
    }
    {
        auto g = pool.fetch(3, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 30);
    }
    // Make page 2 dirty with a new LSN; the cached copy shows the
    // new content, the disk copy stays at the old one.
    {
        auto g = pool.fetch(2, LatchMode::kWrite);
        CHECK(g.has_value());
        TreePage(g.value().bytes()).set_page_lsn(222);
        g.value().mark_dirty();
    }
    {
        auto g = pool.fetch(2, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 222);
    }
    CHECK(disk_page_lsn(fx.disk, 2) == 20);
    // Miss on page 4: the sweep clears all three ref bits on its
    // first revolution, then evicts frame 0 (page 1, clean — nothing
    // is written back).
    {
        auto g = pool.fetch(4, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 40);
    }
    CHECK(disk_page_lsn(fx.disk, 2) == 20);
    // A probe hit on page 3 (still cached; sets its ref bit). The
    // hand is at frame 1, whose ref bit was cleared by the sweep.
    {
        auto g = pool.fetch(3, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 30);
    }
    // Miss on page 1 (it was evicted above): the hand reaches frame
    // 1 first and evicts page 2 — dirty, so it is written back now.
    {
        auto g = pool.fetch(1, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 10);
    }
    CHECK(disk_page_lsn(fx.disk, 2) == 222);
    // The WAL hook ran exactly once so far — for page 2's
    // write-back, with the page's LSN — and at hook time the
    // on-disk page still carried the old LSN 20: the hook runs
    // before the write (04 section 5).
    CHECK(hook_lsns.size() == 1);
    if (!hook_lsns.empty()) CHECK(hook_lsns[0] == 222);
    CHECK(disk_lsn_at_hook_222 == 20);
    // Pages 3 and 4 were never evicted.
    {
        auto g = pool.fetch(3, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 30);
    }
    {
        auto g = pool.fetch(4, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 40);
    }
    // Second chance, decisively. Make page 1 dirty, then force a
    // sweep (miss on page 5) that passes page 1's frame and clears
    // its ref bit while evicting page 3. Then touch page 4, setting
    // its ref bit. The next miss starts the sweep at page 4's
    // frame: Clock clears the ref bit the touch just set and evicts
    // the NEXT frame — page 1, observable by its write-back — while
    // page 4 stays cached. A FIFO pool would evict page 4 (the
    // oldest load) at that miss and fail the write-back check.
    {
        auto g = pool.fetch(1, LatchMode::kWrite);
        CHECK(g.has_value());
        TreePage(g.value().bytes()).set_page_lsn(1111);
        g.value().mark_dirty();
    }
    {
        auto g = pool.fetch(5, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 50);
    }
    CHECK(disk_page_lsn(fx.disk, 1) == 10);
    {
        auto g = pool.fetch(4, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 40);
    }
    {
        auto g = pool.fetch(3, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 30);
    }
    CHECK(disk_page_lsn(fx.disk, 1) == 1111);
    {
        auto g = pool.fetch(4, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 40);
    }
    fx.disk.close_files();
    cleanup(fx.base);
}

void buffer_full_when_all_pinned() {
    Fixture fx = make_fixture("full", {1, 2, 3});
    BufferPool pool(fx.disk, 2, nullptr);

    auto r1 = pool.fetch(1, LatchMode::kWrite);
    auto r2 = pool.fetch(2, LatchMode::kWrite);
    CHECK(r1.has_value() && r2.has_value());
    PageGuard g1 = std::move(r1).value();
    PageGuard g2 = std::move(r2).value();
    CHECK(g1.active() && g2.active());
    auto g3 = pool.fetch(3, LatchMode::kRead);
    CHECK(!g3.has_value());
    CHECK(g3.error().error == Error::BufferFull);

    // Releasing a pin makes room again.
    g1 = PageGuard{};
    auto g4 = pool.fetch(3, LatchMode::kRead);
    CHECK(g4.has_value());
    fx.disk.close_files();
    cleanup(fx.base);
}

void new_page_and_flush_all() {
    Fixture fx = make_fixture("newpage", {1, 2});
    BufferPool pool(fx.disk, 2, nullptr);

    // new_page: zero-filled, marked dirty by the pool itself.
    {
        auto g = pool.new_page(9, LatchMode::kWrite);
        CHECK(g.has_value());
        bool all_zero = true;
        for (const std::byte b : g.value().bytes()) {
            if (b != std::byte{0}) all_zero = false;
        }
        CHECK(all_zero);
        TreePage(g.value().bytes()).set_page_lsn(99);
    }
    CHECK(pool.flush_all().has_value());
    CHECK(disk_page_lsn(fx.disk, 9) == 99);
    {
        PageImage image;
        CHECK(fx.disk.read_page(9, image).has_value());
        CHECK(TreePage::verify_checksum(image));
    }

    // A fetch-made dirty page reaches disk only at flush_all.
    {
        auto g = pool.fetch(1, LatchMode::kWrite);
        CHECK(g.has_value());
        TreePage(g.value().bytes()).set_page_lsn(111);
        g.value().mark_dirty();
    }
    CHECK(disk_page_lsn(fx.disk, 1) == 10);
    CHECK(pool.flush_all().has_value());
    CHECK(disk_page_lsn(fx.disk, 1) == 111);
    fx.disk.close_files();
    cleanup(fx.base);
}

// F1 regression, deterministic form (Phase 4 audit): two
// concurrent misses for the same page must load ONE copy. The
// WAL hook blocks the victim write-back of the first fetch's
// eviction — the exact window in which the page used to be
// missing from the page table — while a second fetch of the same
// page is issued. With the claim in the page table (inserted at
// victim-reservation time, before the write-back), the second
// fetch waits for the load and then shares the frame; without
// it, it loaded a second copy and one of the two increments
// below was silently lost.
void concurrent_miss_same_page_claim() {
    Fixture fx = make_fixture("claim", {1, 2, 3});
    // Blocking hook: the first write-back invocation waits until
    // the test releases it; later invocations pass through.
    std::mutex hook_mutex;
    std::condition_variable hook_cv;
    bool hook_entered = false;
    bool hook_released = false;
    std::atomic<int> hook_calls{0};
    auto blocking_hook = [&](Lsn) -> std::expected<void, ErrorState> {
        if (hook_calls.fetch_add(1) == 0) {
            std::unique_lock<std::mutex> lock(hook_mutex);
            hook_entered = true;
            hook_cv.notify_all();
            hook_cv.wait(lock, [&] { return hook_released; });
        }
        return {};
    };
    BufferPool pool(fx.disk, 2, blocking_hook);
    // Fill both frames with dirty pages.
    {
        auto g = pool.fetch(1, LatchMode::kWrite);
        CHECK(g.has_value());
        TreePage(g.value().bytes()).set_page_lsn(101);
        g.value().mark_dirty();
    }
    {
        auto g = pool.fetch(2, LatchMode::kWrite);
        CHECK(g.has_value());
        TreePage(g.value().bytes()).set_page_lsn(102);
        g.value().mark_dirty();
    }
    // Each fetcher increments page 3's counter (its page LSN)
    // under the write latch.
    auto fetch_and_increment = [&](bool& ok) {
        auto g = pool.fetch(3, LatchMode::kWrite);
        if (!g) {
            ok = false;
            return;
        }
        ok = true;
        auto& guard = g.value();
        TreePage(guard.bytes())
            .set_page_lsn(guard_page_lsn(guard) + 1);
        guard.mark_dirty();
    };
    bool ok_a = false;
    bool ok_b = false;
    std::thread a([&] { fetch_and_increment(ok_a); });
    {
        std::unique_lock<std::mutex> lock(hook_mutex);
        hook_cv.wait(lock, [&] { return hook_entered; });
    }
    // A is now inside the victim write-back, with page 3 claimed
    // (fixed code) or not yet mapped (pre-fix code). Issue the
    // racing fetch and give it time to reach the claim wait.
    std::thread b([&] { fetch_and_increment(ok_b); });
    std::this_thread::sleep_for(std::chrono::milliseconds(300));
    {
        std::lock_guard<std::mutex> lock(hook_mutex);
        hook_released = true;
    }
    hook_cv.notify_all();
    a.join();
    b.join();
    CHECK(ok_a && ok_b);
    CHECK(hook_calls.load() >= 1);
    CHECK(pool.flush_all().has_value());
    // Page 3 started at LSN 30; both increments must have landed
    // on the one loaded copy.
    CHECK(disk_page_lsn(fx.disk, 3) == 32);
    fx.disk.close_files();
    cleanup(fx.base);
}

// F1 regression, counter form (Phase 4 audit): many threads
// increment per-page counters (the page LSN) through the pool
// with fewer frames than pages, so misses, claims and evictions
// interleave constantly. A duplicate load loses increments: the
// totals are exact, so any loss fails the test.
void concurrent_per_page_counters() {
    constexpr int kPages = 16;
    constexpr int kThreads = 8;
    constexpr int kPerThread = 500;
    std::vector<PageId> pages;
    for (int i = 1; i <= kPages; ++i) pages.push_back(i);
    Fixture fx = make_fixture("counters", pages);
    BufferPool pool(fx.disk, 4, nullptr);
    std::atomic<long> ticket{0};
    std::atomic<bool> failed{false};
    std::atomic<int> bad_error{0};  // an Error value other than
                                    // BufferFull, if one occurred
    std::vector<std::thread> threads;
    for (int t = 0; t < kThreads; ++t) {
        threads.emplace_back([&] {
            for (int i = 0; i < kPerThread; ++i) {
                const PageId page = static_cast<PageId>(
                    1 + (ticket.fetch_add(1) % kPages));
                // BufferFull is transient (all frames pinned by
                // other increments); retry for it. (Workers record
                // failures in atomics; only the main thread CHECKs.)
                for (long spin = 0;; ++spin) {
                    auto g = pool.fetch(page, LatchMode::kWrite);
                    if (g) {
                        auto& guard = g.value();
                        TreePage(guard.bytes())
                            .set_page_lsn(guard_page_lsn(guard) + 1);
                        guard.mark_dirty();
                        break;
                    }
                    if (g.error().error != Error::BufferFull) {
                        bad_error.store(
                            static_cast<int>(g.error().error));
                        failed.store(true);
                        return;
                    }
                    if (spin > 1000000) {
                        failed.store(true);
                        return;
                    }
                    std::this_thread::yield();
                }
            }
        });
    }
    for (auto& th : threads) th.join();
    CHECK(!failed.load());
    CHECK(bad_error.load() == 0);
    CHECK(pool.flush_all().has_value());
    // Every page received exactly kThreads*kPerThread/kPages
    // increments on top of its initial LSN (id * 10).
    constexpr long kPerPage = kThreads * kPerThread / kPages;
    for (int i = 1; i <= kPages; ++i) {
        CHECK(disk_page_lsn(fx.disk, static_cast<PageId>(i)) ==
              static_cast<Lsn>(i * 10 + kPerPage));
    }
    fx.disk.close_files();
    cleanup(fx.base);
}

void corrupt_page_rejected_on_load() {
    Fixture fx = make_fixture("corrupt", {1, 6});
    // Flip a byte in page 6's on-disk copy.
    auto raw = File::open(fx.base, O_RDWR);
    CHECK(raw.has_value());
    if (raw) {
        const std::byte flip = std::byte{0xAB};
        CHECK(raw.value()
                  .write_at(6 * kPageSize + 100,
                            std::span<const std::byte>(&flip, 1))
                  .has_value());
        raw.value().close();
    }
    BufferPool pool(fx.disk, 2, nullptr);
    auto bad = pool.fetch(6, LatchMode::kRead);
    CHECK(!bad.has_value());
    CHECK(bad.error().error == Error::Corrupt);
    // The pool is still usable for good pages.
    auto good = pool.fetch(1, LatchMode::kRead);
    CHECK(good.has_value());
    fx.disk.close_files();
    cleanup(fx.base);
}

}  // namespace

// ----------------------------------------------------------------
// The epoch PageImage seed rule (03 section 3.2): a page
// re-dirtied by a span record after a write-back is seeded in
// the DPT snapshot at its epoch PageImage's position, not at
// the span; the entry survives write-backs and frame
// evictions, is kept by a completion-time prune while the page
// is dirty, and lapses at the first prune that finds the page
// clean. A page whose episode opened with its PageImage keeps
// that position as its seed (the frame recLSN already names
// it — no change).
// ----------------------------------------------------------------
void epoch_fpi_seed_rule() {
    auto seed_of = [](const BufferPool& pool, PageId id) {
        for (const auto& [page_id, seed] :
             pool.snapshot_dirty_pages()) {
            if (page_id == id) return std::optional<Lsn>(seed);
        }
        return std::optional<Lsn>{};
    };

    {
        auto fx = make_fixture("fpi-seed", {2, 3});
        BufferPool pool(fx.disk, 2, nullptr);
        // Page 2's episode opens with its PageImage at 100; a
        // span follows at 110. The seed is the PageImage's
        // position (which the frame recLSN also names here).
        {
            auto g = pool.fetch(2, LatchMode::kWrite);
            CHECK(g.has_value());
        }
        pool.note_page_fpi(2, 100);
        pool.note_page_record(2, 100);
        pool.note_page_record(2, 110);
        CHECK(seed_of(pool, 2) == std::optional<Lsn>(100));
        // Write-back: the frame goes clean, the entry survives.
        CHECK(pool.flush_all().has_value());
        CHECK(seed_of(pool, 2) == std::nullopt);
        // Re-dirty by a bare span at 120 — the (alpha) shape.
        // The seed is still the PageImage's position, not 120.
        pool.note_page_record(2, 120);
        CHECK(seed_of(pool, 2) == std::optional<Lsn>(100));
        // A completion-time prune keeps a dirty page's entry.
        pool.prune_epoch_fpi();
        CHECK(seed_of(pool, 2) == std::optional<Lsn>(100));
        // Written back again and pruned while clean: the entry
        // lapses, and a later bare span seeds at itself.
        CHECK(pool.flush_all().has_value());
        pool.prune_epoch_fpi();
        pool.note_page_record(2, 130);
        CHECK(seed_of(pool, 2) == std::optional<Lsn>(130));
        // Control: page 3's episode opens with its PageImage at
        // 200 and is never written back; seed unchanged at 200.
        {
            auto g = pool.fetch(3, LatchMode::kWrite);
            CHECK(g.has_value());
        }
        pool.note_page_fpi(3, 200);
        pool.note_page_record(3, 200);
        pool.note_page_record(3, 210);
        CHECK(seed_of(pool, 3) == std::optional<Lsn>(200));
        cleanup(fx.base);
    }

    {
        // The entry also survives the page's frame eviction:
        // with two frames, cycling pages 3 and 4 forces page
        // 2's dirty frame out (its stamp 999 lands on disk,
        // proving the eviction write-back happened).
        auto fx = make_fixture("fpi-evict", {2, 3, 4});
        BufferPool pool(fx.disk, 2, nullptr);
        {
            auto g = pool.fetch(2, LatchMode::kWrite);
            CHECK(g.has_value());
            TreePage(g.value().bytes()).set_page_lsn(999);
            pool.note_page_fpi(2, 100);
            pool.note_page_record(2, 100);
            g.value().mark_dirty();
        }
        for (int i = 0; i < 6; ++i) {
            auto g = pool.fetch(i % 2 == 0 ? 3 : 4, LatchMode::kRead);
            CHECK(g.has_value());
        }
        CHECK(disk_page_lsn(fx.disk, 2) == 999);
        // Reloaded and re-dirtied by a bare span: the seed is
        // still the epoch PageImage's position.
        {
            auto g = pool.fetch(2, LatchMode::kRead);
            CHECK(g.has_value());
        }
        pool.note_page_record(2, 300);
        CHECK(seed_of(pool, 2) == std::optional<Lsn>(100));
        cleanup(fx.base);
    }
}

int main() {
    clock_eviction_order();
    buffer_full_when_all_pinned();
    new_page_and_flush_all();
    concurrent_miss_same_page_claim();
    concurrent_per_page_counters();
    corrupt_page_rejected_on_load();
    epoch_fpi_seed_rule();

    if (failures != 0) {
        std::fprintf(stderr, "buffer_pool_test: %d check(s) failed\n",
                     failures);
        return 1;
    }
    std::puts("buffer_pool_test: all checks passed");
    return 0;
}
