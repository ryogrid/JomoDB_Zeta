#pragma once

// Buffer pool (04-buffer-pool.md): the only path between the B-link
// tree and the DB file. Frames are split in two per section 2 —
// bookkeeping (FrameMeta) under the pool mutex, page images behind
// one std::shared_mutex latch per frame — because the latch must be
// acquirable after the pool mutex is released.

#include <condition_variable>
#include <cstddef>
#include <functional>
#include <memory>
#include <mutex>
#include <optional>
#include <shared_mutex>
#include <unordered_map>
#include <vector>

#include "storage/disk_manager.hpp"
#include "jomodb/jomodb.hpp"
#include "storage/page.hpp"

namespace jomodb {

enum class LatchMode { kRead, kWrite };

// Sentinel recLSN for a frame that carries no dirty-page-table
// information: the page is clean, or it is dirty but no WAL
// record for it has been appended yet (a freshly created page in
// the window between the pool marking the frame dirty and the
// transaction layer publishing it — see note_page_record). A
// checkpoint's DPT snapshot skips such frames: the page's first
// record, when it lands, is after the checkpoint's Begin record,
// so analysis picks the page up from the scan instead (03
// section 4.1).
inline constexpr Lsn kNoRecLsn = ~Lsn{0};

// The WAL-rule hook invoked before a dirty page is written back with
// the page's LSN (04 section 5, step 1). Phase 1: DbInner injects a
// no-op; Phase 3 wires it to the log manager's flush_up_to.
using WalFlushHook = std::function<std::expected<void, ErrorState>(Lsn)>;

class BufferPool;

// RAII handle for a latched, pinned page (04 section 3). Move-only.
// Destruction unlatches, then unpins, on every exit path.
class PageGuard {
  public:
    PageGuard() = default;
    PageGuard(PageGuard&& other) noexcept;
    PageGuard& operator=(PageGuard&& other) noexcept;
    PageGuard(const PageGuard&) = delete;
    PageGuard& operator=(const PageGuard&) = delete;
    ~PageGuard();

    // Write guards only: asks for the frame's dirty flag to be set
    // under the pool mutex when the guard is destroyed.
    void mark_dirty() { dirty_requested_ = true; }

    std::span<std::byte, kPageSize> bytes();
    std::span<const std::byte, kPageSize> bytes() const;
    PageId page_id() const { return page_id_; }
    bool active() const { return pool_ != nullptr; }

  private:
    friend class BufferPool;
    // Constructs the lock object with std::defer_lock; the latch
    // itself is taken by acquire(), called by BufferPool::get_frame
    // under a try/catch so a throwing lock cannot leak the pin.
    PageGuard(BufferPool* pool, std::size_t frame, PageId page_id,
              LatchMode mode);
    void acquire();
    void release();

    BufferPool* pool_ = nullptr;  // non-owning
    std::size_t frame_ = 0;
    PageId page_id_ = kNoPage;
    // Exactly one of these holds the frame's latch.
    std::shared_lock<std::shared_mutex> read_lock_;
    std::unique_lock<std::shared_mutex> write_lock_;
    bool dirty_requested_ = false;
};

class BufferPool {
  public:
    BufferPool(DiskManager& disk, std::size_t frame_count,
               WalFlushHook wal_flush_hook);
    BufferPool(const BufferPool&) = delete;
    BufferPool& operator=(const BufferPool&) = delete;

    // The single entry point used by the tree (04 section 3).
    std::expected<PageGuard, ErrorState> fetch(PageId page_id, LatchMode mode);
    // Like fetch, but skips the disk read: the frame is zero-filled
    // and marked dirty; the caller is about to overwrite the page.
    // Write latch only — any other mode returns
    // Error::InvalidArgument.
    std::expected<PageGuard, ErrorState> new_page(PageId page_id, LatchMode mode);
    // Like fetch, but the frame is filled from `image` instead of
    // the disk: recovery's way of installing a PageImage record's
    // content over a torn (checksum-failing) or missing page, the
    // one case where fetch itself must fail (03 section 3.2). The
    // frame is marked dirty; the caller stamps it. Write latch
    // only, like new_page.
    std::expected<PageGuard, ErrorState> load_image(PageId page_id,
                                                    const PageImage& image);
    // Writes back every dirty frame (Db::close path, 04 section 5).
    // Attempts all frames; returns the first error encountered.
    std::expected<void, ErrorState> flush_all();

    // Records that a WAL record at `lsn` now exists for
    // `page_id` (design-mvcc/03 section 4.1's dirty page table).
    // The logging sink calls this immediately after appending
    // each record for a page it is modifying, while the page's
    // guard is still held: if the frame was clean, this append is
    // the page's first record since it was last known clean, so
    // the frame becomes dirty with recLSN = `lsn`; if the frame
    // was already dirty, the recLSN stands (only the FIRST record
    // since clean counts — that is what makes the checkpoint's
    // DPT snapshot agree with the recLSN analysis derives from
    // its scan, 04 section 4.2). Marking the frame dirty here,
    // rather than waiting for the guard's unpin, closes the
    // window in which a page has records in the log but is not
    // yet in the DPT — a checkpoint snapshotting in that window
    // would publish a redo point past records whose page it never
    // flushed. A page that is not resident cannot have a record
    // appended for it (the sink holds its guard), so a lookup
    // miss is a no-op.
    void note_page_record(PageId page_id, Lsn lsn);
    // Records that a PageImage record at `lsn` was appended for
    // `page_id` in the current checkpoint epoch: trigger 1's
    // pre-image and trigger 2's publication alike (03 section
    // 3.1). Every emission site reports its append here, next to
    // its note_page_record call. The map is keyed by page, not
    // by frame, so an entry survives the page's write-backs and
    // frame evictions within the epoch; a newer PageImage for
    // the same page replaces the entry (any PageImage is a
    // complete image — replay from the newest one reconstructs
    // the page, the records it skips being exactly those its
    // image already reflects). Entries lapse at checkpoint
    // completion (prune_epoch_fpi), and only for pages then
    // clean. snapshot_dirty_pages seeds a page that has an
    // entry at the entry's position instead of the frame's
    // recLSN (03 section 3.2's seed rule): the frame's recLSN
    // can name a span record — the page was re-dirtied after a
    // write-back, in the same epoch — and redo's gate would
    // then never reach the epoch's PageImage below it, leaving
    // a torn page unrepairable.
    void note_page_fpi(PageId page_id, Lsn lsn);
    // Drops the epoch PageImage entries of the pages that are
    // clean at a checkpoint completion. Called from
    // DbInner::note_checkpoint_end, the moment the FPI
    // reference point advances: from then on, a clean page's
    // stamp predates the new reference point, so its next
    // modification fires trigger 1 and records a fresh entry.
    // Entries for pages still dirty are kept: a carried page
    // that is never modified again must still seed at its FPI,
    // and one that is modified refreshes its entry through the
    // trigger (its stamp predates the new End). A page that is
    // not resident is clean by construction — eviction writes
    // a dirty page back before reusing its frame — so an entry
    // survives exactly when some frame holds its page dirty.
    void prune_epoch_fpi();
    // The dirty page table snapshot of 03 section 4.1, step 2:
    // (page ID, recLSN) for every resident dirty page that has a
    // recLSN, sorted by page ID so checkpoint records are
    // deterministic. A page with an epoch PageImage entry is
    // seeded at that entry's position rather than at its
    // frame's recLSN (see note_page_fpi). Taken under the pool
    // mutex, as the design prescribes ("under the transaction /
    // buffer-pool bookkeeping mutex").
    std::vector<std::pair<PageId, Lsn>> snapshot_dirty_pages() const;
    // Writes back the listed pages that are still resident and
    // dirty (the checkpoint protocol's step 3: exactly the DPT
    // snapshot's pages). A listed page that is no longer resident
    // was written back by its eviction; one that is resident but
    // clean was written back since the snapshot; one being loaded
    // or evicted has its write-back owned by the fetch in
    // progress — all three are already durable or on their way,
    // and the snapshot's recLSN keeps their records reachable for
    // redo regardless, so skipping them cannot lose data.
    // Attempts every listed page; returns the first error.
    std::expected<void, ErrorState> flush_pages(
        const std::vector<PageId>& page_ids);

  private:
    friend class PageGuard;

    // Bookkeeping: one entry per frame, inside the pool mutex state.
    struct FrameMeta {
        std::optional<PageId> page_id;  // nullopt when the frame is empty
        std::uint32_t pin_count = 0;
        bool dirty = false;
        // The page's recLSN for the dirty page table (03 section
        // 4.1): the LSN of the first WAL record for this page
        // since it was last known clean. Set by note_page_record
        // on the clean-to-dirty transition; kNoRecLsn while the
        // page is clean or still awaiting its first record.
        Lsn rec_lsn = kNoRecLsn;
        bool ref_bit = false;    // Clock reference bit
        bool loading = false;    // a disk load into this frame is in progress
        bool evicting = false;   // the old page is being written back for reuse
    };

    // Heap-allocated behind unique_ptr: std::shared_mutex is neither
    // copyable nor movable, so every Frame stays at a stable address.
    struct Frame {
        std::shared_mutex latch;
        PageImage image{};
    };

    // How a miss fills the frame: from disk (fetch), with zeros
    // (new_page), or from a caller-supplied image (load_image).
    enum class FillSource { kDisk, kZeros, kImage };
    std::expected<PageGuard, ErrorState> get_frame(PageId page_id, LatchMode mode,
                                                   FillSource fill,
                                                   const PageImage* image);
    // Clock sweep (04 section 4). Precondition: mutex_ held.
    std::optional<std::size_t> pick_victim_locked();
    // Writes the frame's current page back: WAL hook, seal checksum,
    // positioned write, clear dirty. Precondition: the frame is
    // pinned by the caller and its meta still names the page.
    std::expected<void, ErrorState> write_back_frame(std::size_t frame);
    void unpin(std::size_t frame, bool mark_dirty);
    std::span<std::byte, kPageSize> frame_bytes(std::size_t frame) {
        return frames_[frame]->image;
    }

    DiskManager& disk_;
    WalFlushHook wal_flush_hook_;
    std::vector<std::unique_ptr<Frame>> frames_;
    std::vector<FrameMeta> meta_;
    std::unordered_map<PageId, std::size_t> page_table_;
    // The current checkpoint epoch's PageImage position per
    // page (see note_page_fpi). Guarded by mutex_, like the
    // frame bookkeeping it seeds: the snapshot reads a page's
    // frame recLSN and its epoch entry under one lock
    // acquisition, so no append can slip between the two.
    std::unordered_map<PageId, Lsn> epoch_fpi_;
    std::size_t clock_hand_ = 0;
    mutable std::mutex mutex_;
    std::condition_variable load_cv_;
};

}  // namespace jomodb
