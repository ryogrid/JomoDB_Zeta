#include "storage/buffer_pool.hpp"

#include <algorithm>
#include <cassert>
#include <system_error>
#include <unordered_set>
#include <utility>

namespace jomodb {

// ------------------------------------------------------------------
// PageGuard
// ------------------------------------------------------------------

PageGuard::PageGuard(BufferPool* pool, std::size_t frame, PageId page_id,
                     LatchMode mode)
    : pool_(pool), frame_(frame), page_id_(page_id) {
    // Deferred: the latch is taken by acquire() once the guard is
    // fully constructed, so a throwing lock acquisition cannot leak
    // the pin get_frame has already taken.
    if (mode == LatchMode::kRead) {
        read_lock_ = std::shared_lock<std::shared_mutex>(
            pool_->frames_[frame]->latch, std::defer_lock);
    } else {
        write_lock_ = std::unique_lock<std::shared_mutex>(
            pool_->frames_[frame]->latch, std::defer_lock);
    }
}

void PageGuard::acquire() {
    if (write_lock_.mutex() != nullptr) {
        write_lock_.lock();
    } else {
        read_lock_.lock();
    }
}

PageGuard::PageGuard(PageGuard&& other) noexcept
    : pool_(other.pool_),
      frame_(other.frame_),
      page_id_(other.page_id_),
      read_lock_(std::move(other.read_lock_)),
      write_lock_(std::move(other.write_lock_)),
      dirty_requested_(other.dirty_requested_) {
    other.pool_ = nullptr;
    other.dirty_requested_ = false;
}

PageGuard& PageGuard::operator=(PageGuard&& other) noexcept {
    if (this != &other) {
        release();
        pool_ = other.pool_;
        frame_ = other.frame_;
        page_id_ = other.page_id_;
        read_lock_ = std::move(other.read_lock_);
        write_lock_ = std::move(other.write_lock_);
        dirty_requested_ = other.dirty_requested_;
        other.pool_ = nullptr;
        other.dirty_requested_ = false;
    }
    return *this;
}

PageGuard::~PageGuard() { release(); }

void PageGuard::release() {
    if (pool_ == nullptr) return;
    BufferPool* pool = pool_;
    pool_ = nullptr;
    // Unlatch, then unpin (04 section 3); the dirty flag is applied
    // under the pool mutex together with the unpin.
    read_lock_ = std::shared_lock<std::shared_mutex>{};
    write_lock_ = std::unique_lock<std::shared_mutex>{};
    pool->unpin(frame_, dirty_requested_);
    dirty_requested_ = false;
}

std::span<std::byte, kPageSize> PageGuard::bytes() {
    assert(pool_ != nullptr);
    return pool_->frame_bytes(frame_);
}

std::span<const std::byte, kPageSize> PageGuard::bytes() const {
    assert(pool_ != nullptr);
    return pool_->frames_[frame_]->image;
}

// ------------------------------------------------------------------
// BufferPool
// ------------------------------------------------------------------

BufferPool::BufferPool(DiskManager& disk, std::size_t frame_count,
                       WalFlushHook wal_flush_hook)
    : disk_(disk),
      wal_flush_hook_(std::move(wal_flush_hook)),
      meta_(frame_count) {
    assert(frame_count >= 1);
    frames_.reserve(frame_count);
    for (std::size_t i = 0; i < frame_count; ++i) {
        frames_.push_back(std::make_unique<Frame>());
    }
}

std::optional<std::size_t> BufferPool::pick_victim_locked() {
    const std::size_t frame_count = frames_.size();
    // Two revolutions always suffice: the first clears every ref bit
    // it passes, so the second finds any unpinned frame (04
    // section 4). Ending the loop means every frame is pinned.
    for (std::size_t steps = 0; steps < 2 * frame_count; ++steps) {
        const std::size_t idx = clock_hand_;
        clock_hand_ = (clock_hand_ + 1) % frame_count;
        FrameMeta& meta = meta_[idx];
        if (meta.pin_count > 0) continue;  // in use; ref_bit untouched
        if (meta.ref_bit) {
            meta.ref_bit = false;  // second chance
            continue;
        }
        return idx;
    }
    return std::nullopt;
}

std::expected<void, ErrorState> BufferPool::write_back_frame(std::size_t frame) {
    PageId page_id;
    {
        std::lock_guard<std::mutex> lock(mutex_);
        page_id = *meta_[frame].page_id;
    }
    // The frame is read-latched during the write (04 section 5):
    // the copy, the WAL hook, the checksum seal and the disk write
    // all happen under the read latch, so no writer can change the
    // image mid-write.
    std::shared_lock<std::shared_mutex> read_lock(frames_[frame]->latch);
    PageImage copy = frames_[frame]->image;
    // WAL rule (04 section 5): flush the WAL up to the page's LSN
    // before the page itself is written. Phase 1's hook is a no-op.
    const Lsn lsn = TreePage(copy).page_lsn();
    if (wal_flush_hook_) {
        auto flushed = wal_flush_hook_(lsn);
        if (!flushed) return flushed;
    }
    // The seal dispatches on the page's format (tree or
    // overflow, design-mvcc/06 section 2.1): the two layouts
    // keep their checksums at different offsets.
    seal_page_checksum(copy);
    auto written = disk_.write_page(page_id, copy);
    if (!written) return written;
    {
        // The dirty flag is cleared under the pool mutex while the
        // read latch is still held (Phase 4 audit, finding F3):
        // the next writer can only acquire the write latch after
        // this latch is released, which is after the clear, so its
        // mark-dirty (applied at unpin) always lands after the
        // clear. Clearing after unlatching would race it — a
        // modification in between would be marked clean without
        // ever reaching the disk. Taking the pool mutex under the
        // latch is safe here: no path holds the pool mutex while
        // acquiring a latch (fetch pins under the mutex and
        // latches only after releasing it), so the order
        // latch -> pool mutex has no cycle.
        std::lock_guard<std::mutex> lock(mutex_);
        if (meta_[frame].page_id == page_id) {
            meta_[frame].dirty = false;
            meta_[frame].rec_lsn = kNoRecLsn;  // clean again
        }
    }
    read_lock.unlock();
    return {};
}

void BufferPool::unpin(std::size_t frame, bool mark_dirty) {
    std::lock_guard<std::mutex> lock(mutex_);
    FrameMeta& meta = meta_[frame];
    if (mark_dirty && !meta.dirty) {
        meta.dirty = true;
        if (meta.rec_lsn == kNoRecLsn) {
            // Backstop: the logging sink normally reports the
            // page's first record through note_page_record before
            // the guard is released, which is the transition that
            // sets the recLSN. A dirty mark that arrives without
            // one (no sink path should produce it) falls back to
            // the page's current stamp — the newest record the
            // page carries — rather than leaving a dirty page
            // outside the DPT entirely.
            meta.rec_lsn = TreePage(frames_[frame]->image).page_lsn();
        }
    }
    assert(meta.pin_count > 0);
    meta.pin_count -= 1;
}

void BufferPool::note_page_record(PageId page_id, Lsn lsn) {
    std::lock_guard<std::mutex> lock(mutex_);
    const auto it = page_table_.find(page_id);
    if (it == page_table_.end()) return;  // not resident: see header
    FrameMeta& meta = meta_[it->second];
    if (!meta.dirty) {
        // First record since the page was last known clean: the
        // frame enters the dirty page table with this recLSN.
        meta.dirty = true;
        meta.rec_lsn = lsn;
    } else if (meta.rec_lsn == kNoRecLsn) {
        // The frame was marked dirty before its first record
        // existed (a newly created page filled by new_page): this
        // append — the page's publication — is that record.
        meta.rec_lsn = lsn;
    }
    // Already dirty with a recLSN: the first record stands.
}

void BufferPool::note_page_fpi(PageId page_id, Lsn lsn) {
    std::lock_guard<std::mutex> lock(mutex_);
    // Emissions for one page are serialised by its write latch
    // (the emitting sink holds the page's guard), so LSNs for a
    // page arrive in increasing order and a plain store keeps
    // the newest PageImage's position.
    epoch_fpi_[page_id] = lsn;
}

void BufferPool::prune_epoch_fpi() {
    std::lock_guard<std::mutex> lock(mutex_);
    if (epoch_fpi_.empty()) return;
    std::unordered_set<PageId> dirty_pages;
    for (const FrameMeta& meta : meta_) {
        if (meta.page_id.has_value() && meta.dirty) {
            dirty_pages.insert(*meta.page_id);
        }
    }
    std::erase_if(epoch_fpi_, [&](const auto& entry) {
        return !dirty_pages.contains(entry.first);
    });
}

std::vector<std::pair<PageId, Lsn>> BufferPool::snapshot_dirty_pages()
    const {
    std::vector<std::pair<PageId, Lsn>> out;
    {
        std::lock_guard<std::mutex> lock(mutex_);
        for (const FrameMeta& meta : meta_) {
            if (meta.page_id.has_value() && meta.dirty &&
                meta.rec_lsn != kNoRecLsn) {
                // The seed rule of 03 section 3.2: a page with
                // an epoch PageImage entry is seeded at the
                // entry's position, not at the frame's recLSN —
                // the recLSN may name a span record appended
                // after a write-back, above the PageImage redo
                // would need to repair a torn copy of the page.
                Lsn seed = meta.rec_lsn;
                const auto fpi = epoch_fpi_.find(*meta.page_id);
                if (fpi != epoch_fpi_.end()) seed = fpi->second;
                out.emplace_back(*meta.page_id, seed);
            }
        }
    }
    std::sort(out.begin(), out.end());
    return out;
}

std::expected<void, ErrorState> BufferPool::flush_pages(
    const std::vector<PageId>& page_ids) {
    const std::unordered_set<PageId> wanted(page_ids.begin(),
                                            page_ids.end());
    std::expected<void, ErrorState> first_error = {};
    for (std::size_t frame = 0; frame < frames_.size(); ++frame) {
        bool pinned = false;
        {
            std::lock_guard<std::mutex> lock(mutex_);
            FrameMeta& meta = meta_[frame];
            // Same pinning discipline as flush_all (see its
            // comment): write_back_frame needs the frame pinned
            // by the caller, and loading/evicting frames are
            // skipped — their write-back is owned by the fetch
            // in progress.
            if (meta.page_id.has_value() && meta.dirty &&
                wanted.contains(*meta.page_id) && !meta.loading &&
                !meta.evicting) {
                meta.pin_count += 1;
                pinned = true;
            }
        }
        if (!pinned) continue;
        auto written = write_back_frame(frame);
        if (!written && first_error) first_error = written;
        std::lock_guard<std::mutex> lock(mutex_);
        meta_[frame].pin_count -= 1;
    }
    return first_error;
}

std::expected<PageGuard, ErrorState> BufferPool::fetch(PageId page_id, LatchMode mode) {
    return get_frame(page_id, mode, FillSource::kDisk, nullptr);
}

std::expected<PageGuard, ErrorState> BufferPool::new_page(PageId page_id, LatchMode mode) {
    // The caller is about to overwrite the whole page; a read latch
    // would make that a data race by contract, so reject it here
    // instead of latching in the wrong mode.
    if (mode != LatchMode::kWrite) {
        return std::unexpected(ErrorState{Error::InvalidArgument});
    }
    return get_frame(page_id, mode, FillSource::kZeros, nullptr);
}

std::expected<PageGuard, ErrorState> BufferPool::load_image(PageId page_id,
                                                            const PageImage& image) {
    return get_frame(page_id, LatchMode::kWrite, FillSource::kImage, &image);
}

std::expected<PageGuard, ErrorState> BufferPool::get_frame(PageId page_id, LatchMode mode,
                                        FillSource fill, const PageImage* image) {
    const bool create = fill != FillSource::kDisk;
    while (true) {
        std::size_t frame;
        {
            std::unique_lock<std::mutex> lock(mutex_);
            const auto it = page_table_.find(page_id);
            if (it != page_table_.end()) {
                frame = it->second;
                FrameMeta& meta = meta_[frame];
                if (meta.loading || meta.evicting) {
                    // Another fetch is loading this page (or evicting
                    // its frame's old page): wait, then start over —
                    // the frame may have been remapped meanwhile.
                    load_cv_.wait(lock, [&] {
                        return !meta_[frame].loading &&
                               !meta_[frame].evicting;
                    });
                    continue;
                }
                meta.pin_count += 1;
                meta.ref_bit = true;
                lock.unlock();
                PageGuard guard(this, frame, page_id, mode);
                try {
                    guard.acquire();
                } catch (const std::system_error& e) {
                    // The pin above must not leak: detach the guard
                    // (its destructor then unpins nothing) and unpin
                    // here.
                    guard.pool_ = nullptr;
                    unpin(frame, /*mark_dirty=*/false);
                    return std::unexpected(ErrorState{Error::Io, e.code()});
                }
                if (create) {
                    // Defensive: new_page on an already-cached page
                    // (Phase 2 always passes a fresh PageId). Zero it
                    // under the write latch; the dirty flag goes
                    // through the guard, like any other write. For
                    // load_image the supplied image replaces the
                    // cached content the same way.
                    auto bytes = guard.bytes();
                    if (fill == FillSource::kImage) {
                        std::copy(image->begin(), image->end(), bytes.begin());
                    } else {
                        std::fill(bytes.begin(), bytes.end(), std::byte{0});
                    }
                    guard.mark_dirty();
                }
                return guard;
            }

            // Miss: choose a victim and reserve it. The victim's old
            // page stays mapped while eviction is in progress, so a
            // concurrent fetch of that page waits on the evicting
            // flag instead of loading a second, stale copy (04
            // section 3). The new page is claimed in the page table
            // at the same moment, before the write-back: without
            // the claim, a concurrent miss for the same page would
            // take its own victim and load a second copy, and the
            // later remap would orphan the first frame — whose
            // guard is still handed out, so its caller's writes
            // would go to a frame the table no longer names and be
            // lost (Phase 4 audit, finding F1). A fetch of the new
            // page now finds the claim and waits on the same flags.
            const auto victim = pick_victim_locked();
            if (!victim) {
                return std::unexpected(ErrorState{Error::BufferFull});
            }
            frame = *victim;
            FrameMeta& meta = meta_[frame];
            const std::optional<PageId> old_page = meta.page_id;
            const bool old_dirty = meta.dirty;
            meta.evicting = true;
            meta.pin_count = 1;
            page_table_[page_id] = frame;  // the claim
            lock.unlock();

            if (old_page && old_dirty) {
                auto written = write_back_frame(frame);
                if (!written) {
                    std::lock_guard<std::mutex> cleanup_lock(mutex_);
                    page_table_.erase(page_id);  // release the claim
                    meta_[frame].evicting = false;
                    meta_[frame].pin_count = 0;
                    load_cv_.notify_all();
                    return std::unexpected(written.error());
                }
            }

            {
                std::lock_guard<std::mutex> remap_lock(mutex_);
                if (old_page) page_table_.erase(*old_page);
                page_table_[page_id] = frame;
                FrameMeta& m = meta_[frame];
                m.page_id = page_id;
                m.loading = true;
                m.evicting = false;
                m.dirty = false;
                m.rec_lsn = kNoRecLsn;
                m.ref_bit = false;
            }
        }

        // Eviction/loading path (no pool mutex held): fill the frame.
        std::expected<void, ErrorState> loaded = {};
        if (fill == FillSource::kZeros) {
            frames_[frame]->image.fill(std::byte{0});
        } else if (fill == FillSource::kImage) {
            frames_[frame]->image = *image;
        } else {
            auto read = disk_.read_page(page_id, frames_[frame]->image);
            if (!read) {
                loaded = read;
            } else if (!verify_page_checksum(frames_[frame]->image)) {
                loaded = std::unexpected(ErrorState{Error::Corrupt});
            }
        }
        {
            std::lock_guard<std::mutex> lock(mutex_);
            FrameMeta& meta = meta_[frame];
            meta.loading = false;
            if (loaded) {
                meta.ref_bit = true;
                if (create) meta.dirty = true;
            } else {
                page_table_.erase(page_id);
                meta.page_id = std::nullopt;
                meta.pin_count = 0;
            }
            load_cv_.notify_all();
        }
        if (!loaded) {
            return std::unexpected(loaded.error());
        }
        PageGuard guard(this, frame, page_id, mode);
        try {
            guard.acquire();
        } catch (const std::system_error& e) {
            // Same pin-leak guard as the hit path: the frame stays
            // mapped and loaded; only the pin is dropped.
            guard.pool_ = nullptr;
            unpin(frame, /*mark_dirty=*/false);
            return std::unexpected(ErrorState{Error::Io, e.code()});
        }
        return guard;
    }
}

std::expected<void, ErrorState> BufferPool::flush_all() {
    std::expected<void, ErrorState> first_error = {};
    for (std::size_t frame = 0; frame < frames_.size(); ++frame) {
        bool pinned = false;
        {
            std::lock_guard<std::mutex> lock(mutex_);
            FrameMeta& meta = meta_[frame];
            // write_back_frame requires the frame pinned by the
            // caller, so pin it here. Frames being loaded or evicted
            // are skipped: their write-back (if any) is owned by the
            // fetch in progress, and pinning them could deadlock
            // against it.
            if (meta.page_id.has_value() && meta.dirty && !meta.loading &&
                !meta.evicting) {
                meta.pin_count += 1;
                pinned = true;
            }
        }
        if (!pinned) continue;
        auto written = write_back_frame(frame);
        if (!written && first_error) first_error = written;
        std::lock_guard<std::mutex> lock(mutex_);
        meta_[frame].pin_count -= 1;
    }
    return first_error;
}

}  // namespace jomodb
