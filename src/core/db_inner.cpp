#include "core/db_inner.hpp"

#include <algorithm>
#include <chrono>
#include <limits>
#include <utility>
#include <vector>

#include <fcntl.h>

#include "recovery/recovery.hpp"
#include "tx/spill_file.hpp"
#include "wal/checkpoint.hpp"
#include "wal/log_manager.hpp"

namespace jomodb {
namespace {

// NOTES (Phase 1 choices, design-silent):
// - created-with version encodes the library version as
//   (major << 32) | minor in the meta page's 8-byte field.
// - next_tx_id starts at 1; TxId 0 stays unused so it can double as
//   a "none" sentinel in later phases.
// - The create path syncs the DB file once at the end, so a database
//   whose open() reported success is durable as initialized.
constexpr std::uint64_t kCreatedWithVersion =
    (static_cast<std::uint64_t>(kVersionMajor) << 32) |
    static_cast<std::uint64_t>(kVersionMinor);

std::expected<void, ErrorState> check_options(const Options& options) {
    if (options.frame_count == 0) {
        return std::unexpected(ErrorState{Error::InvalidArgument});
    }
    return {};
}

// The LoadedConfig the two-argument open entry points run with:
// the compiled-in defaults, with the Options frame count stamped
// in (the public path's precedence rule of 00 section 4.3,
// applied uniformly so DbInner only ever reads the Config).
internal::LoadedConfig defaults_loaded(const Options& options) {
    internal::LoadedConfig loaded;
    loaded.config.frame_count = options.frame_count;
    return loaded;
}

// Copies the log.* keys of the Config into the logger's plain
// settings struct (the logger deliberately does not depend on
// the Config type). The generation count is clamped into the
// int range rather than narrowed, as config.hpp's comment at
// the member prescribes.
TextLogSettings text_log_settings(const internal::Config& config) {
    TextLogSettings settings;
    settings.file = config.log_file;
    settings.min_level =
        parse_text_log_level(config.log_level).value_or(
            TextLogLevel::kInfo);  // the parser already validated it
    settings.max_file_bytes = config.log_max_file_bytes;
    const std::uint64_t clamped = std::clamp<std::uint64_t>(
        config.log_max_files, 1,
        static_cast<std::uint64_t>(std::numeric_limits<int>::max()));
    settings.max_files = static_cast<int>(clamped);
    settings.mirror_stderr = config.log_stderr;
    return settings;
}

// Initializes a fresh DB file (the create path): both meta copies
// first — generation 0 in copy A, generation 1 in copy B, so the
// file is born with the A/B protocol already in force — then the
// empty root leaf at the first tree page. Returns the meta state
// the caller opens with (generation 1, held by copy B). The caller
// syncs; nothing here is durable until it does.
std::expected<MetaPage, ErrorState> write_fresh_database(
    File& db_file, std::uint64_t next_tx_id, std::uint64_t segment_size) {
    MetaPage meta;
    meta.root_page_id = kFirstTreePageId;
    meta.page_count = kFirstTreePageId + 1;  // two meta copies + root
    meta.next_tx_id = next_tx_id;
    meta.log_segment_size = segment_size;
    meta.created_with_version = kCreatedWithVersion;

    PageImage meta_image;
    meta.generation = 0;
    encode_meta_page(meta, meta_image);
    auto a_written =
        db_file.write_at(kMetaCopyAPageId * kPageSize, meta_image);
    if (!a_written) return std::unexpected(a_written.error());
    meta.generation = 1;
    encode_meta_page(meta, meta_image);
    auto b_written =
        db_file.write_at(kMetaCopyBPageId * kPageSize, meta_image);
    if (!b_written) return std::unexpected(b_written.error());

    PageImage root_image;
    TreePage::init(root_image, PageType::kLeaf, /*level=*/0,
                   KeyDescriptor{});
    TreePage(root_image).seal_checksum();
    auto root_written =
        db_file.write_at(kFirstTreePageId * kPageSize, root_image);
    if (!root_written) return std::unexpected(root_written.error());
    return meta;
}

template <typename T, typename U>
std::expected<T, ErrorState> fail_like(const std::expected<U, ErrorState>& r) {
    return std::unexpected(r.error());
}

}  // namespace

DbInner::DbInner(DiskManager&& disk_manager, std::size_t frame_count,
                 MetaPage meta, MetaCopy meta_copy, std::string path,
                 std::uint64_t segment_size, Lsn log_start,
                 std::uint64_t tx_id_seed,
                 internal::LoadedConfig loaded_config)
    : disk(std::move(disk_manager)),
      log(path, segment_size, log_start),
      pool(disk, frame_count,
           // The WAL rule (04 section 5): before a dirty page is
           // written back, the WAL must be durable through the end
           // of the record the page's stamp names. Page stamps are
           // record START LSNs (03 section 3.2), so flushing to the
           // page's stamp alone would stop one record short; the
           // hook therefore flushes through the current append
           // point, which covers the stamping record (and anything
           // appended since — group-commit style, always safe).
           // The lambda only runs on write-back, after construction
           // has completed and `log` exists.
           [this](Lsn) { return log.flush_up_to(log.next_lsn()); }),
      path_(std::move(path)),
      config_(loaded_config.config),
      config_source_(std::move(loaded_config.source)),
      text_log_(text_log_settings(loaded_config.config)),
      memory_budget_(loaded_config.config.memory_transaction_limit_bytes),
      meta_(meta),
      meta_copy_(meta_copy),
      root_id_(meta.root_page_id),
      next_tx_id_(tx_id_seed) {
    // The checkpoint interval is measured from the open (00
    // section 4.4's trigger is a steady-state cadence, and a
    // database that was just recovered has a fresh checkpoint
    // from recovery itself).
    last_checkpoint_ms_.store(
        std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now().time_since_epoch())
            .count());

    // Lock manager wiring (design-mvcc/02): the per-request wait
    // budget from the configuration; the victim-selection work
    // input (02 section 5.1, criterion 1) read from this
    // instance's live-transaction registry — the transaction's
    // own count of the Update WAL records it has appended,
    // maintained at the append site in tx.cpp (the write set
    // counts operations, not records, and would overstate it);
    // and the text-log sink for deadlock and timeout events
    // (00 section 5). All three are set before any transaction
    // can begin, as the lock manager's setters require.
    locks.set_lock_wait_timeout_ms(config_.tx_lock_wait_timeout_ms);
    locks.set_update_count_fn([this](TxId id) -> std::uint64_t {
        std::lock_guard<std::mutex> lock(registry_mutex_);
        for (TxState* state : registry_) {
            if (state->id == id) {
                return state->update_record_count.load(
                    std::memory_order_relaxed);
            }
        }
        return 0;
    });
    locks.set_event_fn([this](std::string_view message) {
        text_log_.warn("lock", message);
    });
}

DbInner::~DbInner() {
    // Best-effort attempt at the internal close protocol; a
    // destructor cannot report errors, so the result is
    // discarded (07 section 1). close() is idempotent, so this
    // is unconditional: after a successful shutdown(),
    // close_attempted_ is already set and this is a no-op;
    // after a failed shutdown — or none — the flush-and-release
    // half of termination is still owed, and only close()
    // performs it.
    auto result = close();
    (void)result;
}

std::expected<Lsn, ErrorState> DbInner::append_log_record(LogRecord& record) {
    std::lock_guard<std::mutex> lock(att_mutex_);
    return append_log_record_locked(record);
}

std::expected<Lsn, ErrorState> DbInner::append_log_record_locked(
    LogRecord& record) {
    const std::vector<std::byte> encoded = encode_log_record(record);
    auto appended = log.append(encoded);
    if (appended) note_att_locked(record, appended.value());
    return appended;
}

void DbInner::note_att_locked(const LogRecord& record, Lsn lsn) {
    if (record.tx_id == 0) return;  // system record: no ATT entry
    switch (record.type) {
        case LogRecordType::kEnd:
            att_.erase(record.tx_id);
            return;
        case LogRecordType::kCommit:
        case LogRecordType::kAbort:
        case LogRecordType::kCLR:
        case LogRecordType::kUpdate:
        case LogRecordType::kPageImage:
        case LogRecordType::kPageRewrite: {
            // operator[] creates the entry on the transaction's
            // first record; its first_lsn is that record, by the
            // same rule analysis applies (04 section 4.2).
            AttEntry& entry = att_[record.tx_id];
            if (entry.tx_id == 0) {
                entry.tx_id = record.tx_id;
                entry.first_lsn = lsn;
                entry.status = AttStatus::kRunning;
            }
            entry.last_lsn = lsn;
            if (record.type == LogRecordType::kCommit) {
                entry.status = AttStatus::kCommitting;
            } else if (record.type == LogRecordType::kAbort ||
                       record.type == LogRecordType::kCLR) {
                entry.status = AttStatus::kAborting;
            }
            return;
        }
        case LogRecordType::kBeginCheckpoint:
        case LogRecordType::kEndCheckpoint:
        case LogRecordType::kFsmSnapshot:
            return;  // checkpoint records carry tx 0 regardless
    }
}

std::vector<AttEntry> DbInner::att_snapshot() const {
    std::lock_guard<std::mutex> lock(att_mutex_);
    std::vector<AttEntry> out;
    out.reserve(att_.size());
    for (const auto& [tx_id, entry] : att_) {
        (void)tx_id;
        out.push_back(entry);
    }
    return out;
}

std::expected<Lsn, ErrorState> DbInner::append_end_checkpoint(
    LogRecord& record) {
    std::lock_guard<std::mutex> lock(att_mutex_);
    if (record.dpt.empty()) {
        // The redo point of an empty-DPT checkpoint is the
        // EndCheckpoint's own LSN (03 section 4.2): the record
        // will land exactly at the current append point, and no
        // append can interleave — every append serialises on
        // att_mutex_, held here.
        record.redo_start_lsn = log.next_lsn();
    }
    return append_log_record_locked(record);
}

std::expected<void, ErrorState> DbInner::publish_checkpoint_meta(
    Lsn end_lsn, Lsn redo_start, Lsn log_start_candidate) {
    std::lock_guard<std::mutex> lock(allocator_mutex_);
    meta_.last_checkpoint_lsn = end_lsn;
    meta_.redo_start_lsn = redo_start;
    meta_.log_start_lsn = log_start_candidate;
    meta_.clean_shutdown = false;
    meta_.log_end_at_shutdown = 0;
    return write_meta_locked();
}

std::expected<std::shared_ptr<DbInner>, ErrorState> DbInner::create(
    const std::string& path, const Options& options) {
    auto valid = check_options(options);
    if (!valid) {
        return std::unexpected(valid.error());
    }
    return create(path, options, defaults_loaded(options));
}

std::expected<std::shared_ptr<DbInner>, ErrorState> DbInner::create(
    const std::string& path, const Options& options,
    const internal::LoadedConfig& loaded) {
    (void)options;  // the effective settings all live in `loaded`
    if (loaded.config.frame_count == 0) {
        return std::unexpected(ErrorState{Error::InvalidArgument});
    }
    // The segment size is creation-time configuration (00 section
    // 4.4): it is recorded in the meta page and verified at every
    // later open. It must at least hold a whole-page-image record
    // — the same floor open_existing applies to a meta page's
    // recorded value.
    const std::uint64_t segment_size = loaded.config.wal_segment_size_bytes;
    if (segment_size < 2 * kPageSize) {
        return std::unexpected(ErrorState{Error::InvalidArgument});
    }
    // Spill leftovers of a previous, crashed open at this path
    // are unlinked before anything is created (07 section 8):
    // a fresh database starts its transaction IDs at 1, so a
    // surviving spill file could otherwise collide with this
    // open's first spilling transaction.
    {
        TextLog spill_log(text_log_settings(loaded.config));
        cleanup_spill_files(path, &spill_log);
    }
    auto db_file = File::open(path, O_RDWR | O_CREAT);
    if (!db_file) {
        return std::unexpected(db_file.error());
    }

    auto meta = write_fresh_database(db_file.value(), /*next_tx_id=*/1,
                                     segment_size);
    if (!meta) {
        return std::unexpected(meta.error());
    }
    auto db_synced = db_file.value().sync();
    if (!db_synced) {
        return std::unexpected(db_synced.error());
    }

    DiskManager disk_manager(std::move(db_file).value());
    auto inner = std::make_shared<DbInner>(
        std::move(disk_manager),
        static_cast<std::size_t>(loaded.config.frame_count), meta.value(),
        MetaCopy::kB, path, meta.value().log_segment_size,
        /*log_start=*/0, /*tx_id_seed=*/1, loaded);
    if (const auto sticky = inner->log.sticky_error()) {
        return std::unexpected(*sticky);
    }
    // The initial checkpoint: a created database is born with a
    // completed checkpoint as its restart point (Begin/End records
    // at the head of the log, meta page published with their LSN),
    // which is also what makes the FPI trigger fire for the first
    // modification of every page (03 section 3.1: each page's
    // stamp, 0, is older than the checkpoint end).
    auto checkpoint = inner->take_checkpoint(/*clean_shutdown=*/false);
    if (!checkpoint) {
        return std::unexpected(checkpoint.error());
    }
    // Page-kind bookkeeping (design-mvcc/05 section 2): a created
    // database's root is its only page, a leaf.
    inner->note_page_kind(inner->root_page_id(), PageKind::kTreeLeaf,
                          PageState::kInTree);
    inner->log_open_line();
    return inner;
}

std::expected<std::shared_ptr<DbInner>, ErrorState> DbInner::open_existing(
    const std::string& path, const Options& options) {
    auto valid = check_options(options);
    if (!valid) {
        return std::unexpected(valid.error());
    }
    return open_existing(path, options, defaults_loaded(options));
}

std::expected<std::shared_ptr<DbInner>, ErrorState> DbInner::open_existing(
    const std::string& path, const Options& options,
    const internal::LoadedConfig& loaded) {
    (void)options;  // the effective settings all live in `loaded`
    if (loaded.config.frame_count == 0) {
        return std::unexpected(ErrorState{Error::InvalidArgument});
    }
    // Open-time spill cleanup (07 section 8): before recovery
    // runs — recovery never reads spill files — every leftover
    // spill file of a previous crashed open is unlinked, after
    // its header check; a candidate that fails the check is
    // left alone and noted in the text log.
    {
        TextLog spill_log(text_log_settings(loaded.config));
        cleanup_spill_files(path, &spill_log);
    }
    auto db_file = File::open(path, O_RDWR);
    if (!db_file) {
        return std::unexpected(db_file.error());
    }

    auto db_size = db_file.value().size();
    if (!db_size) {
        return std::unexpected(db_size.error());
    }
    if (db_size.value() < kPageSize || db_size.value() % kPageSize != 0) {
        // File geometry: a page-multiple size is a precondition
        // of the page layer itself, not something recovery
        // adjudicates.
        return std::unexpected(ErrorState{Error::Corrupt});
    }
    const std::uint64_t file_pages = db_size.value() / kPageSize;

    // Load the meta page: read both copies and select the valid
    // one with the higher generation (03 section 6.5, rung 1).
    // One torn copy is an expected, costless case — the other
    // copy serves. A file too small to hold copy B (a version-1
    // file's second page is its root leaf, not a meta copy)
    // simply leaves copy B's image zeroed, which never validates.
    PageImage copy_a_image{};
    auto a_read = db_file.value().read_at(kMetaCopyAPageId * kPageSize,
                                          copy_a_image);
    if (!a_read) {
        return std::unexpected(a_read.error());
    }
    PageImage copy_b_image{};
    if (file_pages >= 2) {
        auto b_read = db_file.value().read_at(kMetaCopyBPageId * kPageSize,
                                              copy_b_image);
        if (!b_read) {
            return std::unexpected(b_read.error());
        }
    }
    const MetaSelection selection =
        select_meta_page(copy_a_image, copy_b_image);

    // The segment geometry comes from the meta page (03 section
    // 6.2: it is creation-time-only, recorded there precisely so
    // an open does not have to trust configuration). With no
    // valid meta copy the ladder below has to guess the geometry
    // to read the segment files with: when a config file was
    // actually supplied or discovered for this open, its
    // wal.segment_size_bytes is the operator's statement of how
    // the database was created and is tried first; only with no
    // file read does the ladder fall back to the compiled-in
    // creation default. (With a valid meta copy the file's value
    // is instead CHECKED against the recorded one, just below.)
    const std::uint64_t segment_size =
        selection.any_valid()
            ? selection.meta.log_segment_size
            : (!loaded.source.empty()
                   ? loaded.config.wal_segment_size_bytes
                   : kLogSegmentSize);
    if (selection.any_valid() && !loaded.source.empty() &&
        loaded.config.wal_segment_size_bytes !=
            selection.meta.log_segment_size) {
        // A configuration file was read for this open and it
        // names a different segment geometry than the database
        // was created with. Honouring it would renumber every
        // LSN (03 section 6.2), and silently ignoring a file the
        // operator supplied would break the config strictness
        // principle (00 section 4.1) — so the open fails. With
        // no file read (the compiled-in defaults), the meta
        // page's recorded value simply wins, as 00 section 4.4
        // prescribes for existing databases.
        return std::unexpected(ErrorState{Error::Corrupt});
    }
    if (segment_size < 2 * kPageSize) {
        // A segment must hold at least one whole-page-image
        // record (03 section 5.2); anything smaller cannot be a
        // geometry this library wrote.
        return std::unexpected(ErrorState{Error::Corrupt});
    }
    auto reader = LogReader::open(path, segment_size);
    if (!reader) {
        return std::unexpected(reader.error());
    }

    MetaPage meta;
    MetaCopy meta_copy = MetaCopy::kB;
    bool ladder = false;
    if (selection.any_valid()) {
        meta = selection.meta;
        meta_copy = selection.newest_copy;
    } else {
        // Both copies invalid — also how a version-1 file
        // presents (03 section 6.1: rejected, not migrated). The
        // ladder of 03 section 6.5: reconstruct the restart state
        // from the last EndCheckpoint in the retained segments;
        // if the log holds none, there is nothing to stand on.
        auto found = find_last_end_checkpoint(reader.value());
        if (!found) {
            return std::unexpected(found.error());
        }
        if (!found.value()) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        const auto& [ckpt_lsn, ckpt] = found.value().value();
        meta.root_page_id = ckpt.root_page_id;
        meta.page_count = ckpt.page_count;
        meta.next_tx_id = 1;  // raised past the log's maximum below
        meta.last_checkpoint_lsn = ckpt_lsn;
        meta.redo_start_lsn = ckpt.redo_start_lsn;
        meta.log_start_lsn = reader.value().first_lsn();
        meta.log_segment_size = segment_size;
        meta.fsm_snapshot_lsn = 0;
        meta.created_with_version = kCreatedWithVersion;
        meta.clean_shutdown = false;
        meta.log_end_at_shutdown = 0;
        meta.generation = 0;
        ladder = true;
    }
    // A crash may have lost the last meta publish: the effective
    // page count is the larger of the meta's and the file's
    // (03 section 6.2 — the fields are conservative in this
    // sense even when the winning copy is one publish stale).
    if (file_pages > meta.page_count) meta.page_count = file_pages;
    if (meta.root_page_id < kFirstTreePageId ||
        meta.root_page_id >= meta.page_count) {
        // Structural inconsistency in a checksum-valid restart
        // state: corruption, not a torn page.
        return std::unexpected(ErrorState{Error::Corrupt});
    }

    // Analysis (04 section 2–3): from the meta page's checkpoint,
    // never a blind rescan of the whole log when a checkpoint
    // exists. Also finds the valid prefix end the log manager
    // resumes appending at.
    auto analysis = analyze_log(reader.value(), meta);
    if (!analysis) {
        return std::unexpected(analysis.error());
    }
    // Transaction IDs must never repeat while their records are
    // retained: seed past both the meta counter and the largest
    // ID the analysis saw (04 section 3).
    const std::uint64_t tx_id_seed =
        std::max(meta.next_tx_id, analysis.value().max_tx_id + 1);

    DiskManager disk_manager(std::move(db_file).value());
    auto inner = std::make_shared<DbInner>(
        std::move(disk_manager),
        static_cast<std::size_t>(loaded.config.frame_count), meta,
        meta_copy, path, segment_size, analysis.value().valid_log_end,
        tx_id_seed, loaded);
    if (const auto sticky = inner->log.sticky_error()) {
        return std::unexpected(*sticky);
    }
    // Recovery's undo writes FPIs against the PREVIOUS
    // checkpoint's end until the recovery-end checkpoint replaces
    // it (03 section 3.1).
    inner->note_checkpoint_end(meta.last_checkpoint_lsn);

    if (!analysis.value().fast_path) {
        auto recovered =
            run_recovery(*inner, reader.value(), analysis.value());
        if (!recovered) {
            return std::unexpected(recovered.error());
        }
        if (ladder) {
            // The ladder promises both meta copies rewritten
            // (03 section 6.5): the recovery-end checkpoint's
            // publish wrote one; this writes the other with the
            // same content.
            auto republished = inner->republish_meta();
            if (!republished) {
                return std::unexpected(republished.error());
            }
        }
    }

    // The root page is the one page every session needs: verify
    // it survived (or was repaired by redo) before handing the
    // database out. A checksum failure here is a torn page no
    // PageImage covers — Error::Corrupt (03 section 3.2). On the
    // fast path this single read is the only page the open
    // touches.
    auto root = inner->pool.fetch(meta.root_page_id, LatchMode::kRead);
    if (!root) {
        return std::unexpected(root.error());
    }
    inner->log_open_line();
    return inner;
}

std::expected<void, ErrorState> DbInner::take_checkpoint(bool clean_shutdown) {
    // The sharp form is the checkpoint protocol's degenerate
    // case (wal/checkpoint.cpp): the component flushes every
    // dirty page and syncs the DB file first, so its snapshots —
    // empty ATT (no active transaction, by precondition), empty
    // DPT (nothing dirty), redo start = the EndCheckpoint's own
    // LSN — describe the state at the Begin record truthfully.
    std::lock_guard<std::mutex> serialize(checkpoint_mutex_);
    auto outcome = jomodb::run_checkpoint(*this, CheckpointMode::kSharp, "sharp");
    if (!outcome) return std::unexpected(outcome.error());
    last_checkpoint_ms_.store(
        std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now().time_since_epoch())
            .count());
    if (clean_shutdown) {
        // The second publish of 03 section 6.3: the flag and the
        // log end it certifies, written only after the checkpoint
        // above is durable.
        std::lock_guard<std::mutex> lock(allocator_mutex_);
        meta_.clean_shutdown = true;
        meta_.log_end_at_shutdown = log.next_lsn();
        auto written = write_meta_locked();
        if (!written) return written;
    }
    return {};
}

std::expected<CheckpointOutcome, ErrorState> DbInner::run_checkpoint() {
    std::lock_guard<std::mutex> serialize(checkpoint_mutex_);
    auto outcome =
        jomodb::run_checkpoint(*this, CheckpointMode::kFuzzy, "manual");
    if (outcome) {
        last_checkpoint_ms_.store(
            std::chrono::duration_cast<std::chrono::milliseconds>(
                std::chrono::steady_clock::now().time_since_epoch())
                .count());
    }
    return outcome;
}

void DbInner::maybe_checkpoint() {
    // Never on a closing or closed database (shutdown runs its
    // own final checkpoint), and never recursively: the caller
    // is a commit/rollback path, and the checkpoint itself never
    // commits, but the try-lock also keeps a committer from
    // queueing behind a checkpoint another thread is running.
    if (is_closing() || is_closed()) return;
    const internal::Config& cfg = config_;
    const bool interval_set = cfg.checkpoint_interval_seconds > 0;
    const bool threshold_set = cfg.checkpoint_wal_threshold_bytes > 0;
    if (!interval_set && !threshold_set) return;
    const auto now_ms =
        std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now().time_since_epoch())
            .count();
    const bool interval_due =
        interval_set &&
        now_ms - last_checkpoint_ms_.load() >=
            static_cast<std::int64_t>(cfg.checkpoint_interval_seconds) *
                1000;
    const bool threshold_due =
        threshold_set &&
        log.next_lsn() - last_checkpoint_end_lsn() >=
            cfg.checkpoint_wal_threshold_bytes;
    if (!interval_due && !threshold_due) return;
    std::unique_lock<std::mutex> serialize(checkpoint_mutex_,
                                           std::try_to_lock);
    if (!serialize.owns_lock()) return;  // one is already running
    // Re-check BOTH arms under the lock: the checkpoint that was
    // running (or one that finished since the check above, via
    // any entry point) may have made this one unnecessary. The
    // interval arm reads the clock and last_checkpoint_ms_
    // afresh here, exactly as the threshold arm re-reads the
    // log position: a checkpoint that completed a moment ago
    // must suppress an immediate redundant interval checkpoint,
    // not merely one that was still running.
    const auto locked_now_ms =
        std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now().time_since_epoch())
            .count();
    const bool interval_due_now =
        interval_set &&
        locked_now_ms - last_checkpoint_ms_.load() >=
            static_cast<std::int64_t>(cfg.checkpoint_interval_seconds) *
                1000;
    const bool threshold_due_now =
        threshold_set &&
        log.next_lsn() - last_checkpoint_end_lsn() >=
            cfg.checkpoint_wal_threshold_bytes;
    if (!interval_due_now && !threshold_due_now) return;
    auto outcome = jomodb::run_checkpoint(
        *this, CheckpointMode::kFuzzy,
        interval_due_now ? "interval" : "wal_threshold");
    // The attempt resets the interval clock either way: a
    // checkpoint that keeps failing must not be retried by every
    // commit (backoff policy proper is the scheduler's, 00
    // section 6.3); the WAL threshold re-arms only on success,
    // through note_checkpoint_end.
    last_checkpoint_ms_.store(locked_now_ms);
    if (!outcome) {
        // Swallowed by design (see the header): the commit that
        // noticed the trigger already succeeded. The component
        // logged the failure at ERROR; this WARN marks that the
        // opportunistic path is the one that hit it.
        text_log_.warn("checkpoint",
                       "opportunistic checkpoint failed; will retry "
                       "on a later trigger");
    }
}

void DbInner::log_open_line() {
    text_log_.info("db",
                   "opened " + path_ + " (config=" +
                       (config_source_.empty() ? std::string("defaults")
                                               : config_source_) +
                       ") format_version=" +
                       std::to_string(kFormatVersion));
}

std::expected<void, ErrorState> DbInner::republish_meta() {
    std::lock_guard<std::mutex> lock(allocator_mutex_);
    return write_meta_locked();
}

std::expected<void, ErrorState> DbInner::write_meta_locked() {
    // Keep the persisted counter fresh from the live one, so a
    // reopen resumes past every ID handed out so far (the log
    // scan at open is the other, dominant term of the seed).
    meta_.next_tx_id = next_tx_id_.load();
    // Publish to the copy that does not hold the current newest
    // content, with the next generation, and fsync before
    // returning: a crash can tear at most this publish, and the
    // copy it overwrote was already superseded (03 section 6.1).
    const MetaCopy target = other_meta_copy(meta_copy_);
    const std::uint64_t saved_generation = meta_.generation;
    meta_.generation = saved_generation + 1;
    PageImage image;
    encode_meta_page(meta_, image);
    auto written = disk.write_page(meta_copy_page_id(target), image);
    if (!written) {
        meta_.generation = saved_generation;  // the publish did not happen
        return written;
    }
    auto synced = disk.sync_db();
    if (!synced) {
        // The bytes may or may not be durable; either way the
        // on-disk copy is a complete, checksummed generation, so
        // leaving the in-memory state at the previous generation
        // is safe — a reopen would accept the new copy as a valid
        // (merely unacknowledged) publish, and the next publish
        // here retries the same target with the same generation.
        meta_.generation = saved_generation;
        return synced;
    }
    meta_copy_ = target;
    return {};
}

MetaPage DbInner::meta_snapshot() const {
    std::lock_guard<std::mutex> lock(allocator_mutex_);
    MetaPage snapshot = meta_;
    snapshot.next_tx_id = next_tx_id_.load();
    return snapshot;
}

bool DbInner::try_register_tx(TxState* state) {
    std::lock_guard<std::mutex> lock(registry_mutex_);
    // Re-checked under the mutex: shutdown() stores closing_
    // before it snapshots the registry under this same mutex, so
    // a registration either lands in that snapshot (and is
    // aborted with the rest) or observes the closing state and
    // fails. No third outcome is possible.
    if (closing_.load() || closed_.load()) return false;
    registry_.insert(state);
    return true;
}

void DbInner::unregister_tx(TxState* state) {
    std::lock_guard<std::mutex> lock(registry_mutex_);
    registry_.erase(state);
}

std::size_t DbInner::active_tx_count() {
    std::lock_guard<std::mutex> lock(registry_mutex_);
    std::size_t count = 0;
    for (const TxState* state : registry_) {
        if (state->phase == TxState::Phase::kActive) ++count;
    }
    return count;
}

std::uint64_t DbInner::begin_snapshot(TxId tx) {
    std::lock_guard<std::mutex> lock(status_mutex_);
    status_table_[tx] = StatusEntry{TxStatus::Kind::kActive, 0};
    return commit_seq_;
}

std::uint64_t DbInner::publish_committed(TxId tx) {
    std::lock_guard<std::mutex> lock(status_mutex_);
    const std::uint64_t csn = ++commit_seq_;
    status_table_[tx] = StatusEntry{TxStatus::Kind::kCommitted, csn};
    return csn;
}

void DbInner::publish_aborted(TxId tx) {
    std::lock_guard<std::mutex> lock(status_mutex_);
    status_table_[tx] = StatusEntry{TxStatus::Kind::kAborted, 0};
}

void DbInner::retire_tx_status(TxId tx) {
    std::lock_guard<std::mutex> lock(status_mutex_);
    status_table_.erase(tx);
}

TxStatus DbInner::status_of(TxId tx) const {
    std::lock_guard<std::mutex> lock(status_mutex_);
    const auto it = status_table_.find(tx);
    if (it == status_table_.end()) return TxStatus{};
    return TxStatus{it->second.kind, it->second.commit_sequence};
}

std::uint64_t DbInner::commit_sequence() const {
    std::lock_guard<std::mutex> lock(status_mutex_);
    return commit_seq_;
}

std::uint64_t DbInner::oldest_active_snapshot() const {
    std::optional<std::uint64_t> oldest;
    {
        std::lock_guard<std::mutex> lock(registry_mutex_);
        for (const TxState* state : registry_) {
            if (state->phase != TxState::Phase::kActive) continue;
            if (!oldest || state->snapshot < *oldest) {
                oldest = state->snapshot;
            }
        }
    }
    if (oldest) return *oldest;
    return commit_sequence();
}

void DbInner::force_rollback_all() {
    std::vector<TxState*> snapshot;
    {
        std::lock_guard<std::mutex> lock(registry_mutex_);
        snapshot.assign(registry_.begin(), registry_.end());
    }
    for (TxState* state : snapshot) {
        if (state->phase == TxState::Phase::kActive) {
            // Best-effort, like ~Tx: close proceeds regardless, and
            // recovery finishes any incomplete undo (06 section 4).
            auto aborted = abort_transaction(*state);
            (void)aborted;
        }
    }
}

std::expected<PageId, ErrorState> DbInner::allocate_page() {
    if (closed_.load()) return std::unexpected(ErrorState{Error::DbClosed});
    std::lock_guard<std::mutex> lock(allocator_mutex_);
    // Re-check under the mutex: close() may have run between the
    // fast-path check above and taking the allocator lock, and
    // allocating into a closing database must not slip through.
    if (closed_.load()) return std::unexpected(ErrorState{Error::DbClosed});
    const PageId id = meta_.page_count;
    meta_.page_count += 1;
    auto written = write_meta_locked();
    if (!written) {
        meta_.page_count -= 1;  // the allocation did not happen
        return std::unexpected(written.error());
    }
    return id;
}

std::expected<PageId, ErrorState> DbInner::allocate_pages(
    std::size_t count) {
    if (closed_.load()) return std::unexpected(ErrorState{Error::DbClosed});
    std::lock_guard<std::mutex> lock(allocator_mutex_);
    if (closed_.load()) return std::unexpected(ErrorState{Error::DbClosed});
    const PageId first = meta_.page_count;
    meta_.page_count += count;
    auto written = write_meta_locked();
    if (!written) {
        meta_.page_count = first;  // the allocation did not happen
        return std::unexpected(written.error());
    }
    return first;
}

void DbInner::note_page_kind(PageId id, PageKind kind, PageState state) {
    std::lock_guard<std::mutex> lock(page_kinds_mutex_);
    page_kinds_[id] = PageKindEntry{kind, state};
}

void DbInner::mark_page_free(PageId id) {
    std::lock_guard<std::mutex> lock(page_kinds_mutex_);
    auto [it, inserted] = page_kinds_.try_emplace(id);
    // An unrecorded page being freed is an overflow page (chain
    // freeing is the only caller); the recorded kind of a known
    // page is preserved either way. Freeing is idempotent
    // (design-mvcc/06 section 5.3): a Free page stays Free.
    if (inserted) it->second.kind = PageKind::kOverflow;
    it->second.state = PageState::kFree;
}

std::optional<DbInner::PageKindEntry> DbInner::page_kind(PageId id) const {
    std::lock_guard<std::mutex> lock(page_kinds_mutex_);
    const auto it = page_kinds_.find(id);
    if (it == page_kinds_.end()) return std::nullopt;
    return it->second;
}

PageId DbInner::root_page_id() const {
    std::shared_lock<std::shared_mutex> lock(root_latch_);
    return root_id_;
}

std::expected<bool, ErrorState> DbInner::swap_root_page_id(PageId expected, PageId new_root) {
    std::unique_lock<std::shared_mutex> lock(root_latch_);
    if (root_id_ != expected) return false;
    {
        // Persist the new root in the meta page (a direct positioned
        // write, like the allocator's). Lock order is root latch ->
        // allocator mutex; no path takes them in the reverse order.
        std::lock_guard<std::mutex> alloc_lock(allocator_mutex_);
        meta_.root_page_id = new_root;
        auto written = write_meta_locked();
        if (!written) {
            meta_.root_page_id = expected;  // the swap did not happen
            return std::unexpected(written.error());
        }
    }
    root_id_ = new_root;
    return true;
}

std::uint64_t DbInner::page_count() const {
    std::lock_guard<std::mutex> lock(allocator_mutex_);
    return meta_.page_count;
}

// The internal close protocol (07 section 1): no longer part
// of the public API since D17 — Db::shutdown is the only public
// termination — but still the destructor's fallback and the
// open paths' cleanup.
std::expected<void, ErrorState> DbInner::close() {
    std::lock_guard<std::mutex> lock(close_mutex_);
    if (close_attempted_) return {};
    close_attempted_ = true;

    // Enter the closing state first, so no new transaction can
    // begin while the roll-back below runs (the tree stays usable
    // for the undo until closed_ is set).
    closing_.store(true);
    // Wake any transaction blocked in a lock wait before the
    // roll-back (02 section 5.3 names Db::shutdown, but this
    // internal close — the destructor's fallback — has the same
    // hazard: the roll-back must not wait behind a lock request
    // that may never be granted). The drain then waits until
    // the woken waiters have actually left the lock manager.
    locks.interrupt_all_waits();
    locks.wait_for_waits_to_drain();
    // Force-roll-back first, while the tree and the WAL are still
    // usable (07 section 1); only then is the Db marked closed.
    force_rollback_all();
    closed_.store(true);

    std::expected<void, ErrorState> first_error = {};
    auto flushed = pool.flush_all();
    if (!flushed && first_error) first_error = flushed;
    auto synced = disk.sync_db();
    if (!synced && first_error) first_error = synced;
    // Flush and sync the WAL through the log manager: everything
    // appended up to next_lsn becomes durable.
    auto wal_flushed = log.flush_up_to(log.next_lsn());
    if (!wal_flushed && first_error) first_error = wal_flushed;
    disk.close_files();
    log.close();
    return first_error;
}

std::expected<void, ErrorState> DbInner::shutdown() {
    std::lock_guard<std::mutex> lock(close_mutex_);
    if (shutdown_done_) return {};
    if (close_attempted_) {
        // The internal close() already ran its protocol and
        // closed the files (reachable only from the destructor
        // or an open-path cleanup racing this call — the public
        // API has no close since D17): the verified protocol
        // below — and in particular its checkpoint — can no
        // longer be performed.
        return std::unexpected(ErrorState{Error::DbClosed});
    }

    // Step 1a: enter the closing state FIRST, before any abort.
    // From here on Db::begin fails with Error::DbClosed (and
    // try_register_tx closes the registration race) and every Tx
    // operation answers DbClosed through check_usable. The tree
    // layer is deliberately NOT sealed yet — it refuses raw
    // operations only once closed_ is set, and the aborts below
    // still need it for their undo (the same reason close()
    // rolls back before marking closed). closed_ is set right
    // after the verification in step 1c.
    closing_.store(true);

    // Step 1a': wake every transaction blocked in a lock wait
    // (02 section 5.3) before the abort pass: those waiters
    // unwind through their own abort path with
    // LockResult::kInterrupted — their blocked operations answer
    // DbClosed — instead of sleeping out their wait budgets
    // while the abort pass waits behind them. The drain then
    // waits until the woken waiters have actually left the lock
    // manager, so the abort pass finds none still inside it.
    locks.interrupt_all_waits();
    locks.wait_for_waits_to_drain();

    std::expected<void, ErrorState> first_error = {};

    // Step 1b: abort every still-active transaction, with the
    // same procedure close()'s force-roll-back uses (Abort
    // record, write-set undo with CLRs, End record, lock
    // release — tx.cpp). Unlike force_rollback_all, errors are
    // collected: a transaction is finished regardless of them
    // (recovery completes any partial undo), but shutdown
    // reports the first one rather than claiming a clean stop.
    // On a poisoned Db the aborts' WAL appends are exactly what
    // fails; the checkpoint below is still owed its honest
    // attempt.
    {
        std::vector<TxState*> snapshot;
        {
            std::lock_guard<std::mutex> registry_lock(registry_mutex_);
            snapshot.assign(registry_.begin(), registry_.end());
        }
        for (TxState* state : snapshot) {
            if (state->phase == TxState::Phase::kActive) {
                auto aborted = abort_transaction(*state);
                if (!aborted && first_error) first_error = aborted;
            }
        }
    }

    // Step 1c: confirm the active count is zero — verified, not
    // inferred from step 1b. Unreachable by construction
    // (registrations are refused once the closing state is set,
    // and abort_transaction marks every state it touches
    // kAborted); if it ever fired, flushing on a false premise
    // would be worse than refusing.
    const std::size_t remaining = active_tx_count();
    assert(remaining == 0);
    if (remaining != 0) {
        return std::unexpected(ErrorState{Error::Corrupt});
    }
    // Spill files (07 section 8): every live transaction has
    // been rolled back above, and each rollback unlinks its own
    // spill file — so a spill file still present now is a bug,
    // not a state. Log it at ERROR and unlink defensively
    // rather than failing the shutdown.
    if (any_spill_file_present(path_)) {
        text_log_.error(
            "db", "spill file remained after the shutdown abort "
                  "pass; unlinking defensively");
        cleanup_spill_files(path_, &text_log_);
    }
    // The abort pass is done and verified: seal the tree layer
    // before the checkpoint, as close() does after its roll-back.
    closed_.store(true);

    // Step 2: the shutdown checkpoint (take_checkpoint with the
    // clean-shutdown flag): flush + sync first, then the
    // Begin/EndCheckpoint records, then the meta publish and the
    // clean-shutdown certificate publish (03 sections 4 and
    // 6.3). A failed flush means no certificate is appended or
    // published — a missing certificate is always safe (the next
    // open simply runs full recovery), while a false one would
    // not be.
    auto checkpoint = take_checkpoint(/*clean_shutdown=*/true);
    if (!checkpoint && first_error) first_error = checkpoint;

    if (!first_error) return first_error;

    // The text log's shutdown line (00 section 5.3), written
    // while the logger is certainly still usable.
    text_log_.info("db", "shutdown complete");

    // Step 3: the protocol is complete and its certificate is
    // durable — release the files, exactly as the internal
    // close() would. This is what makes shutdown() the only
    // public termination operation (D17): a successful shutdown
    // leaves nothing open. close_attempted_ is set so the
    // destructor's internal close() becomes a no-op — it must
    // never flush to already-closed files. A FAILED shutdown
    // does not reach this step: it returns above with the files
    // still open, so it may be retried, exactly as before.
    disk.close_files();
    log.close();
    close_attempted_ = true;
    shutdown_done_ = true;
    return {};
}

}  // namespace jomodb
