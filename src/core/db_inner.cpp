#include "core/db_inner.hpp"

#include <algorithm>
#include <chrono>
#include <limits>
#include <map>
#include <set>
#include <utility>
#include <vector>

#include <fcntl.h>

#include "recovery/recovery.hpp"
#include "scheduler/vacuum.hpp"
#include "tree/overflow_chain.hpp"
#include "storage/meta_page.hpp"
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

// The translations between the page-kind bookkeeping vocabulary
// (DbInner::PageKind / PageState, kept for its existing callers)
// and the FSM's own enums (storage/free_space_map.hpp), which
// the bookkeeping is now backed by. The FSM's finer states fold
// back as the header's comment describes: Empty and Quarantined
// read as kInTree, and a kNone kind — a page the FSM knows
// nothing about — reads as the bookkeeping's own default,
// kOverflow.
FsmKind to_fsm_kind(DbInner::PageKind kind) {
    switch (kind) {
        case DbInner::PageKind::kTreeLeaf: return FsmKind::kTreeLeaf;
        case DbInner::PageKind::kTreeInternal:
            return FsmKind::kTreeInternal;
        case DbInner::PageKind::kOverflow: return FsmKind::kOverflow;
    }
    return FsmKind::kNone;
}

FsmState to_fsm_state(DbInner::PageState state) {
    switch (state) {
        case DbInner::PageState::kInTree: return FsmState::kInTree;
        case DbInner::PageState::kInUse: return FsmState::kInUse;
        case DbInner::PageState::kFree: return FsmState::kFree;
    }
    return FsmState::kNone;
}

DbInner::PageKind to_page_kind(FsmKind kind) {
    switch (kind) {
        case FsmKind::kTreeLeaf: return DbInner::PageKind::kTreeLeaf;
        case FsmKind::kTreeInternal:
            return DbInner::PageKind::kTreeInternal;
        case FsmKind::kOverflow:
        case FsmKind::kNone: return DbInner::PageKind::kOverflow;
    }
    return DbInner::PageKind::kOverflow;
}

DbInner::PageState to_page_state(FsmState state) {
    switch (state) {
        case FsmState::kInTree:
        case FsmState::kEmpty:
        case FsmState::kQuarantined:
        case FsmState::kNone: return DbInner::PageState::kInTree;
        case FsmState::kInUse: return DbInner::PageState::kInUse;
        case FsmState::kFree: return DbInner::PageState::kFree;
    }
    return DbInner::PageState::kInTree;
}

// The transaction-status resolver the FSM's entry computation
// runs against: DbInner's status table, restated in the FSM's
// own terms (01 section 4.3 — an ID with no entry resolves
// kUnknown, committed at sequence 0).
FsmStatusResolver fsm_resolver_for(const DbInner& inner) {
    return [&inner](TxId tx) {
        const TxStatus status = inner.status_of(tx);
        FsmTxResolution resolution;
        switch (status.kind) {
            case TxStatus::Kind::kActive:
                resolution.outcome = FsmTxResolution::Outcome::kActive;
                break;
            case TxStatus::Kind::kCommitted:
                resolution.outcome =
                    FsmTxResolution::Outcome::kCommitted;
                resolution.commit_sequence = status.commit_sequence;
                break;
            case TxStatus::Kind::kAborted:
                resolution.outcome = FsmTxResolution::Outcome::kAborted;
                break;
            case TxStatus::Kind::kUnknown:
                resolution.outcome = FsmTxResolution::Outcome::kUnknown;
                break;
        }
        return resolution;
    };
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
      scheduler_(
          text_log_,
          std::chrono::seconds(
              loaded_config.config.scheduler_backoff_max_seconds)),
      checkpoint_wal_base_(log_start),
      meta_(meta),
      meta_copy_(meta_copy),
      root_id_(meta.root_page_id),
      next_tx_id_(tx_id_seed) {
    // The FSM starts as one blank entry per page of the file;
    // open_existing installs the loaded snapshot and then the
    // reachability correction over it, and create() registers
    // its root before the initial checkpoint snapshots the map.
    fsm_.reset(meta.page_count);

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
        text_log_.warn("deadlock", message);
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
    // The scheduler's workload notification (00 section 6.2):
    // every append funnels through here, so this is the single
    // integer compare the design assigns to the append path.
    // The scheduler is woken only when the appended volume
    // since the last completed checkpoint crosses the
    // configured threshold — and only once per crossing: the
    // watermark suppresses re-notification until a checkpoint
    // completes (advancing the base) and a fresh threshold's
    // worth has accumulated past it. The scheduler re-evaluates
    // the predicate itself at the wakeup; this is only the
    // wakeup, so a surplus or a missed edge costs latency, not
    // correctness.
    const std::uint64_t threshold =
        config_.checkpoint_wal_threshold_bytes;
    if (appended && threshold > 0) {
        const Lsn end = appended.value() + encoded.size();
        if (end > wal_notified_lsn_ &&
            end - checkpoint_wal_base_.load() >= threshold &&
            wal_appended_since_checkpoint() >= threshold) {
            wal_notified_lsn_ = end;
            scheduler_.notify();
        }
    }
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
    Lsn end_lsn, Lsn redo_start, Lsn log_start_candidate,
    Lsn fsm_snapshot_lsn) {
    std::lock_guard<std::mutex> lock(allocator_mutex_);
    meta_.last_checkpoint_lsn = end_lsn;
    meta_.redo_start_lsn = redo_start;
    meta_.log_start_lsn = log_start_candidate;
    meta_.fsm_snapshot_lsn = fsm_snapshot_lsn;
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
    // The root's FSM entry is registered BEFORE the initial
    // checkpoint, so the checkpoint's FsmSnapshot already
    // carries it (design-mvcc/05 section 7): a created
    // database's root is its only page, an empty leaf, and the
    // entry is computed from its image like any other.
    {
        auto root = inner->pool.fetch(inner->root_page_id(),
                                      LatchMode::kRead);
        if (!root) {
            return std::unexpected(root.error());
        }
        PageImage image;
        const auto bytes = root.value().bytes();
        std::copy(bytes.begin(), bytes.end(), image.begin());
        inner->note_tree_page(inner->root_page_id(), image);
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
    inner->log_open_line();
    // The scheduler starts last (00 section 6.1): its tasks
    // assume a fully open database.
    inner->start_scheduler();
    // The real vacuum task replaces the placeholder
    // registration start_scheduler() installed (05 section 6).
    register_vacuum_task(*inner);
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

    // The FSM snapshot the meta page names (05 section 7), read
    // now, while the reader is at hand: the chunk set at
    // meta.fsm_snapshot_lsn, validated against the completeness
    // rule of 03 section 2.6 by the loader. Any shortfall leaves
    // `fsm_snapshot` empty — the open-time correction below then
    // runs as the pure rebuild, and no harm is done beyond the
    // walk's cost. (The ladder path zeroed the field above, so a
    // reconstructed meta page never names a snapshot.)
    std::optional<std::vector<FsmEntry>> fsm_snapshot;
    if (meta.fsm_snapshot_lsn != 0) {
        fsm_snapshot = load_fsm_snapshot(reader.value(),
                                         meta.fsm_snapshot_lsn,
                                         meta.page_count);
    }

    // Analysis (04 sections 4.1 and 8): the EndCheckpoint the
    // meta page names is verified by a direct positioned read
    // at its LSN; on the clean-shutdown fast path that record
    // and the stream size are all that is read, and otherwise
    // the seeded scan runs from that checkpoint's begin LSN to
    // the torn tail, which is also where the valid log end
    // comes from — the retained log before the begin LSN is
    // never walked. Only a database with no usable checkpoint
    // is scanned from the retained log's start. Analysis also
    // finds the valid prefix end the log manager resumes
    // appending at.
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

    // The loaded FSM snapshot goes in BEFORE recovery runs, so
    // recovery's own registrations (its sink's page publications,
    // its loser-chain frees) land in the map the correction pass
    // below then rebuilds over.
    if (fsm_snapshot) {
        inner->fsm().install(std::move(fsm_snapshot).value());
    }

    RecoveryResult recovery_counts;
    if (!analysis.value().fast_path) {
        auto recovered =
            run_recovery(*inner, reader.value(), analysis.value());
        if (!recovered) {
            return std::unexpected(recovered.error());
        }
        recovery_counts = recovered.value();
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
    // The recovery summary of 00 section 5.3: one line per open,
    // on the fast path too (its counts are zero and analysis
    // covered no log bytes — the directly read checkpoint
    // record of 04 section 8 is the whole of its work).
    {
        const LogAnalysis& a = analysis.value();
        const std::uint64_t analysis_bytes =
            a.fast_path ? 0 : a.valid_log_end - a.scan_start_lsn;
        inner->text_log().info(
            "recovery",
            "recovered restart_lsn=" + std::to_string(a.redo_start_lsn) +
                " analysis_bytes=" + std::to_string(analysis_bytes) +
                " redo_count=" + std::to_string(recovery_counts.redo_count) +
                " undo_count=" + std::to_string(recovery_counts.undo_count));
    }

    // The open-time FSM correction (05 section 7): rebuild the
    // entry array by reachability from the root, over whatever
    // the snapshot load installed. It runs on the fast path too
    // — there it is the only validation the map gets before
    // allocation starts trusting its Free entries.
    auto fsm_corrected = inner->rebuild_fsm(fsm_snapshot.has_value());
    if (!fsm_corrected) {
        return std::unexpected(fsm_corrected.error());
    }
    // Quarantined pages the loaded state carried over the
    // restart rejoin the epoch machinery with release point 0
    // (see seed_quarantine_from_fsm in db_inner.hpp).
    inner->seed_quarantine_from_fsm();

    // The root page is the one page every session needs: verify
    // it survived (or was repaired by redo) before handing the
    // database out. A checksum failure here is a torn page no
    // PageImage covers — Error::Corrupt (03 section 3.2).
    auto root = inner->pool.fetch(meta.root_page_id, LatchMode::kRead);
    if (!root) {
        return std::unexpected(root.error());
    }
    inner->log_open_line();
    // The scheduler starts last (00 section 6.1): its tasks
    // assume a fully open, recovered database.
    inner->start_scheduler();
    // The real vacuum task replaces the placeholder
    // registration start_scheduler() installed (05 section 6).
    register_vacuum_task(*inner);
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
    // The workload counter of 00 section 6.2 restarts at every
    // completed checkpoint, this one included.
    checkpoint_wal_base_.store(log.next_lsn());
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
    return run_checkpoint("manual");
}

std::expected<CheckpointOutcome, ErrorState> DbInner::run_checkpoint(
    std::string_view trigger) {
    std::lock_guard<std::mutex> serialize(checkpoint_mutex_);
    auto outcome =
        jomodb::run_checkpoint(*this, CheckpointMode::kFuzzy, trigger);
    if (outcome && !outcome.value().abandoned) {
        // The workload counter of 00 section 6.2 restarts at
        // every completed checkpoint, this one included. An
        // abandoned run (00 section 6.4) completed nothing, so
        // the counter — and the WAL bytes it measures — carries
        // over to the next completed checkpoint.
        checkpoint_wal_base_.store(log.next_lsn());
    }
    return outcome;
}

void DbInner::start_scheduler() {
    const internal::Config& cfg = config_;

    // The poison predicate of 00 section 6.3: once the log
    // manager's sticky I/O error is latched, WAL-dependent
    // tasks cannot succeed and the scheduler suspends them.
    scheduler_.set_wal_poison_check(
        [this] { return log.sticky_error().has_value(); });

    // The checkpoint task (00 sections 6.1 and 6.2): two
    // triggers — the time interval, and the workload predicate
    // over the bytes appended since the last completed
    // checkpoint. The workload arm is registered only when its
    // threshold is enabled; the append path's metered
    // notification (append_log_record_locked) is what wakes
    // the scheduler promptly when the predicate turns true.
    TaskSpec checkpoint;
    checkpoint.name = "checkpoint";
    checkpoint.interval =
        std::chrono::seconds(cfg.checkpoint_interval_seconds);
    checkpoint.priority = 1;  // after vacuum (00 section 6.1)
    checkpoint.wal_dependent = true;
    if (cfg.checkpoint_wal_threshold_bytes > 0) {
        checkpoint.workload_due = [this] {
            return wal_appended_since_checkpoint() >=
                   config_.checkpoint_wal_threshold_bytes;
        };
    }
    checkpoint.run = [this](TaskTrigger trigger)
        -> std::expected<TaskOutcome, ErrorState> {
        const char* trigger_name =
            trigger == TaskTrigger::kInterval     ? "interval"
            : trigger == TaskTrigger::kWorkload   ? "wal_threshold"
                                                  : "manual";
        const Lsn log_start_before = log.log_start_lsn();
        auto outcome = run_checkpoint(trigger_name);
        if (!outcome) return std::unexpected(outcome.error());
        // An abandoned run (00 section 6.4 — the stop flag cut
        // it before the End record) is neither work nor
        // failure: the scheduler is stopping anyway, and the
        // run reports idle so no backoff or error line follows
        // it out.
        if (outcome.value().abandoned) return TaskOutcome::kIdle;
        // Idle, in 00 section 6.3's words, when nothing was
        // dirty and nothing could be truncated; anything else
        // is work done.
        const bool idle = outcome.value().dpt_pages == 0 &&
                          outcome.value().log_start_lsn ==
                              log_start_before;
        return idle ? TaskOutcome::kIdle : TaskOutcome::kDidWork;
    };
    scheduler_.register_task(std::move(checkpoint));

    // The vacuum task's slot (00 section 6.1, 05 section 6):
    // registered now so the schedule, the backoff state, and
    // run_task_now("vacuum") all exist, with a body that
    // reports nothing-to-do. The vacuum implementation of 05
    // replaces this registration BY NAME through
    // scheduler().register_task — same name "vacuum", same
    // priority 0 (it runs before the checkpoint task, so a
    // checkpoint persists vacuum's compacted pages), its real
    // body, and its garbage-share / delete-count workload
    // predicate over the FSM — without touching this function
    // or the scheduler.
    TaskSpec vacuum;
    vacuum.name = "vacuum";
    vacuum.interval = std::chrono::seconds(cfg.vacuum_interval_seconds);
    vacuum.priority = 0;
    vacuum.wal_dependent = true;
    vacuum.run = [](TaskTrigger)
        -> std::expected<TaskOutcome, ErrorState> {
        return TaskOutcome::kIdle;
    };
    scheduler_.register_task(std::move(vacuum));

    // The deadlock sweep (02 sections 3 and 5.3): no workload
    // trigger — wait-for cycles are not visible in any cheap
    // counter — so the cadence is the configured interval
    // alone. Not WAL-dependent: it keeps running on a poisoned
    // database (00 section 6.3), aborting transactions that can
    // no longer make progress anyway.
    TaskSpec deadlock;
    deadlock.name = "deadlock";
    deadlock.interval =
        std::chrono::milliseconds(cfg.deadlock_detection_interval_ms);
    deadlock.priority = 2;
    deadlock.wal_dependent = false;
    deadlock.run = [this](TaskTrigger)
        -> std::expected<TaskOutcome, ErrorState> {
        return locks.detect_deadlocks() > 0 ? TaskOutcome::kDidWork
                                            : TaskOutcome::kIdle;
    };
    scheduler_.register_task(std::move(deadlock));

    // Spawns the thread iff some task can trigger (00 section
    // 6.1); a configuration that disables every interval and
    // threshold runs threadless.
    scheduler_.start();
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
    // The meta page names state the WAL defines — the root page,
    // the page count, the checkpoint and FSM snapshot LSNs — so
    // every byte appended so far must be durable before the
    // publish is: a crash in between would leave a durable meta
    // page pointing into log bytes that never reached the disk,
    // a state recovery cannot rebuild from (03 section 6.3).
    // Checkpoint publishes arrive here already flushed (section
    // 4.1 step 4), so this is a no-op for them; the allocation
    // and root-change publishes of section 6.3 point 1 rely on
    // it. A failure leaves the in-memory meta unpublished, which
    // is exactly the rollback the callers already perform for a
    // failed meta write.
    auto flushed = log.flush_up_to(log.next_lsn());
    if (!flushed) return flushed;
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

std::unordered_set<TxId> DbInner::aborted_tx_ids() const {
    std::lock_guard<std::mutex> lock(status_mutex_);
    std::unordered_set<TxId> ids;
    for (const auto& [id, entry] : status_table_) {
        if (entry.kind == TxStatus::Kind::kAborted) ids.insert(id);
    }
    return ids;
}

void DbInner::defer_aborted_outcome_drop(TxId tx,
                                         std::uint64_t release_after) {
    std::lock_guard<std::mutex> lock(status_mutex_);
    const auto [it, inserted] =
        deferred_aborted_drops_.try_emplace(tx, release_after);
    if (!inserted && release_after > it->second) {
        it->second = release_after;
    }
}

void DbInner::drop_status_outcomes_below(
    std::uint64_t horizon,
    const std::unordered_set<TxId>& aborted_at_round_start,
    bool complete_pass) {
    // The epoch's drain state, read before the status lock is
    // taken (the ticket path never takes the status lock, so
    // the order is safe either way; reading it first keeps the
    // status critical section free of other locks).
    const std::uint64_t oldest_ticket = oldest_active_op_ticket();
    std::lock_guard<std::mutex> lock(status_mutex_);
    for (auto it = status_table_.begin(); it != status_table_.end();) {
        const StatusEntry& entry = it->second;
        // 01 section 4.3, rule 3 (see the declaration for the
        // full argument): a committed outcome at or below the
        // horizon drops on the horizon argument alone; an
        // aborted outcome drops only for an ID the round-start
        // snapshot named, and only when the round's collection
        // pass ran complete — the pass is what physically
        // retires the versions and deleter marks of the one
        // abort path that publishes without undo (commit phase
        // 1's I/O failure, 07 section 7.3). Active entries
        // stay: their transactions are still running.
        bool droppable =
            (entry.kind == TxStatus::Kind::kCommitted &&
             entry.commit_sequence <= horizon) ||
            (entry.kind == TxStatus::Kind::kAborted && complete_pass &&
             aborted_at_round_start.contains(it->first));
        if (droppable && entry.kind == TxStatus::Kind::kAborted) {
            // The third condition of the aborted arm (see the
            // declaration): a batch this pass — or an earlier
            // one — released while still naming the ID leaves
            // the outcome deferred until the operation epoch
            // passes the batch's release point, because a
            // reader may still be streaming that batch under
            // its ticket, resolving this very ID with no latch
            // held. A deferral whose point has passed is
            // forgotten here; the drop then proceeds on the
            // round's own conditions.
            const auto deferred = deferred_aborted_drops_.find(it->first);
            if (deferred != deferred_aborted_drops_.end()) {
                if (oldest_ticket > deferred->second) {
                    deferred_aborted_drops_.erase(deferred);
                } else {
                    droppable = false;
                }
            }
        }
        if (droppable) {
            it = status_table_.erase(it);
        } else {
            ++it;
        }
    }
}

// ------------------------------------------------------------------
// Operation epochs and quarantine (design-mvcc/05 sections
// 5.3/5.4; see db_inner.hpp for the mechanism)
// ------------------------------------------------------------------

DbInner::OpTicket DbInner::begin_op_ticket() {
    const std::uint64_t number = op_tickets_issued_.fetch_add(1) + 1;
    std::lock_guard<std::mutex> lock(op_ticket_mutex_);
    active_op_tickets_.push_back(number);
    return OpTicket(this, number);
}

void DbInner::OpTicket::release() {
    if (inner_ != nullptr) {
        inner_->end_op_ticket(number_);
        inner_ = nullptr;
    }
}

void DbInner::end_op_ticket(std::uint64_t number) {
    std::lock_guard<std::mutex> lock(op_ticket_mutex_);
    const auto it = std::find(active_op_tickets_.begin(),
                              active_op_tickets_.end(), number);
    if (it != active_op_tickets_.end()) active_op_tickets_.erase(it);
}

std::uint64_t DbInner::oldest_active_op_ticket() const {
    std::lock_guard<std::mutex> lock(op_ticket_mutex_);
    if (active_op_tickets_.empty()) {
        // The design's formula (05 section 5.3): with nothing
        // in flight the oldest active ticket reads as the
        // current counter value, so a quarantined page is
        // released only once at least one operation has been
        // issued (and has drained) past its splice — a hair
        // more conservative than the bare in-flight set
        // requires, and exactly what the design prescribes.
        return op_tickets_issued_.load();
    }
    return *std::min_element(active_op_tickets_.begin(),
                             active_op_tickets_.end());
}

void DbInner::note_page_quarantined(PageId id,
                                    std::uint64_t release_after) {
    {
        std::lock_guard<std::mutex> lock(quarantine_mutex_);
        quarantine_[id] = release_after;
    }
    // The FSM half: the page leaves the tree's accounting with
    // zeroed figures (it holds nothing) in the Quarantined
    // state — in no free set, claimable by nobody, until
    // release_quarantined_pages moves it to Free.
    FsmEntry entry;
    if (const auto current = fsm_.entry(id)) entry = current.value();
    entry.free_bytes = 0;
    entry.garbage_bytes = 0;
    entry.state = FsmState::kQuarantined;
    fsm_.set_entry(id, entry);
}

std::size_t DbInner::release_quarantined_pages() {
    const std::uint64_t oldest = oldest_active_op_ticket();
    std::vector<PageId> ready;
    {
        std::lock_guard<std::mutex> lock(quarantine_mutex_);
        for (auto it = quarantine_.begin(); it != quarantine_.end();) {
            // The release rule: strictly past the recorded
            // point — every operation that held a ticket at the
            // splice (numbered <= release_after) has returned
            // its ticket exactly when the oldest active ticket
            // is greater than release_after.
            if (it->second < oldest) {
                ready.push_back(it->first);
                it = quarantine_.erase(it);
            } else {
                ++it;
            }
        }
    }
    // The FSM updates happen outside the quarantine mutex (the
    // map entry is already gone, so no second releaser can pick
    // the same page up).
    for (const PageId id : ready) {
        FsmEntry entry;
        if (const auto current = fsm_.entry(id)) {
            entry = current.value();
        }
        entry.free_bytes = 0;
        entry.garbage_bytes = 0;
        entry.state = FsmState::kFree;
        fsm_.set_entry(id, entry);
    }
    return ready.size();
}

void DbInner::defer_chain_free(PageId head) {
    if (head == kNoPage) return;
    // The bound is the ID counter's current value: every
    // transaction in existence was handed a smaller ID, and
    // every transaction created later gets one at or past it —
    // and can never resolve the chain form, because the abort
    // that records this deferral has already undone the
    // representation that named the chain.
    std::lock_guard<std::mutex> lock(deferred_chain_mutex_);
    deferred_chain_frees_.push_back(
        DeferredChainFree{head, next_tx_id_.load()});
}

std::size_t DbInner::release_deferred_chain_frees() {
    // The drain test, per entry: no active status below its
    // bound. Activeness only shrinks as IDs grow, so the whole
    // list is decided by the smallest active ID (or none).
    std::uint64_t oldest_active = std::numeric_limits<std::uint64_t>::max();
    {
        std::lock_guard<std::mutex> lock(status_mutex_);
        for (const auto& [id, entry] : status_table_) {
            if (entry.kind == TxStatus::Kind::kActive) {
                oldest_active = id;
                break;  // the table is ordered by ID
            }
        }
    }
    std::vector<PageId> ready;
    {
        std::lock_guard<std::mutex> lock(deferred_chain_mutex_);
        for (auto it = deferred_chain_frees_.begin();
             it != deferred_chain_frees_.end();) {
            if (it->bound <= oldest_active) {
                ready.push_back(it->head);
                it = deferred_chain_frees_.erase(it);
            } else {
                ++it;
            }
        }
    }
    // The frees happen outside both mutexes (the entries are
    // already erased, so no second releaser can pick the same
    // chain up): free_chain walks the chain's pages through
    // the buffer pool and marks them Free in the FSM. A
    // failure is ignored, as at every chain free — a chain
    // that stays marked in use is a leak the open-time FSM
    // rebuild reclaims, never a corruption.
    if (!ready.empty()) {
        OverflowChains chains(*this);
        for (const PageId head : ready) {
            auto freed = chains.free_chain(head);
            (void)freed;
        }
    }
    return ready.size();
}

void DbInner::seed_quarantine_from_fsm() {
    // Only entries the open-time FSM correction preserved as
    // Quarantined can appear here (a complete reachability
    // walk reclassifies an unlinked page as Free outright —
    // sound, because no operation survives a restart). Their
    // recorded release points did not survive, so they are
    // seeded with 0: releasable at the first release pass,
    // which is again exactly the post-restart truth.
    const std::vector<FsmEntry> entries = fsm_.entries();
    std::lock_guard<std::mutex> lock(quarantine_mutex_);
    for (PageId id = 0; id < entries.size(); ++id) {
        if (entries[static_cast<std::size_t>(id)].state ==
            FsmState::kQuarantined) {
            quarantine_[id] = 0;
        }
    }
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
    // A quarantined tree page whose operation epoch has passed
    // rejoins the free set before the allocator consults it
    // (05 section 5.3) — done here, ahead of the allocator
    // mutex, so the release pass never nests its mutexes
    // inside the allocator's. The deferred chain frees of 06
    // section 5.3 are pumped at the same point, for the same
    // reason: a drained chain's pages are never stranded
    // behind a quiet database.
    release_quarantined_pages();
    release_deferred_chain_frees();
    std::lock_guard<std::mutex> lock(allocator_mutex_);
    // Re-check under the mutex: close() may have run between the
    // fast-path check above and taking the allocator lock, and
    // allocating into a closing database must not slip through.
    if (closed_.load()) return std::unexpected(ErrorState{Error::DbClosed});
    // Reuse before extension (05 section 5.5): the FSM claims
    // the lowest Free page out of its free set in the same
    // critical section that hands it out, so the page can never
    // be allocated twice. A reused page costs no meta write —
    // the file already has the page; the claim state kInTree is
    // the tree allocator's (the publication that follows
    // recomputes the full entry from the image).
    if (auto reused = fsm_.take_free(FsmState::kInTree)) {
        return reused.value();
    }
    const PageId id = meta_.page_count;
    meta_.page_count += 1;
    auto written = write_meta_locked();
    if (!written) {
        meta_.page_count -= 1;  // the allocation did not happen
        return std::unexpected(written.error());
    }
    // Order per 05 section 5.5: meta page, then the FSM entry —
    // a crash between them leaves the FSM one page short, which
    // the open-time rebuild repairs (the page is unreached,
    // hence Free).
    fsm_.set_entry(id, FsmEntry{});
    return id;
}

std::expected<std::vector<PageId>, ErrorState> DbInner::allocate_pages(
    std::size_t count) {
    if (closed_.load()) return std::unexpected(ErrorState{Error::DbClosed});
    // Quarantine release before the free set is measured (05
    // section 5.3), as in allocate_page().
    release_quarantined_pages();
    release_deferred_chain_frees();
    std::lock_guard<std::mutex> lock(allocator_mutex_);
    if (closed_.load()) return std::unexpected(ErrorState{Error::DbClosed});
    // Extend FIRST, claim second: the extension is the only step
    // that can fail (the meta write), and it must happen before
    // any Free page is claimed, so a failure leaves the FSM
    // untouched and the rollback is the page count alone. The
    // extension covers only the shortfall past the free set.
    const std::size_t free_available = fsm_.free_page_count();
    const std::size_t extend =
        count > free_available ? count - free_available : 0;
    const PageId first_new = meta_.page_count;
    if (extend > 0) {
        meta_.page_count += extend;
        auto written = write_meta_locked();
        if (!written) {
            meta_.page_count = first_new;  // nothing was claimed
            return std::unexpected(written.error());
        }
        for (std::size_t i = 0; i < extend; ++i) {
            fsm_.set_entry(first_new + i,
                           FsmEntry{0, 0, FsmKind::kOverflow,
                                    FsmState::kInUse});
        }
    }
    std::vector<PageId> ids;
    ids.reserve(count);
    for (std::size_t i = 0; i < count - extend; ++i) {
        // The free set provably holds this many pages (the count
        // was read under this same allocator mutex, and claims
        // serialise on it), so the claim cannot come up empty.
        ids.push_back(fsm_.take_free(FsmState::kInUse).value());
    }
    for (std::size_t i = 0; i < extend; ++i) {
        ids.push_back(first_new + i);
    }
    return ids;
}

void DbInner::note_page_kind(PageId id, PageKind kind, PageState state) {
    fsm_.note_kind_state(id, to_fsm_kind(kind), to_fsm_state(state));
}

void DbInner::note_tree_page(PageId id, const PageImage& image) {
    // The figures are computed from the image the caller holds
    // — outside the FSM's mutex, which is taken only for the
    // store (the map is a leaf lock; see free_space_map.hpp).
    const FsmEntry entry = compute_tree_page_entry(
        image, fsm_resolver_for(*this), oldest_active_snapshot());
    fsm_.set_entry(id, entry);
}

void DbInner::mark_page_free(PageId id) {
    fsm_.mark_free(id);
}

std::optional<DbInner::PageKindEntry> DbInner::page_kind(PageId id) const {
    const auto entry = fsm_.entry(id);
    if (!entry) return std::nullopt;
    if (entry->kind == FsmKind::kNone &&
        entry->state == FsmState::kNone) {
        return std::nullopt;  // a page the FSM knows nothing about
    }
    return PageKindEntry{to_page_kind(entry->kind),
                         to_page_state(entry->state)};
}

std::expected<void, ErrorState> DbInner::rebuild_fsm(
    bool snapshot_loaded) {
    // The walk's resolution context is the open's own: the
    // status table is empty (every recovered version reads as
    // committed at 0) and no snapshot is live (the horizon is
    // 0) — the same resolver the runtime path uses, so the
    // figures agree by construction.
    const FsmStatusResolver resolver = fsm_resolver_for(*this);
    const std::uint64_t horizon = oldest_active_snapshot();
    const std::uint64_t count = page_count();

    // Pass 1: the tree walk (05 section 7), mirroring recovery's
    // chain-head collection (recovery.cpp): from the root,
    // follow right links and internal children, reading every
    // page's image, and gather every chain head a retained page
    // references — leaf key, value and version chains, internal
    // separator key chains, and the high-key chains of both.
    // A tree page that cannot be read fails the walk in
    // rebuild mode (05 section 7's torn-page rule, Error::Corrupt
    // out of the pool); in correction mode it is kept at its
    // snapshot entry and merely makes the walk incomplete, as
    // the fetch site below explains.
    std::set<PageId> tree_pages;
    std::map<PageId, PageImage> tree_images;
    std::set<PageId> chain_heads;
    // Pages the walk could not read (correction mode only —
    // see the fetch below), and whether the walk is complete.
    // An incomplete walk proves nothing about the pages it
    // could not reach, and the compose step honours that.
    std::set<PageId> unreadable;
    bool walk_failed = false;
    {
        std::set<PageId> visited;
        std::vector<PageId> pending{root_page_id()};
        while (!pending.empty()) {
            const PageId id = pending.back();
            pending.pop_back();
            if (!visited.insert(id).second) continue;
            auto guard = pool.fetch(id, LatchMode::kRead);
            if (!guard) {
                if (!snapshot_loaded) {
                    // The pure rebuild IS the section 7 scan:
                    // a torn page met by it fails the open.
                    return std::unexpected(guard.error());
                }
                // Correction mode: a torn tree page does not
                // fail the open — the damage surfaces at access
                // (03 section 3.2), the root excepted, and
                // open_existing verifies the root itself after
                // this pass. The page keeps its snapshot entry,
                // the walk does not descend through it, and the
                // walk is incomplete from here on.
                unreadable.insert(id);
                walk_failed = true;
                continue;
            }
            PageImage image;
            const auto bytes = guard.value().bytes();
            std::copy(bytes.begin(), bytes.end(), image.begin());
            if (OverflowPage::is_overflow_image(image)) {
                continue;  // defensive, as in recovery's walk
            }
            tree_pages.insert(id);
            tree_images.emplace(id, image);
            const TreePage page{std::span<std::byte, kPageSize>(image)};
            if (page.high_key_chain_head() != kNoPage) {
                chain_heads.insert(page.high_key_chain_head());
            }
            if (page.right_link() != kNoPage) {
                pending.push_back(page.right_link());
            }
            if (page.type() == PageType::kLeaf) {
                for (std::size_t slot = 0; slot < page.cell_count();
                     ++slot) {
                    const auto cell = page.leaf_cell(slot);
                    if (cell.key_chain_head != kNoPage) {
                        chain_heads.insert(cell.key_chain_head);
                    }
                    if (cell.value_chain_head != kNoPage) {
                        chain_heads.insert(cell.value_chain_head);
                    }
                    if (cell.version_chain_head != kNoPage) {
                        chain_heads.insert(cell.version_chain_head);
                    }
                }
            } else {
                for (std::size_t slot = 0; slot < page.cell_count();
                     ++slot) {
                    const auto cell = page.internal_cell(slot);
                    if (cell.key_chain_head != kNoPage) {
                        chain_heads.insert(cell.key_chain_head);
                    }
                    pending.push_back(cell.child);
                }
            }
        }
    }

    // Pass 2: the chains. Each head's chain is followed through
    // its next pointers; a page that cannot be read, or is not
    // an overflow page, ends that chain only — the rest of the
    // chain stays unreached and is classified Free below, and
    // the damage surfaces when the chain is actually accessed,
    // which is the codebase's standing stance for chain damage
    // outside recovery. A version chain's FIRST page also
    // enqueues its previous-batch head (06 section 5.4): batch
    // reachability runs through the batch links, not only
    // through the leaf that names the newest batch — which is
    // also what makes the severing discipline load-bearing,
    // since a released batch left linked from a retained one
    // would be resurrected here as InUse.
    std::set<PageId> chain_pages;
    std::vector<PageId> pending_chains(chain_heads.begin(),
                                       chain_heads.end());
    while (!pending_chains.empty()) {
        const PageId head = pending_chains.back();
        pending_chains.pop_back();
        PageId current = head;
        bool first_page = true;
        while (current != kNoPage && !chain_pages.contains(current)) {
            auto guard = pool.fetch(current, LatchMode::kRead);
            if (!guard) break;
            PageImage image;
            const auto bytes = guard.value().bytes();
            std::copy(bytes.begin(), bytes.end(), image.begin());
            if (!OverflowPage::is_overflow_image(image)) break;
            chain_pages.insert(current);
            const OverflowPage chain_page{
                std::span<std::byte, kPageSize>(image)};
            if (first_page && chain_page.kind() == kChainKindVersion &&
                chain_page.previous_batch_head() != kNoPage) {
                pending_chains.push_back(chain_page.previous_batch_head());
            }
            first_page = false;
            current = chain_page.next_page();
        }
    }

    // Compose the rebuilt array. Reached tree pages get entries
    // computed from their images; reached overflow pages are
    // InUse with the garbage figure the pre-existing map
    // carried (0 for a fresh map) — the one figure that is not
    // image-derived (05 section 2: a retained chain's garbage
    // is 0 by definition, so this preserves exactly the cases
    // where a snapshot said otherwise, e.g. a chain whose
    // collection vacuum has already judged).
    std::vector<FsmEntry> rebuilt(static_cast<std::size_t>(count));
    for (const PageId id : tree_pages) {
        rebuilt[id] = compute_tree_page_entry(tree_images.at(id),
                                              resolver, horizon);
    }
    for (const PageId id : chain_pages) {
        std::uint16_t garbage = 0;
        if (const auto prior = fsm_.entry(id);
            prior && prior->kind == FsmKind::kOverflow) {
            garbage = prior->garbage_bytes;
        }
        rebuilt[id] = FsmEntry{0, garbage, FsmKind::kOverflow,
                               FsmState::kInUse};
    }
    // An unreadable page keeps the entry the snapshot carried
    // for it, verbatim: nothing better is knowable about it
    // until it is repaired or accessed.
    for (const PageId id : unreadable) {
        if (const auto prior = fsm_.entry(id)) {
            rebuilt[id] = prior.value();
        }
    }
    // Everything else is Free (05 section 7: any page not
    // reached and not meta). At open no operation is in flight,
    // so no page can be mid-detach: Free is exact here, and a
    // leaked chain page is recovered by this line alone. The
    // kind is the pre-existing entry's when there is one, else
    // read from the page's own header — in pure-rebuild mode a
    // page that cannot even be classified is the torn page of
    // section 7's rule and fails the open; in correction mode
    // the kind is a don't-care (the page is Free either way) and
    // the classification is best-effort.
    //
    // The one exception: when the walk was incomplete (a tree
    // page unreadable, correction mode), "not reached" no
    // longer proves "not live" — the torn page's subtree and
    // right siblings may simply be unvisited. Those pages keep
    // their snapshot entries rather than being freed on a
    // guess: the free list is the one part of the FSM a wrong
    // entry makes unsafe (05 section 1), so it is only ever
    // extended by a complete walk. A page with no snapshot
    // entry keeps none — it leaks for this session and the
    // next open's walk decides again.
    for (PageId id = kFirstTreePageId; id < count; ++id) {
        if (tree_pages.contains(id) || chain_pages.contains(id) ||
            unreadable.contains(id)) {
            continue;
        }
        if (snapshot_loaded && walk_failed) {
            if (const auto prior = fsm_.entry(id)) {
                rebuilt[id] = prior.value();
            }
            continue;
        }
        FsmEntry entry;
        entry.state = FsmState::kFree;
        if (const auto prior = fsm_.entry(id);
            prior && prior->kind != FsmKind::kNone) {
            entry.kind = prior->kind;
        } else {
            auto guard = pool.fetch(id, LatchMode::kRead);
            if (!guard) {
                if (!snapshot_loaded) {
                    return std::unexpected(guard.error());
                }
            } else {
                const auto bytes = guard.value().bytes();
                switch (static_cast<PageType>(bytes[0])) {
                    case PageType::kLeaf:
                        entry.kind = FsmKind::kTreeLeaf;
                        break;
                    case PageType::kInternal:
                        entry.kind = FsmKind::kTreeInternal;
                        break;
                    case PageType::kOverflow:
                        entry.kind = FsmKind::kOverflow;
                        break;
                    default: break;  // kind stays kNone
                }
            }
        }
        rebuilt[id] = entry;
    }
    fsm_.install(std::move(rebuilt));
    if (!snapshot_loaded) {
        text_log().info(
            "db", "fsm: no usable snapshot; rebuilt by the "
                  "reachability scan of design-mvcc/05 section 7");
    }
    return {};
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

    // Stop the scheduler first (00 section 6.4: the
    // destructor's internal close stops and joins the same way,
    // before the files below are closed under a task that may
    // still be running).
    scheduler_.stop();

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

    // Step 0 (00 section 6.4): stop the scheduler before
    // anything it drives is wound down. The thread is joined
    // here — a run in flight finishes (boundedly) first, no new
    // run starts — and only then does the closing protocol
    // below run, ending in this shutdown's own final
    // checkpoint. Note the consequence for a FAILED shutdown:
    // its retry runs the same protocol, but the background
    // tasks stay stopped — a database that already failed to
    // close once gets no new background work, only the retried
    // protocol itself.
    scheduler_.stop();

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
    // Deferred chain frees (06 section 5.3): with no active
    // transaction left, every deferral the abort pass recorded
    // drains here, before the checkpoint below snapshots the
    // FSM. (Anything a failed free leaves behind stays marked
    // in use and is reclaimed by the next open's FSM rebuild.)
    release_deferred_chain_frees();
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
