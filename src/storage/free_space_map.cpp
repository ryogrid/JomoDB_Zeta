// The free space map of design-mvcc/05: entry computation from
// page images, the in-memory map, and the FsmSnapshot chunk
// machinery (splitting, completeness validation, log loading)
// of 03 section 2.6 / 05 section 7.

#include "storage/free_space_map.hpp"

#include <algorithm>
#include <utility>

#include "storage/meta_page.hpp"  // kFirstTreePageId
#include "wal/log_manager.hpp"    // LogReader (the loader only)
#include "wal/log_record.hpp"     // FsmSnapshotEntry wire form

namespace jomodb {
namespace {

// The commit sequence a resolution contributes: a committed
// transaction's own, and 0 for the unknown case (01 section
// 4.3's committed-at-0 reading). Callers handle kActive and
// kAborted before consulting this.
std::uint64_t resolution_csn(const FsmTxResolution& resolution) {
    return resolution.outcome == FsmTxResolution::Outcome::kCommitted
               ? resolution.commit_sequence
               : 0;
}

bool resolution_committed(const FsmTxResolution& resolution) {
    return resolution.outcome == FsmTxResolution::Outcome::kCommitted ||
           resolution.outcome == FsmTxResolution::Outcome::kUnknown;
}

// Two leaf cells carry the same key when their key descriptors
// agree in full: total length, chain head, and the stored bytes
// (the whole key when there is no chain, the shared prefix when
// there is — and a chain head is unique to its key, so the
// triple is exact in both cases, 06 section 3.1).
bool same_key(const TreePage::LeafCell& a, const TreePage::LeafCell& b) {
    return a.key_length == b.key_length &&
           a.key_chain_head == b.key_chain_head &&
           a.key.size() == b.key.size() &&
           std::equal(a.key.begin(), a.key.end(), b.key.begin());
}

}  // namespace

FsmEntry compute_tree_page_entry(const PageImage& image,
                                 const FsmStatusResolver& resolver,
                                 std::uint64_t horizon) {
    // TreePage wraps a mutable span; the computation only reads,
    // so it works on a local copy of the caller's image.
    PageImage copy = image;
    const TreePage page{std::span<std::byte, kPageSize>(copy)};
    // The bytes an insert could use after compaction (05
    // section 2): the free gap plus the holes — the content
    // span's non-live bytes. The two sum to (page size - slots
    // end - live bytes), the post-compaction gap exactly.
    const std::size_t content_span = kPageSize - page.content_start();
    const std::size_t live = page.live_content_bytes();
    const std::size_t holes = content_span - live;
    const std::size_t free_bytes =
        static_cast<std::size_t>(page.free_space()) + holes;

    FsmEntry entry;
    entry.free_bytes = static_cast<std::uint16_t>(free_bytes);

    if (page.type() == PageType::kInternal) {
        // Separators are not versioned (05 section 2):
        // garbageBytes is normally 0 for an internal page. The
        // erase_cell holes in its content span are therefore
        // NOT counted as garbage — vacuum never rewrites an
        // internal page, so hole bytes could never be
        // reclaimed and would inflate the garbage totals (and
        // with them the ratio trigger) permanently. The holes
        // still count toward freeBytes above: they are space
        // an insert reuses after compaction, which is a fact
        // about the page, not a vacuum debt.
        entry.kind = FsmKind::kTreeInternal;
        entry.state = FsmState::kInTree;
        entry.garbage_bytes = 0;
        return entry;
    }
    entry.garbage_bytes = static_cast<std::uint16_t>(holes);

    entry.kind = FsmKind::kTreeLeaf;
    // Leaf garbage beyond the holes: the collectable cells of
    // 05 section 4, judged group by group. A key's version
    // cells are consecutive slots, newest first (01 section
    // 3.1); within a group the walk tracks the newest SURVIVING
    // version's commit sequence — a version survives unless its
    // creator aborted — because a non-newest version is dead
    // exactly when its surviving successor committed at or
    // below the horizon (rule 1).
    constexpr std::uint64_t kUnbounded = ~std::uint64_t{0};
    std::size_t garbage = holes;
    bool any_live_entry = false;
    const std::size_t cells = page.cell_count();
    std::size_t slot = 0;
    while (slot < cells) {
        // One key's group: slots [slot, group_end).
        std::size_t group_end = slot + 1;
        while (group_end < cells &&
               same_key(page.leaf_cell(group_end),
                        page.leaf_cell(slot))) {
            ++group_end;
        }
        bool have_successor = false;
        std::uint64_t successor_csn = 0;
        for (std::size_t i = slot; i < group_end; ++i) {
            const TreePage::LeafCell cell = page.leaf_cell(i);
            const std::size_t cost =
                page.cell_content(i).size() + kSlotSize;
            const FsmTxResolution creator = resolver(cell.creator);
            if (creator.outcome == FsmTxResolution::Outcome::kAborted) {
                // Rule 3: never visible to anyone, collectable
                // as soon as the outcome is published. It does
                // not survive, so it is no version's successor.
                garbage += cost;
                continue;
            }
            if (creator.outcome == FsmTxResolution::Outcome::kActive) {
                // Never collectable itself (its fate is not
                // final), and it shields every older version of
                // the key behind an unbounded successor sequence.
                have_successor = true;
                successor_csn = kUnbounded;
                any_live_entry = true;
                continue;
            }
            const std::uint64_t csn = resolution_csn(creator);
            if (!have_successor) {
                // The newest surviving version: garbage only as
                // a collectable tombstone (rule 2) — a deleter
                // that resolved committed at or below the
                // horizon. An active or aborted deleter leaves
                // the version standing.
                bool tombstone = false;
                if (cell.deleter != 0) {
                    const FsmTxResolution deleter =
                        resolver(cell.deleter);
                    if (resolution_committed(deleter) &&
                        resolution_csn(deleter) <= horizon) {
                        tombstone = true;
                    }
                }
                if (tombstone) {
                    garbage += cost;
                } else {
                    any_live_entry = true;
                }
            } else if (successor_csn <= horizon) {
                garbage += cost;  // rule 1: a dead version
            }
            have_successor = true;
            successor_csn = csn;
        }
        slot = group_end;
    }
    entry.garbage_bytes = static_cast<std::uint16_t>(garbage);
    entry.state = any_live_entry ? FsmState::kInTree : FsmState::kEmpty;
    return entry;
}

// ------------------------------------------------------------------
// The in-memory map
// ------------------------------------------------------------------

void FreeSpaceMap::rebuild_sets_locked() {
    free_.clear();
    quarantined_.clear();
    for (PageId id = 0; id < entries_.size(); ++id) {
        if (entries_[id].state == FsmState::kFree) free_.insert(id);
        if (entries_[id].state == FsmState::kQuarantined) {
            quarantined_.insert(id);
        }
    }
}

void FreeSpaceMap::note_state_locked(PageId id, FsmState state) {
    free_.erase(id);
    quarantined_.erase(id);
    if (state == FsmState::kFree) free_.insert(id);
    if (state == FsmState::kQuarantined) quarantined_.insert(id);
}

void FreeSpaceMap::reset(std::uint64_t page_count) {
    std::lock_guard<std::mutex> lock(mutex_);
    entries_.assign(static_cast<std::size_t>(page_count), FsmEntry{});
    rebuild_sets_locked();
}

void FreeSpaceMap::install(std::vector<FsmEntry> entries) {
    std::lock_guard<std::mutex> lock(mutex_);
    entries_ = std::move(entries);
    rebuild_sets_locked();
}

std::uint64_t FreeSpaceMap::page_count() const {
    std::lock_guard<std::mutex> lock(mutex_);
    return entries_.size();
}

std::optional<FsmEntry> FreeSpaceMap::entry(PageId id) const {
    std::lock_guard<std::mutex> lock(mutex_);
    if (id >= entries_.size()) return std::nullopt;
    return entries_[id];
}

std::vector<FsmEntry> FreeSpaceMap::entries() const {
    std::lock_guard<std::mutex> lock(mutex_);
    return entries_;
}

void FreeSpaceMap::set_entry(PageId id, const FsmEntry& entry) {
    std::lock_guard<std::mutex> lock(mutex_);
    if (id >= entries_.size()) {
        entries_.resize(static_cast<std::size_t>(id) + 1);
    }
    entries_[id] = entry;
    note_state_locked(id, entry.state);
}

void FreeSpaceMap::note_kind_state(PageId id, FsmKind kind,
                                   FsmState state) {
    std::lock_guard<std::mutex> lock(mutex_);
    if (id >= entries_.size()) {
        entries_.resize(static_cast<std::size_t>(id) + 1);
    }
    entries_[id].kind = kind;
    entries_[id].state = state;
    note_state_locked(id, state);
}

void FreeSpaceMap::set_garbage_bytes(PageId id,
                                     std::uint16_t garbage_bytes) {
    std::lock_guard<std::mutex> lock(mutex_);
    if (id >= entries_.size()) return;
    entries_[id].garbage_bytes = garbage_bytes;
}

void FreeSpaceMap::mark_free(PageId id) {
    std::lock_guard<std::mutex> lock(mutex_);
    if (id >= entries_.size()) {
        entries_.resize(static_cast<std::size_t>(id) + 1);
    }
    FsmEntry& entry = entries_[id];
    if (entry.kind == FsmKind::kNone) entry.kind = FsmKind::kOverflow;
    entry.free_bytes = 0;
    entry.garbage_bytes = 0;
    entry.state = FsmState::kFree;
    note_state_locked(id, FsmState::kFree);
}

void FreeSpaceMap::release_claim(PageId id) {
    mark_free(id);
}

bool FreeSpaceMap::has_free() const {
    std::lock_guard<std::mutex> lock(mutex_);
    return !free_.empty();
}

std::size_t FreeSpaceMap::free_page_count() const {
    std::lock_guard<std::mutex> lock(mutex_);
    return free_.size();
}

std::optional<PageId> FreeSpaceMap::take_free(FsmState claim_state) {
    std::lock_guard<std::mutex> lock(mutex_);
    if (free_.empty()) return std::nullopt;
    const PageId id = *free_.begin();  // the lowest Free PageID
    FsmEntry& entry = entries_[id];
    entry.free_bytes = 0;
    entry.garbage_bytes = 0;
    entry.state = claim_state;
    note_state_locked(id, claim_state);
    return id;
}

std::uint64_t FreeSpaceMap::total_garbage_bytes() const {
    std::lock_guard<std::mutex> lock(mutex_);
    std::uint64_t total = 0;
    for (const FsmEntry& entry : entries_) {
        total += entry.garbage_bytes;
    }
    return total;
}

// ------------------------------------------------------------------
// Snapshot chunking (03 section 2.6)
// ------------------------------------------------------------------

std::size_t fsm_snapshot_entries_per_chunk(std::uint64_t segment_size) {
    constexpr std::size_t kMaxEntries = 4096;
    // Envelope + chunk header + CRC stay under 64 bytes; the
    // entries get the rest of the half-segment budget.
    const std::uint64_t budget =
        segment_size / 2 > 64 ? segment_size / 2 - 64 : 0;
    const std::size_t by_size =
        static_cast<std::size_t>(budget / kFsmSnapshotEntrySize);
    return std::clamp(by_size, std::size_t{1}, kMaxEntries);
}

std::vector<FsmChunkData> split_fsm_snapshot(
    const std::vector<FsmEntry>& entries, PageId first_page,
    std::size_t entries_per_chunk) {
    if (entries_per_chunk == 0) entries_per_chunk = 1;
    std::vector<FsmChunkData> chunks;
    const std::size_t total =
        entries.size() > first_page ? entries.size() - first_page : 0;
    if (total == 0) {
        // A well-formed set always has at least one chunk (the
        // codec requires chunk_count >= 1); an empty range is a
        // single empty chunk.
        chunks.push_back(FsmChunkData{first_page, {}});
        return chunks;
    }
    for (std::size_t offset = 0; offset < total;
         offset += entries_per_chunk) {
        const std::size_t count =
            std::min(entries_per_chunk, total - offset);
        FsmChunkData chunk;
        chunk.first_page_id = first_page + offset;
        chunk.entries.assign(
            entries.begin() + static_cast<std::ptrdiff_t>(
                                  first_page + offset),
            entries.begin() + static_cast<std::ptrdiff_t>(
                                  first_page + offset + count));
        chunks.push_back(std::move(chunk));
    }
    return chunks;
}

std::optional<std::vector<FsmEntry>> assemble_fsm_snapshot(
    const std::vector<FsmChunkView>& chunks) {
    if (chunks.empty()) return std::nullopt;
    const std::uint32_t count = chunks.front().chunk_count;
    if (count == 0 || count != chunks.size()) return std::nullopt;
    std::vector<FsmEntry> entries;
    PageId expected_first = kFirstTreePageId;
    for (std::size_t i = 0; i < chunks.size(); ++i) {
        const FsmChunkView& chunk = chunks[i];
        if (chunk.chunk_index != i || chunk.chunk_count != count) {
            return std::nullopt;
        }
        if (chunk.final_chunk != (i + 1 == chunks.size())) {
            return std::nullopt;
        }
        if (chunk.first_page_id != expected_first) {
            return std::nullopt;  // a gap or an overlap in the ranges
        }
        if (chunk.entries.empty() && chunks.size() != 1) {
            return std::nullopt;  // only a sole chunk may be empty
        }
        if (entries.size() < expected_first) {
            entries.resize(static_cast<std::size_t>(expected_first));
        }
        entries.insert(entries.end(), chunk.entries.begin(),
                       chunk.entries.end());
        expected_first += chunk.entries.size();
    }
    return entries;
}

std::optional<std::vector<FsmEntry>> load_fsm_snapshot(
    const LogReader& reader, Lsn first_chunk_lsn,
    std::uint64_t page_count) {
    if (first_chunk_lsn == 0) return std::nullopt;
    auto scanner = reader.scanner_from(first_chunk_lsn);
    std::vector<FsmChunkView> chunks;
    for (;;) {
        auto item = scanner.next();
        if (!item) return std::nullopt;       // read failure: unusable
        if (!item.value()) return std::nullopt;  // stream ended early
        const LogRecord& record = item.value()->decoded.record;
        if (record.type != LogRecordType::kFsmSnapshot) {
            break;  // the set ended (the EndCheckpoint, normally)
        }
        FsmChunkView chunk;
        chunk.chunk_index = record.chunk_index;
        chunk.chunk_count = record.chunk_count;
        chunk.final_chunk = record.final_chunk;
        chunk.first_page_id = record.fsm_first_page_id;
        chunk.entries.reserve(record.fsm_entries.size());
        for (const FsmSnapshotEntry& wire : record.fsm_entries) {
            // The codec carries kind/state as bytes; a value
            // outside the FSM's own enums is not a snapshot this
            // build wrote, and the set is unusable.
            if (wire.kind > static_cast<std::uint8_t>(FsmKind::kOverflow) ||
                wire.state >
                    static_cast<std::uint8_t>(FsmState::kQuarantined)) {
                return std::nullopt;
            }
            chunk.entries.push_back(FsmEntry{
                wire.free_bytes, wire.garbage_bytes,
                static_cast<FsmKind>(wire.kind),
                static_cast<FsmState>(wire.state)});
        }
        const bool final = chunk.final_chunk;
        chunks.push_back(std::move(chunk));
        if (final) break;
    }
    auto assembled = assemble_fsm_snapshot(chunks);
    if (!assembled) return std::nullopt;
    if (assembled->size() > page_count) return std::nullopt;
    return assembled;
}

}  // namespace jomodb
