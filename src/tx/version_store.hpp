#pragma once

// Version store (design-mvcc/01 section 3.1): the logical layer
// over the tree's version chains. Given a key and a snapshot, it
// locates the key's chain in its leaf (through the tree's chain
// visits, under the leaf's read latch) and evaluates visibility
// per 01 section 5.1, resolving creator/deleter transaction IDs
// through DbInner's status table. The walk runs over the key's
// LOGICAL chain (01 section 5.1): the in-leaf segment first,
// under the latch, and — only when the segment leaves the walk
// undecided — the spill batches behind it, streamed after the
// latch is released under the caller's operation ticket (the
// streaming safety of 01 section 5.2). Reads take no key locks
// and never block on a writer (01 sections 2 and 6); the write
// side lives in the tree's writer primitives plus the
// transaction layer, which holds the key locks.

#include <cstdint>
#include <expected>
#include <optional>
#include <string_view>
#include <vector>

#include "jomodb/jomodb.hpp"
#include "storage/page.hpp"
#include "tree/tree.hpp"

namespace jomodb {

struct DbInner;

class VersionStore {
  public:
    explicit VersionStore(DbInner& inner) : inner_(inner) {}

    // The value of `key` visible to the transaction `self` at
    // snapshot `snapshot` (01 section 5.2's Get): the visible
    // version's value, or nullopt when the key is absent for
    // that snapshot (no visible version, or a deleter-reject —
    // the walk's two "absent" endings of 01 section 5.1).
    std::expected<std::optional<std::vector<std::byte>>, ErrorState> get(
        TxId self, std::uint64_t snapshot, std::string_view key);

    // The same resolution as get(), stopped at the visible
    // version's REPRESENTATION (design-mvcc/06 section 3.1):
    // the walk of 01 section 5.1 exactly as get performs it,
    // but the caller receives the stored bytes / chain head
    // and serves the value from there itself. This is the
    // binding a stream_get opens with (design-mvcc/08
    // section 4.1): resolution happens once, at open, and the
    // representation is copied out from under the leaf latch
    // before the stream exists.
    std::expected<std::optional<ValueData>, ErrorState> resolve(
        TxId self, std::uint64_t snapshot, std::string_view key);

    // One step of a streaming scan (design-mvcc/08 section
    // 5.1): the first entry of [lower, end) — a key equal to
    // `lower` skipped when `exclude_lower` — whose snapshot
    // resolution is visible, with the key materialised (the
    // tree's scan hands keys over whole, as in scan_range)
    // and the visible version's representation. nullopt when
    // the range holds no further visible entry. The cursor a
    // ScanStream keeps is a key, so each step re-descends
    // from `lower` exactly as this does.
    struct VisibleEntry {
        std::string key;
        ValueData value;
    };
    std::expected<std::optional<VisibleEntry>, ErrorState>
    scan_first_visible(TxId self, std::uint64_t snapshot,
                       std::string_view lower, bool exclude_lower,
                       std::string_view end);

    // The snapshot content of [start, end) (01 section 5.2's
    // ScanRange): each key's visible version, in key order.
    // Repeatable within the transaction and free of phantoms —
    // a key inserted and committed after the snapshot was taken
    // does not appear, and a key deleted after it still appears
    // with its snapshot value.
    std::expected<std::vector<Entry>, ErrorState> scan_range(
        TxId self, std::uint64_t snapshot, std::string_view start,
        std::string_view end);

  private:
    // The three endings of the visibility walk over one segment
    // of a logical chain (01 section 5.1): a version was found
    // visible (kVisible); a deleter-reject ended the walk —
    // absent, and no older version can be visible either
    // (kAbsent); or the segment ran out with every version
    // skipped — the walk continues into the next older segment
    // when there is one (kUndecided). The distinction between
    // the last two is what lets a walk cross the spill
    // boundary: only kUndecided ever reaches into a batch.
    enum class WalkOutcome { kVisible, kAbsent, kUndecided };
    struct WalkResult {
        WalkOutcome outcome = WalkOutcome::kUndecided;
        // The visible version's value REPRESENTATION
        // (design-mvcc/06 section 3.1 — stored bytes plus chain
        // head; the caller materialises the chain, which must
        // happen outside the leaf latch's evaluation point).
        // Meaningful only when outcome is kVisible.
        ValueData value;
    };
    // The walk over one segment's versions, newest first —
    // in-leaf VersionInfos or one batch's VersionRecords, which
    // present the same three fields to the tests. Pure: it
    // touches only the status table.
    template <typename Version>
    WalkResult walk_segment(const std::vector<Version>& segment,
                            TxId self, std::uint64_t snapshot) const;
    // Continues an undecided walk from the batch named by
    // `batch_head` (0 = the chain is exhausted: kAbsent),
    // streaming batches newest first and following
    // previous-batch links, applying the identical tests.
    // Batch pages are fetched read-only, one batch at a time;
    // the caller holds its operation ticket for the whole
    // stream, which is what keeps the pages from being reused
    // mid-walk (01 section 5.2).
    std::expected<WalkResult, ErrorState> walk_batches(
        Tree& tree, PageId batch_head, TxId self,
        std::uint64_t snapshot) const;

    DbInner& inner_;
};

}  // namespace jomodb
