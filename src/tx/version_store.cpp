// Version store: snapshot reads over the tree's version chains
// (design-mvcc/01 sections 4–5). The two status questions the
// visibility walk asks — "did this creator commit at or before
// my snapshot?" and "does this deleter's delete apply to my
// snapshot?" — are answered by DbInner's status table, whose
// "unknown" answer reads as committed at sequence 0 (01 section
// 4.3): sound because outcomes are dropped only below the
// vacuum horizon, and because recovery leaves behind only
// committed transactions' versions (01 section 8), which the
// fresh table at open has never heard of.
//
// The walk runs over the key's LOGICAL chain (01 section 5.1):
// the in-leaf segment under the leaf's read latch, then — only
// if the segment leaves the walk undecided — the spill batches
// behind it, streamed batch by batch with the identical tests.
// A batch's records are immutable and a batch leaves the chain
// only through the operation-epoch quarantine, so a walk that
// holds its operation ticket from the descent until the stream
// ends reads a consistent chain (01 section 5.2).

#include "tx/version_store.hpp"

#include <type_traits>
#include <utility>

#include "core/db_inner.hpp"

namespace jomodb {
namespace {

// Whether transaction `tx`'s commit is visible at snapshot
// `snapshot`: it committed with csn <= snapshot, or it is
// unknown (committed at 0, at or below every snapshot). Active
// and aborted transactions never published a commit.
bool committed_by(const DbInner& inner, TxId tx, std::uint64_t snapshot) {
    const TxStatus status = inner.status_of(tx);
    switch (status.kind) {
        case TxStatus::Kind::kUnknown:
            return true;  // committed at sequence 0 (01 section 4.3)
        case TxStatus::Kind::kCommitted:
            return status.commit_sequence <= snapshot;
        case TxStatus::Kind::kActive:
        case TxStatus::Kind::kAborted:
            return false;
    }
    return false;
}

// The value representation a walked version presents: an
// in-leaf VersionInfo builds it from its fields; a batch
// VersionRecord already holds it.
template <typename Version>
ValueData representation_of(const Version& version) {
    if constexpr (std::is_same_v<Version, Tree::VersionInfo>) {
        return version.value_data();
    } else {
        return version.value;
    }
}

}  // namespace

template <typename Version>
VersionStore::WalkResult VersionStore::walk_segment(
    const std::vector<Version>& segment, TxId self,
    std::uint64_t snapshot) const {
    for (const Version& version : segment) {
        // Self-delete, evaluated before the creator test: when
        // the reader itself deleted this version, the key is
        // absent for the reader and the walk stops (01 section
        // 5.1) — even when the version's creator is not visible
        // to the reader's snapshot. That is exactly the
        // interposed head of section 2: the delete was applied
        // to the newest version standing, not to the newest
        // version the snapshot can see, so the reader must not
        // fall back to an older version its snapshot does see.
        // (The deleter != 0 guard keeps the self == 0
        // inspection reader — recovery's and the checker's —
        // from reading every unmarked version as self-deleted.)
        if (version.deleter != 0 && version.deleter == self) {
            return WalkResult{WalkOutcome::kAbsent, {}};
        }
        // Creator test (01 section 5.1): own version, or a
        // creator committed at or before the snapshot. Anything
        // else — active, aborted, committed later — is not
        // visible; keep walking the chain.
        if (version.creator != self &&
            !committed_by(inner_, version.creator, snapshot)) {
            continue;
        }
        // Deleter test: no mark, or a mark that does not apply
        // to this snapshot (the deleter is still active, aborted,
        // or committed after the snapshot) — the version stands.
        // (The deleter == self case is the hoisted check above.)
        if (version.deleter == 0) {
            return WalkResult{WalkOutcome::kVisible,
                              representation_of(version)};
        }
        if (committed_by(inner_, version.deleter, snapshot)) {
            // Deleted as of the snapshot: absent, and the walk
            // stops — no older version can be visible either,
            // because the delete was applied to the newest
            // version standing at its time.
            return WalkResult{WalkOutcome::kAbsent, {}};
        }
        return WalkResult{WalkOutcome::kVisible,
                          representation_of(version)};
    }
    // The segment ran out with every version skipped: the walk
    // is undecided, not absent — an older segment, when the key
    // has one, continues it.
    return WalkResult{WalkOutcome::kUndecided, {}};
}

std::expected<VersionStore::WalkResult, ErrorState>
VersionStore::walk_batches(Tree& tree, PageId batch_head,
                           TxId self, std::uint64_t snapshot) const {
    // The walk terminates because a sound chain's
    // previous-batch links always point to a strictly older
    // batch — every batch head is a distinct page, so a chain
    // has at most one batch per page in the database. The
    // bound below turns that invariant into a check: a
    // corrupt file whose links cycle (or repeat a page) fails
    // with Corrupt instead of looping forever. The page count
    // can only grow while a walk runs, which loosens the
    // bound, never tightens it.
    const std::uint64_t bound = inner_.page_count();
    std::uint64_t visited = 0;
    PageId head = batch_head;
    while (head != 0) {
        if (++visited > bound) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        auto batch = tree.chains().read_batch(head);
        if (!batch) return std::unexpected(batch.error());
        WalkResult result =
            walk_segment(batch.value().records, self, snapshot);
        if (result.outcome != WalkOutcome::kUndecided) return result;
        head = batch.value().previous_batch_head;
    }
    return WalkResult{WalkOutcome::kAbsent, {}};  // chain exhausted
}

std::expected<std::optional<ValueData>, ErrorState> VersionStore::resolve(
    TxId self, std::uint64_t snapshot, std::string_view key) {
    Tree tree(inner_);
    // The operation ticket is taken here, before the descent,
    // and held until any batch streaming ends (01 section
    // 5.2): visit_chain takes its own ticket for the descent,
    // but the stream below runs after it returns, so this read
    // holds one of its own across both. (Tickets nest freely.)
    auto op_ticket = inner_.begin_op_ticket();
    std::optional<WalkResult> result;
    PageId batch_head = 0;
    auto visited = tree.visit_chain(
        key, [&](const std::vector<Tree::VersionInfo>& chain) {
            result = walk_segment(chain, self, snapshot);
            if (result->outcome == WalkOutcome::kUndecided &&
                !chain.empty()) {
                // Copy the spill link out under the latch; the
                // stream itself runs after it is released.
                batch_head = chain.back().version_chain_head;
            }
        });
    if (!visited) {
        return std::unexpected(visited.error());
    }
    if (result->outcome == WalkOutcome::kUndecided && batch_head != 0) {
        auto streamed = walk_batches(tree, batch_head, self, snapshot);
        if (!streamed) return std::unexpected(streamed.error());
        result = streamed.value();
    }
    if (result->outcome != WalkOutcome::kVisible) return std::nullopt;
    return result->value;
}

std::expected<std::optional<std::vector<std::byte>>, ErrorState>
VersionStore::get(TxId self, std::uint64_t snapshot, std::string_view key) {
    auto resolved = resolve(self, snapshot, key);
    if (!resolved) return std::unexpected(resolved.error());
    if (!resolved.value()) return std::nullopt;
    const ValueData& visible = resolved.value().value();
    if (visible.chain_head == 0) return visible.stored;
    // The visible version's value lives in its overflow chain:
    // materialise it now, after the leaf latch's evaluation
    // point (the chain is write-once, so its bytes are stable).
    // Get returns the full value by API design (design-mvcc/06
    // section 5.5) — this is the one place a whole value is
    // assembled.
    Tree tree(inner_);
    return tree.chains().read_chain(visible.chain_head,
                                    visible.total_length,
                                    kChainKindValue);
}

std::expected<std::optional<VersionStore::VisibleEntry>, ErrorState>
VersionStore::scan_first_visible(TxId self, std::uint64_t snapshot,
                                 std::string_view lower, bool exclude_lower,
                                 std::string_view end) {
    Tree tree(inner_);
    // The scan_range visitor's resolution, stopped at the
    // first visible key: representations are evaluated under
    // the leaves' latches (the evaluation point), with an
    // undecided key's batches streamed inside the visit under
    // the scan's own operation ticket, exactly as scan_range
    // does (01 section 5.2).
    std::optional<VisibleEntry> hit;
    std::optional<ErrorState> stream_error;
    auto done = tree.scan_chains(
        lower, end,
        [&](std::string_view key,
            const std::vector<Tree::VersionInfo>& chain) {
            if (exclude_lower && key == lower) return true;
            WalkResult result = walk_segment(chain, self, snapshot);
            if (result.outcome == WalkOutcome::kUndecided &&
                !chain.empty() &&
                chain.back().version_chain_head != 0) {
                auto streamed = walk_batches(
                    tree, chain.back().version_chain_head, self, snapshot);
                if (!streamed) {
                    stream_error = streamed.error();
                    return false;  // stop the scan: propagate below
                }
                result = streamed.value();
            }
            if (result.outcome == WalkOutcome::kVisible) {
                hit = VisibleEntry{std::string(key),
                                   std::move(result.value)};
                return false;  // positioned: stop the scan
            }
            return true;
        });
    if (!done) return std::unexpected(done.error());
    if (stream_error) return std::unexpected(stream_error.value());
    return hit;
}

std::expected<std::vector<Entry>, ErrorState> VersionStore::scan_range(
    TxId self, std::uint64_t snapshot, std::string_view start,
    std::string_view end) {
    Tree tree(inner_);
    // The scan collects representations under the leaves'
    // latches (the evaluation point), then materialises the
    // chained values after the scan: chain pages are write-once,
    // so the bytes cannot change in between. A key whose
    // in-leaf segment leaves the walk undecided is streamed
    // from its batches INSIDE the visit, under the leaf's read
    // latch — the scan's own operation ticket (taken by
    // scan_chains) covers the stream, and fetching the batch
    // pages read-latched here follows the precedent of
    // materialising key chains under the latch in the tree's
    // scan (01 section 5.2's streaming safety is about page
    // reuse, which the ticket governs, not about the latch).
    std::vector<std::pair<std::string, ValueData>> visible;
    std::optional<ErrorState> stream_error;
    auto done = tree.scan_chains(
        start, end,
        [&](std::string_view key,
            const std::vector<Tree::VersionInfo>& chain) {
            WalkResult result = walk_segment(chain, self, snapshot);
            if (result.outcome == WalkOutcome::kUndecided &&
                !chain.empty() &&
                chain.back().version_chain_head != 0) {
                auto streamed = walk_batches(
                    tree, chain.back().version_chain_head, self, snapshot);
                if (!streamed) {
                    stream_error = streamed.error();
                    return false;  // stop the scan: propagate below
                }
                result = streamed.value();
            }
            if (result.outcome == WalkOutcome::kVisible) {
                visible.emplace_back(std::string(key),
                                     std::move(result.value));
            }
            return true;
        });
    if (!done) return std::unexpected(done.error());
    if (stream_error) return std::unexpected(stream_error.value());
    std::vector<Entry> out;
    out.reserve(visible.size());
    for (auto& [key, value] : visible) {
        if (value.chain_head != 0) {
            auto bytes = tree.chains().read_chain(value.chain_head,
                                                  value.total_length,
                                                  kChainKindValue);
            if (!bytes) return std::unexpected(bytes.error());
            value.stored = std::move(bytes).value();
        }
        out.push_back(Entry{std::move(key), std::move(value.stored)});
    }
    return out;
}

}  // namespace jomodb
