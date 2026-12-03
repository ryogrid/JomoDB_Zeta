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

#include "tx/version_store.hpp"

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

}  // namespace

std::optional<ValueData> VersionStore::visible_value(
    const std::vector<Tree::VersionInfo>& chain, TxId self,
    std::uint64_t snapshot) const {
    for (const Tree::VersionInfo& version : chain) {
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
        if (version.deleter == 0) return version.value_data();
        if (version.deleter == self) {
            // The reader deleted the key itself: absent until it
            // writes the key again, and the walk stops (01
            // section 5.1).
            return std::nullopt;
        }
        if (committed_by(inner_, version.deleter, snapshot)) {
            // Deleted as of the snapshot: absent, and the walk
            // stops — no older version can be visible either,
            // because the delete was applied to the newest
            // version standing at its time.
            return std::nullopt;
        }
        return version.value_data();
    }
    return std::nullopt;  // end of the chain: absent
}

std::expected<std::optional<std::vector<std::byte>>, ErrorState>
VersionStore::get(TxId self, std::uint64_t snapshot, std::string_view key) {
    Tree tree(inner_);
    std::optional<ValueData> visible;
    auto visited = tree.visit_chain(
        key, [&](const std::vector<Tree::VersionInfo>& chain) {
            visible = visible_value(chain, self, snapshot);
        });
    if (!visited) {
        return std::unexpected(visited.error());
    }
    if (!visible) return std::nullopt;
    if (visible->chain_head == 0) return visible->stored;
    // The visible version's value lives in its overflow chain:
    // materialise it now, after the leaf latch's evaluation
    // point (the chain is write-once, so its bytes are stable).
    // Get returns the full value by API design (design-mvcc/06
    // section 5.5) — this is the one place a whole value is
    // assembled.
    return tree.chains().read_chain(visible->chain_head,
                                    visible->total_length,
                                    kChainKindValue);
}

std::expected<std::vector<Entry>, ErrorState> VersionStore::scan_range(
    TxId self, std::uint64_t snapshot, std::string_view start,
    std::string_view end) {
    Tree tree(inner_);
    // The scan collects representations under the leaves'
    // latches (the evaluation point), then materialises the
    // chained values after the scan: chain pages are write-once,
    // so the bytes cannot change in between.
    std::vector<std::pair<std::string, ValueData>> visible;
    auto done = tree.scan_chains(
        start, end,
        [&](std::string_view key,
            const std::vector<Tree::VersionInfo>& chain) {
            if (auto value = visible_value(chain, self, snapshot)) {
                visible.emplace_back(std::string(key),
                                     std::move(value).value());
            }
            return true;
        });
    if (!done) return std::unexpected(done.error());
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
