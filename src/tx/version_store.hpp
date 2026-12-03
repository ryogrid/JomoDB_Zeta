#pragma once

// Version store (design-mvcc/01 section 3.1): the logical layer
// over the tree's in-page version chains. Given a key and a
// snapshot, it locates the key's cell chain in its leaf (through
// the tree's chain visits, under the leaf's read latch) and
// evaluates visibility per 01 section 5.1, resolving
// creator/deleter transaction IDs through DbInner's status
// table. Reads take no key locks and never block on a writer
// (01 sections 2 and 6); the write side lives in the tree's
// writer primitives plus the transaction layer, which holds the
// key locks.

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
    // The visibility walk of 01 section 5.1 over one key's chain
    // (newest first): the visible version's value REPRESENTATION
    // (design-mvcc/06 section 3.1 — stored bytes plus chain
    // head; the caller materialises the chain, which must happen
    // outside the leaf latch's evaluation point), or nullopt
    // for "absent for this reader" (a deleter-reject or the end
    // of the chain).
    std::optional<ValueData> visible_value(
        const std::vector<Tree::VersionInfo>& chain, TxId self,
        std::uint64_t snapshot) const;

    DbInner& inner_;
};

}  // namespace jomodb
