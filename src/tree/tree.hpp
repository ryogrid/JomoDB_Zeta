#pragma once

// B-link tree layer (03-b-link-tree.md): point lookup, insert,
// erase and range scan over the buffer pool, following the latch
// protocol of 03 sections 3 and 6 (coupled descent, shared latches
// on ancestors, the exclusive latch only on the target leaf or the
// separator-posting node, root changes only through the DbInner
// root latch).
//
// Leaf cells are MVCC versions (design-mvcc/01 section 3): all
// versions of a key are consecutive cells in one leaf, newest
// first, each carrying its creator/deleter transaction IDs. The
// in-leaf cells are only the newest SEGMENT of the key's logical
// chain: when a group-growing operation would push the segment
// past the placement budget of 01 section 3.4, the segment's
// oldest versions spill into an overflow batch (a version
// chain), linked from the segment's oldest cell. This layer owns
// the chain mechanics — locating a key's chain, inserting a
// version at its head, rewriting a version's value in place,
// marking and unmarking the head's deleter field, removing a
// version (in the leaf, or in a batch, by the batch copy of 01
// section 3.4) — and reports every page change through a
// PageChangeSink for physiological WAL logging. Visibility (which
// version a snapshot sees) is the version store's business
// (tx/version_store.hpp); the writer's-view rules of 01 section
// 5.3 are applied by the transaction layer, which holds the key
// lock that makes the chain head stable. The two exceptions are
// put()/erase() below: the latest-state convenience form the
// tree's own test suite drives (a single fictitious writer, so
// the writer's view collapses to "the head is mine or
// committed").
//
// Keys and values past the inline thresholds live in overflow
// chains (design-mvcc/06; tree/overflow_chain.hpp): a long key
// stores a 64-byte prefix in its cells plus a shared key chain,
// a long value a per-version value chain, and separators are
// shortened prefixes under the relaxed invariant of 06 section
// 4.1. Every comparison in this layer goes through the chain
// module's descriptor primitive, so a prefix comparison never
// decides what only the full string can (06 section 4.4).
//
// Operations validate their arguments exactly as the public API
// will (07-public-api.md): keys are non-empty arbitrary byte
// strings (06 section 9 — no UTF-8 condition); the configured
// size limits are the transaction layer's to enforce, since
// they are configuration, not format.

#include <cstddef>
#include <cstdint>
#include <functional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

#include "storage/buffer_pool.hpp"
#include "core/db_inner.hpp"
#include "jomodb/jomodb.hpp"
#include "storage/page.hpp"
#include "tree/overflow_chain.hpp"
#include "tree/page_change_sink.hpp"

namespace jomodb {

// A key parameter of the public API shape (07-public-api.md;
// 02 section 4): non-empty unless `allow_empty` (the open scan
// bounds of decision D6). Keys are arbitrary byte strings
// (design-mvcc/06 section 9 — no UTF-8 condition, no format
// length cap; the configured limits are enforced by the
// transaction layer). Shared by the tree layer and the
// transaction layer, which must reject the same arguments
// before taking any lock.
std::expected<void, ErrorState> validate_key_arg(std::string_view key, bool allow_empty);

class Tree {
  public:
    explicit Tree(DbInner& inner) : inner_(inner), chains_(inner) {}

    // The overflow-chain module this tree's cells reference
    // (design-mvcc/06): exposed because the transaction layer
    // and the version store create, read and free chains
    // through the same instance.
    OverflowChains& chains() { return chains_; }

    // One version of a key, copied out of its leaf: the value
    // bytes stored in the cell (the whole value when
    // value_chain_head is 0, empty when the value lives in its
    // overflow chain), the value's total length and chain head,
    // and the creator/deleter IDs the visibility rules resolve
    // through the status table.
    struct VersionInfo {
        std::vector<std::byte> value;
        std::uint64_t value_length = 0;
        PageId value_chain_head = 0;
        TxId creator = 0;
        TxId deleter = 0;
        // The spill-batch link of 01 section 3.4, copied from
        // the cell: meaningful only on the LAST VersionInfo of
        // an in-leaf segment (the group's oldest cell), where
        // it names the newest spill batch; 0 elsewhere and
        // when the group has never spilled. The version store
        // continues an undecided visibility walk from it.
        PageId version_chain_head = 0;

        // The version's value representation in owned form.
        ValueData value_data() const {
            return ValueData{value, value_length, value_chain_head};
        }
    };

    struct Entry {
        std::string key;
        std::vector<std::byte> value;
    };

    // Visits the version chain of `key` (newest first) under the
    // leaf's read latch: the chain is copied out and handed to
    // `visit` while the latch is held, which is the evaluation
    // point design-mvcc/01 section 5.1 prescribes. An absent key
    // visits an empty chain.
    using ChainVisitor =
        std::function<void(const std::vector<VersionInfo>& chain)>;
    std::expected<void, ErrorState> visit_chain(std::string_view key,
                                                const ChainVisitor& visit);

    // The chain-walking range scan: for each key in
    // [start, end), `visit` is called once with the key and its
    // whole version chain (newest first), under the leaf's read
    // latch, in ascending key order, with latch coupling exactly
    // as 03 section 8 prescribes. `visit` returns false to stop
    // early. The result is ok(true) if the scan reached the end
    // of the range, ok(false) if the visitor stopped it. An
    // empty `start` means "from the first key"; an empty `end`
    // means "to the end of the tree" (decision D6); start >= end
    // (both non-empty) visits nothing and succeeds.
    using ScanChainsVisitor =
        std::function<bool(std::string_view key,
                           const std::vector<VersionInfo>& chain)>;
    std::expected<bool, ErrorState> scan_chains(std::string_view start,
                                                std::string_view end,
                                                const ScanChainsVisitor& visit);

    // The chain head's state, read under the leaf's read latch:
    // whether a chain exists, its head's creator/deleter, the
    // head's value representation (stored bytes plus chain
    // head — the caller materialises through chains() when it
    // needs the bytes), and the key's own descriptor fields
    // (total length, chain head, stored prefix), which the
    // insert path needs to reuse the key's existing chain for a
    // new version and to convert an inline head (design-mvcc/06
    // sections 3.2 and 3.4). The transaction layer reads this
    // under the key's exclusive lock, which makes the head
    // stable for it (design-mvcc/01 section 5.3): it decides
    // the write-set entry from the answer, then applies the
    // matching primitive below.
    struct HeadState {
        bool exists = false;
        TxId creator = 0;
        TxId deleter = 0;
        std::optional<ValueData> value;
        std::uint64_t key_length = 0;
        PageId key_chain_head = 0;
        std::vector<std::byte> key_stored;
    };
    std::expected<HeadState, ErrorState> head_state(std::string_view key);

    // ---- Writer primitives (01 section 5.3) -------------------
    // Each descends to the leaf in write mode, snapshots it, and
    // reports every modified page to `sink` (the transaction
    // layer's physiological WAL capture). The caller holds the
    // key's exclusive lock; the primitives trust the head state
    // the caller derived from head_state() and re-derive the
    // chain position under the write latch.

    // Inserts a new version cell at the head of `key`'s chain
    // with creator `creator` (the chain's previous head, if any,
    // becomes the next link, untouched). The version's value is
    // given in representation form (design-mvcc/06 section 3.1):
    // stored bytes plus the value chain head the caller already
    // created (0 for an inline value). `key_chain_head` is the
    // key's overflow chain when the caller created one for a
    // brand-new long key; when the key already has cells in the
    // tree, their chain head wins and this argument is ignored
    // (all version cells of a key share one key descriptor, 06
    // section 3.2). Splits if the leaf cannot hold the cell; a
    // split point is never chosen inside a chain (01 section
    // 3.1). If the insert would grow the group past the spill
    // budget, the spill of 01 section 3.4 runs first, inside
    // the same latch hold: the group's oldest versions move
    // into one new batch (published through `sink` before the
    // leaf change, per the chain-staging rule), and the insert
    // then proceeds against the reduced segment.
    std::expected<void, ErrorState> insert_version(
        std::string_view key, const ValueData& value, PageId key_chain_head,
        TxId creator, PageChangeSink& sink);
    // Rewrites the value representation of the version whose
    // creator is `creator`, in place when the version sits in
    // the leaf (the cell keeps its slot; the chain does not
    // grow). This is both the forward in-place overwrite of 01
    // section 5.3 (creator = the writer itself) and the undo
    // of such an overwrite (the caller passes the
    // representation to restore — including the conversion
    // undo of 06 section 3.4, which restores an inline
    // representation over a chained one). Splits if the
    // rewritten cell outgrows the leaf; spills first (01
    // section 3.4) if the rewrite would grow the group past
    // the budget. A version that sits in a spill batch — an
    // undo target a later insert spilled — is rewritten by the
    // batch copy of 01 section 3.4 instead. Error::Corrupt if
    // no version of the chain, in leaf or batch, names
    // `creator` — an internal invariant, unreachable when the
    // caller holds the key lock (or, in recovery, walks the
    // chain in undo order).
    std::expected<void, ErrorState> rewrite_version_value(
        std::string_view key, TxId creator, const ValueData& value,
        PageChangeSink& sink);
    // Sets the chain head's deleter field to `deleter` (01
    // section 5.3's Delete: it only ever marks). The head is
    // always an in-leaf cell (01 section 3.1), so this never
    // reaches into a batch. Error::NotFound if the key has no
    // chain.
    std::expected<void, ErrorState> mark_head_deleted(
        std::string_view key, TxId deleter, PageChangeSink& sink);
    // Removes the version whose creator is `creator`, wherever
    // it sits in the logical chain (the undo of an insert:
    // runtime rollback and recovery). A version in the leaf is
    // removed physiologically; a version in a spill batch is
    // removed by the batch copy of 01 section 3.4. Returns
    // false — changing nothing — if no version of the chain
    // names `creator`: the desired end state already holds (the
    // forward insert never landed, or an earlier undo removed
    // it), which is completion, not an error.
    std::expected<bool, ErrorState> erase_version(std::string_view key,
                                                  TxId creator,
                                                  PageChangeSink& sink);
    // Clears the deleter field of the version that names
    // `deleter`, in the leaf or in a batch (the undo of a
    // Delete mark; a batch-resident mark is cleared by batch
    // copy). Returns false, changing nothing, if no version
    // names it.
    std::expected<bool, ErrorState> clear_deleter(std::string_view key,
                                                  TxId deleter,
                                                  PageChangeSink& sink);

    // ---- Latest-state convenience form ------------------------
    // The head-of-chain view with no status table: a key is
    // present iff its head's deleter is 0, with the head's value.
    // This is what the tree's own test suite (and the concurrency
    // suite's post-recovery comparison) drives; the database's
    // real read path is the version store's snapshot evaluation.

    // The head version's value, or Error::NotFound.
    std::expected<std::vector<std::byte>, ErrorState> get_latest(
        std::string_view key);
    // All live head versions with start <= key < end, ascending.
    std::expected<std::vector<Entry>, ErrorState> scan_latest(
        std::string_view start, std::string_view end);
    // The writer's view of 01 section 5.3 for a single writer
    // `self` (which must hold the key lock, or be the only
    // writer): overwrite own live head in place; otherwise
    // insert a new head version with creator `self`.
    std::expected<void, ErrorState> put(std::string_view key,
                     std::span<const std::byte> value, TxId self,
                     PageChangeSink& sink);
    // Marks the head deleted by `self`; Error::NotFound per the
    // delete rows of 01 section 5.3 (no chain, or the head is
    // already deleted in the latest state).
    std::expected<void, ErrorState> erase(std::string_view key, TxId self,
                                          PageChangeSink& sink);

    // ---- Vacuum's structural primitive (design-mvcc/05
    // section 5.4) ---------------------------------------------
    // The outcome of unlink_empty_leaf: whether the splice
    // happened, and the overflow chain heads the splice
    // orphaned — the erased separator's key chain, and the
    // unlinked leaf's high-key chain WHEN NO PREDECESSOR
    // ADOPTED IT (a predecessor takes over the leaf's high key
    // and its chain with its extended range; only the tree's
    // leftmost leaf leaves its high-key chain behind). The
    // caller (vacuum) frees the orphans only after the splice's
    // records are logged, per 06 section 5.4's
    // reference-removal-first order; the tree itself frees
    // nothing here.
    struct UnlinkResult {
        bool unlinked = false;
        PageId separator_chain_head = kNoPage;
        PageId high_key_chain_head = kNoPage;
    };
    // Unlinks the empty leaf `leaf` from the tree: the
    // preceding leaf's right link is spliced past it (when a
    // preceding leaf exists — an unlinked leftmost leaf has
    // none) and the parent drops the child, either by erasing
    // the separator slot that bounded the leaf or, for a
    // leftmost child, by promoting its right sibling to
    // leftmost and erasing that sibling's separator slot. The
    // changed pages (parent, and the preceding leaf when it
    // changes) are reported through `sink` as structural
    // changes, so the caller logs them in its own (tx-0)
    // context; closing the nested top action with a dummy CLR
    // is also the caller's, as is quarantining the freed page.
    // The leaf is unlinked only when, re-verified under the
    // write latches, it is still an empty leaf named by the
    // parent the search found, the preceding leaf still points
    // at it, and the parent keeps at least one child
    // afterwards; any mismatch (or the leaf being the root, or
    // no longer empty) yields unlinked=false, not an error —
    // the caller simply retries on a later round. Latch order
    // is parent, preceding leaf, leaf: the order 05 section
    // 5.3 names (no other tree path latches two leaves while
    // holding their parent, and descents never latch a parent
    // below a leaf, so the order cannot cycle).
    std::expected<UnlinkResult, ErrorState> unlink_empty_leaf(
        PageId leaf, PageChangeSink& sink);

    // Cell sequences as owned data, used by the split machinery
    // (public only so the implementation's file-local helpers can
    // name them; not part of the tree's operation surface). A
    // leaf cell's full format state rides along (design-mvcc/06
    // section 3.1): the stored key/value bytes, their total
    // lengths, the chain heads (0 until overflow storage lands),
    // and the creator/deleter IDs.
    struct LeafData {
        std::vector<std::byte> key;
        std::vector<std::byte> value;
        std::uint64_t key_length = 0;
        std::uint64_t value_length = 0;
        PageId key_chain_head = 0;
        PageId value_chain_head = 0;
        TxId creator = 0;
        TxId deleter = 0;
        // The group's spill-batch link (01 section 3.4): only
        // the group's oldest cell's value is meaningful, and
        // the split machinery carries it with the cell, so the
        // link follows the segment wherever a split lands it.
        PageId version_chain_head = 0;
    };
    // A separator cell as owned data (design-mvcc/06 section
    // 4.2): the stored separator bytes, the separator string's
    // total length, its chain head, and the child it routes to.
    struct SepData {
        std::vector<std::byte> key;
        std::uint64_t key_length = 0;
        PageId key_chain_head = 0;
        PageId child = 0;

        KeyDescriptor descriptor() const {
            return KeyDescriptor{key, key_length, key_chain_head};
        }
    };

  private:

    // The common descent of 03 section 3, generalized: it stops at
    // the first page whose level is `stop_level` (0 = leaf) after
    // the move-right rule has settled, coupled throughout, with the
    // final page latched in `leaf_mode` (reached shared, then
    // re-fetched exclusively if leaf_mode asks for it, re-checking
    // the high key). Ancestors are always latched shared.
    std::expected<PageGuard, ErrorState> locate(std::span<const std::byte> key, bool has_key,
                             std::uint16_t stop_level, LatchMode leaf_mode);

    // The two leaf mutations the writer primitives share, on an
    // already write-latched leaf whose before-image `before` was
    // snapshotted before any modification. insert_here places a
    // new cell for `key` at its chain-head position (the
    // lower-bound slot), splitting with the merged sequence when
    // it does not fit; rewrite_here replaces the value of the
    // cell at `slot`, in place when the page can hold the result
    // and by a merged split otherwise. Both consume the guard
    // when they split (the split machinery unlatches before
    // posting separators).
    std::expected<void, ErrorState> insert_here(
        PageGuard guard, const PageImage& before, std::string_view key,
        const LeafData& cell, PageChangeSink& sink);
    std::expected<void, ErrorState> rewrite_here(
        PageGuard guard, const PageImage& before, std::size_t slot,
        const ValueData& value, PageChangeSink& sink);

    // The spill of 01 section 3.4, evaluated by insert_version
    // and rewrite_version_value on the write-latched leaf
    // `guard` (whose before-image is `before`) BEFORE their own
    // change: when the group of slots [begin, end) — plus the
    // pending change of `growth` bytes (the incoming cell's
    // total for an insert; the target cell's size delta for a
    // rewrite) — would exceed the high mark, the group's
    // oldest spillable versions move into one new batch until
    // the group is at most the low mark or nothing spillable
    // remains. `protected_slot` is the one slot that may never
    // spill (a rewrite's head: pass `begin` for a rewrite,
    // `end` — no slot — for an insert, whose incoming cell
    // becomes the head). The batch is published through `sink`
    // before the leaf is touched (the chain-staging rule); the
    // leaf change itself is NOT reported here — it rides the
    // caller's own data-page report, which uses `before`. On
    // return, `*spilled_through` (when given) names the first
    // slot still in the leaf: slots [*spilled_through, end)
    // were moved, and the leaf's cells have shifted accordingly
    // (the caller re-derives positions). `*batch_head_out`
    // (when given) receives the new batch's head, 0 when no
    // spill happened; an insert whose spill emptied the segment
    // (spilled_through == begin) needs it, because no cell
    // remains to hold the link and the incoming cell must
    // carry it instead. A write failure frees the partial
    // batch and fails the whole operation: no spill has
    // happened.
    std::expected<void, ErrorState> spill_group_if_needed(
        PageGuard& guard, std::size_t begin, std::size_t end,
        std::size_t protected_slot, std::ptrdiff_t growth,
        PageChangeSink& sink, std::size_t* spilled_through,
        PageId* batch_head_out);
    // The batch copy of 01 section 3.4, shared by the three
    // compensation primitives: the target version sits in the
    // batch `batch_head`, whose inbound link is held either by
    // the leaf guard's group tail cell at `leaf_tail_slot`
    // (when `inbound_batch` is 0) or by the first page of the
    // newer batch `inbound_batch`. `apply` transforms the
    // batch's records into the copy's records (dropping or
    // editing the target's record) and reports through its
    // `found` out-parameter whether the target was there. The
    // copy is published by PageImage through `sink`; the
    // inbound link is switched by a system PageRewrite
    // (sink.page_rewrite — of the leaf guard, whose tail field
    // is set first, or of the inbound batch's first page,
    // fetched and latched here); and the old batch's pages are
    // quarantined through the operation epoch (05 section
    // 5.3). An emptied copy is not written at all: the inbound
    // link takes the old batch's previous-batch value instead.
    // Returns false when no record of the batch matches — the
    // target is not in this batch after all.
    using BatchTransform = std::function<std::vector<VersionRecord>(
        const std::vector<VersionRecord>& records, bool& found)>;
    std::expected<bool, ErrorState> batch_copy_compensate(
        PageGuard& leaf_guard, std::size_t leaf_tail_slot,
        PageId inbound_batch, PageId batch_head,
        const BatchTransform& apply, PageChangeSink& sink);
    // Searches the batch list behind the group whose tail cell
    // (at `tail_slot` in the write-latched leaf view) carries
    // the version chain head, newest batch first, for a record
    // `pred` accepts, and compensates it by batch copy (see
    // batch_copy_compensate). Returns true when a record was
    // compensated, false when no batch record matches.
    using BatchPredicate =
        std::function<bool(const VersionRecord& record)>;
    std::expected<bool, ErrorState> compensate_in_batches(
        PageGuard& leaf_guard, const TreePage& view,
        std::size_t tail_slot, const BatchPredicate& pred,
        const BatchTransform& apply, PageChangeSink& sink);

    // Splits the write-latched leaf `leaf` so that it holds the
    // merged cell sequence `merged` (its current cells plus the
    // triggering cell, in key order), then posts the separator.
    // `leaf` is consumed (both split pages are unlatched before the
    // posting re-descent begins). `leaf_before` is the leaf's
    // before-image, snapshotted by put() before any modification.
    std::expected<void, ErrorState> split_leaf(PageGuard leaf,
                            const std::vector<LeafData>& merged,
                            const PageImage& leaf_before,
                            PageChangeSink& sink);
    // The multi-page form of split_leaf, used when no two-way
    // split position fits: `merged` is partitioned into the groups
    // delimited by `starts` (group g = merged[starts[g],
    // starts[g + 1])), one page per group, chained by right links,
    // with one separator posted per new page.
    std::expected<void, ErrorState> split_leaf_chain(PageGuard leaf,
                                  const std::vector<LeafData>& merged,
                                  const std::vector<std::size_t>& starts,
                                  const KeyDescriptor& old_high,
                                  PageId old_right, const PageImage& leaf_before,
                                  PageChangeSink& sink);
    // Splits the write-latched internal node `node` at `level` so
    // that it holds the merged separator sequence `merged`, then
    // posts the separator that moves up. `node_before` is the
    // node's before-image from post_separator().
    std::expected<void, ErrorState> split_internal(PageGuard node,
                                const std::vector<SepData>& merged,
                                PageId leftmost_child, std::uint16_t level,
                                const PageImage& node_before,
                                PageChangeSink& sink);
    // The multi-page form of split_internal: `starts` delimits
    // separator groups as in the partition function (group g =
    // merged[starts[g], starts[g + 1] - 1); the separator at
    // starts[g + 1] - 1 moves up between groups g and g + 1).
    std::expected<void, ErrorState> split_internal_chain(PageGuard node,
                                      const std::vector<SepData>& merged,
                                      PageId leftmost_child,
                                      std::uint16_t level,
                                      const std::vector<std::size_t>& starts,
                                      const KeyDescriptor& old_high,
                                      PageId old_right,
                                      const PageImage& node_before,
                                      PageChangeSink& sink);
    // Posts the separator (split_key -> new_page) for the node
    // `split_page` that split at `split_level` (03 section 5,
    // step 4): by root installation if that node is still the root,
    // otherwise by a coupled re-descent to its parent. The
    // separator arrives as a full descriptor (design-mvcc/06
    // section 4.3): its stored bytes and, when it is chained, a
    // chain the poster takes ownership of.
    std::expected<void, ErrorState> post_separator(SepData separator,
                                PageId new_page, PageId split_page,
                                std::uint16_t split_level,
                                PageChangeSink& sink);
    // Prepares a new root above `split_page` and installs it via
    // the root latch. Returns ok(true) if installed, ok(false) if
    // the root changed meanwhile (the prepared page is then
    // unreachable, exactly as 03 section 5 prescribes).
    std::expected<bool, ErrorState> install_root(const SepData& separator,
                              PageId new_page, PageId split_page,
                              std::uint16_t split_level,
                              PageChangeSink& sink);

    DbInner& inner_;
    OverflowChains chains_;
};

}  // namespace jomodb
