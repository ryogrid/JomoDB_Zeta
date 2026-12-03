#include "tree/tree.hpp"

#include <algorithm>
#include <cstring>
#include <optional>
#include <utility>

namespace jomodb {
namespace {

// ------------------------------------------------------------------
// Byte-string helpers. Keys are compared as raw byte strings
// (02 section 4): lexicographic over unsigned bytes.
// ------------------------------------------------------------------

std::span<const std::byte> as_bytes(std::string_view s) {
    return {reinterpret_cast<const std::byte*>(s.data()), s.size()};
}

std::span<const std::byte> as_bytes(const std::vector<std::byte>& v) {
    return {v.data(), v.size()};
}

std::vector<std::byte> to_bytes(std::span<const std::byte> s) {
    return {s.begin(), s.end()};
}

int compare_bytes(std::span<const std::byte> a,
                  std::span<const std::byte> b) {
    const std::size_t n = std::min(a.size(), b.size());
    if (n > 0) {
        const int r = std::memcmp(a.data(), b.data(), n);
        if (r != 0) return r;
    }
    if (a.size() < b.size()) return -1;
    if (a.size() > b.size()) return 1;
    return 0;
}

// ------------------------------------------------------------------
// Argument validation (07-public-api.md; 02 section 4).
// ------------------------------------------------------------------

// A key parameter: non-empty, and nothing else. Keys are
// arbitrary byte strings (design-mvcc/06 section 9): no UTF-8
// condition, and no format length cap — the configured
// storage.max_key_bytes limit is the transaction layer's to
// enforce, because it is configuration, not format. (Scan
// bounds pass allow_empty for the open-bound convention of
// decision D6.)
std::expected<void, ErrorState> validate_key(std::string_view key,
                                             bool allow_empty) {
    if (key.empty() && !allow_empty) {
        return std::unexpected(ErrorState{Error::InvalidArgument});
    }
    return {};
}

// ------------------------------------------------------------------
// Page reading helpers (call with the page's guard held). Every
// key comparison goes through the overflow module's descriptor
// primitive (design-mvcc/06 section 4.4), so these helpers can
// fail (a chain walk can hit a damaged page) and return
// expected values.
// ------------------------------------------------------------------

// The descriptor a leaf cell's key fields form.
KeyDescriptor leaf_key_descriptor(const TreePage::LeafCell& cell) {
    return KeyDescriptor{cell.key, cell.key_length, cell.key_chain_head};
}

// Descriptor identity: same total length, same chain head, same
// stored bytes. Two cells carry the same key iff their
// descriptors are identical — a chain head names one key's one
// chain (design-mvcc/06 section 3.2), and a complete descriptor
// is its string. Chain runs inside a leaf are recognised by
// identity, which never walks a chain; only the search that
// lands on the run pays for full comparisons.
bool same_key_descriptor(const KeyDescriptor& a, const KeyDescriptor& b) {
    return a.total_length == b.total_length &&
           a.chain_head == b.chain_head &&
           compare_bytes(a.stored, b.stored) == 0;
}

// First slot whose cell key is >= `key` (binary search over
// slots, comparing full keys through the descriptor primitive).
std::expected<std::size_t, ErrorState> leaf_lower_bound(
    const OverflowChains& chains, const TreePage& page,
    std::span<const std::byte> key) {
    std::size_t lo = 0, hi = page.cell_count();
    while (lo < hi) {
        const std::size_t mid = lo + (hi - lo) / 2;
        auto cmp = chains.compare(leaf_key_descriptor(page.leaf_cell(mid)),
                                  key);
        if (!cmp) return std::unexpected(cmp.error());
        if (cmp.value() < 0) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

// The child to descend to for `key` (03 section 3): the first
// separator strictly greater than `key` selects the child stored
// in the slot just before it; slot 0's pseudo-cell covers
// "before the first separator". With no key (scan from the
// beginning) it is always the leftmost child. Separator
// comparisons are full-string comparisons through the
// descriptor primitive (design-mvcc/06 section 4.4): a separator
// is a shortened prefix, so the stored bytes alone cannot
// decide routing when the target shares the prefix.
std::expected<PageId, ErrorState> child_for_key(
    const OverflowChains& chains, const TreePage& page,
    std::span<const std::byte> key, bool has_key) {
    const std::size_t count = page.cell_count();
    if (!has_key) return page.internal_cell(0).child;
    std::size_t lo = 1, hi = count;
    while (lo < hi) {
        const std::size_t mid = lo + (hi - lo) / 2;
        auto cmp = chains.compare(page.internal_cell(mid).descriptor(), key);
        if (!cmp) return std::unexpected(cmp.error());
        if (cmp.value() <= 0) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    // lo = first separator slot with separator > key, or count.
    return page.internal_cell(lo - 1).child;
}

std::vector<Tree::LeafData> read_leaf_cells(const TreePage& page) {
    std::vector<Tree::LeafData> cells;
    cells.reserve(page.cell_count());
    for (std::size_t i = 0; i < page.cell_count(); ++i) {
        const auto cell = page.leaf_cell(i);
        Tree::LeafData data;
        data.key = to_bytes(cell.key);
        data.value = to_bytes(cell.value);
        data.key_length = cell.key_length;
        data.value_length = cell.value_length;
        data.key_chain_head = cell.key_chain_head;
        data.value_chain_head = cell.value_chain_head;
        data.creator = cell.creator;
        data.deleter = cell.deleter;
        data.version_chain_head = cell.version_chain_head;
        cells.push_back(std::move(data));
    }
    return cells;
}

// The page-layer write form of a LeafData: spans over the owned
// vectors (which outlive the call at every split site).
TreePage::LeafCellData page_cell_of(const Tree::LeafData& cell) {
    TreePage::LeafCellData data;
    data.key = as_bytes(cell.key);
    data.value = as_bytes(cell.value);
    data.key_length = cell.key_length;
    data.value_length = cell.value_length;
    data.key_chain_head = cell.key_chain_head;
    data.value_chain_head = cell.value_chain_head;
    data.creator = cell.creator;
    data.deleter = cell.deleter;
    data.version_chain_head = cell.version_chain_head;
    return data;
}

// The slot range [begin, end) of `key`'s version chain in
// `page` (design-mvcc/01 section 3.1: all versions of a key are
// consecutive slots, newest first). begin is the lower-bound
// slot — the chain head's position, and the position a new head
// inserts at; the chain is empty when begin == end. The run
// past begin is recognised by descriptor identity (see
// same_key_descriptor), after one full comparison confirms the
// lower-bound slot really holds `key`.
std::expected<std::pair<std::size_t, std::size_t>, ErrorState> chain_range(
    const OverflowChains& chains, const TreePage& page,
    std::span<const std::byte> key) {
    auto begin = leaf_lower_bound(chains, page, key);
    if (!begin) return std::unexpected(begin.error());
    std::size_t end = begin.value();
    if (end < page.cell_count()) {
        const KeyDescriptor head =
            leaf_key_descriptor(page.leaf_cell(end));
        auto cmp = chains.compare(head, key);
        if (!cmp) return std::unexpected(cmp.error());
        if (cmp.value() == 0) {
            ++end;
            while (end < page.cell_count() &&
                   same_key_descriptor(
                       leaf_key_descriptor(page.leaf_cell(end)), head)) {
                ++end;
            }
        }
    }
    return std::pair{begin.value(), end};
}

// The chain's cells in slots [begin, end), newest first, as
// owned version records.
std::vector<Tree::VersionInfo> read_chain(const TreePage& page,
                                          std::size_t begin,
                                          std::size_t end) {
    std::vector<Tree::VersionInfo> chain;
    chain.reserve(end - begin);
    for (std::size_t i = begin; i < end; ++i) {
        const auto cell = page.leaf_cell(i);
        Tree::VersionInfo info;
        info.value = to_bytes(cell.value);
        info.value_length = cell.value_length;
        info.value_chain_head = cell.value_chain_head;
        info.creator = cell.creator;
        info.deleter = cell.deleter;
        info.version_chain_head = cell.version_chain_head;
        chain.push_back(std::move(info));
    }
    return chain;
}

std::vector<Tree::SepData> read_separators(const TreePage& page) {
    std::vector<Tree::SepData> seps;
    for (std::size_t i = 1; i < page.cell_count(); ++i) {
        const auto cell = page.internal_cell(i);
        Tree::SepData sep;
        sep.key = to_bytes(cell.key);
        sep.key_length = cell.key_length;
        sep.key_chain_head = cell.key_chain_head;
        sep.child = cell.child;
        seps.push_back(std::move(sep));
    }
    return seps;
}

// The descriptor a LeafData's key fields form, and a SepData's.
KeyDescriptor descriptor_of(const Tree::LeafData& cell) {
    return KeyDescriptor{as_bytes(cell.key), cell.key_length,
                         cell.key_chain_head};
}

// ------------------------------------------------------------------
// Split-point choice.
//
// 03 section 5 splits the merged sequence at the midpoint by count.
// A page, however, has a byte budget that also depends on the high
// key the page will carry, and cell sizes vary, so the count
// midpoint is adjusted to the nearest position (by count) at which
// both halves actually fit their pages. Separator and high-key
// charges use STORED sizes (design-mvcc/06 sections 4.2 and 4.3):
// a derived separator stores at most kKeyPrefixBytes however long
// the keys it separates are, which is what makes a two-way split
// position essentially always findable now. NOTES (design-silent):
// if no two-way position fits, the split falls back to partitioning
// the sequence into a chain of three or more pages (see
// partition_leaf / partition_internal below). A partition always
// exists for leaves: a split may never divide one key's in-leaf
// segment (01 section 3.1), but the spill budget of 01 section 3.4
// bounds every segment to the low mark plus one maximum cell —
// strictly below a leaf's minimum content capacity — so every
// group fits a leaf alone and the partition search cannot fail.
// (A single cell always fits: 06 section 3.1.)
// ------------------------------------------------------------------

std::size_t leaf_cell_total(const Tree::LeafData& cell) {
    return kSlotSize + kLeafCellOverhead + cell.key.size() +
           cell.value.size();
}

// The same accounting for a cell read straight off a page (the
// spill rule of 01 section 3.4 counts a group exactly as the
// fit accounting does: slot + fixed part + stored key + stored
// value).
std::size_t leaf_cell_total(const TreePage::LeafCell& cell) {
    return kSlotSize + kLeafCellOverhead + cell.key.size() +
           cell.value.size();
}

bool leaf_half_fits(const std::vector<Tree::LeafData>& cells,
                    std::size_t begin, std::size_t end,
                    std::size_t high_key_stored_len) {
    std::size_t used = kHeaderSize + high_key_stored_len;
    for (std::size_t i = begin; i < end; ++i) used += leaf_cell_total(cells[i]);
    return used <= kPageSize;
}

// The stored size a page's high key is charged when it becomes
// the derived separator between cells[p - 1] and cells[p]: the
// separator is a prefix of cells[p]'s key (design-mvcc/06
// section 4.3), so its stored size is at most the stored size
// of that key's descriptor — and never more than
// kKeyPrefixBytes, however the key is stored.
std::size_t derived_separator_stored(const Tree::LeafData& right_first) {
    return std::min<std::size_t>(
        static_cast<std::size_t>(right_first.key_length), kKeyPrefixBytes);
}

// Split position p: left = cells[0, p), right = cells[p, size).
// The left page's high key becomes the separator derived at the
// boundary; the right page keeps the old high key. A position
// inside a version chain (cells[p - 1] and cells[p] denoting
// the same key) is never a candidate (design-mvcc/01 section
// 3.1: a key's versions move between pages only as a whole
// group).
std::optional<std::size_t> choose_leaf_split(
    const std::vector<Tree::LeafData>& cells,
    std::size_t old_high_stored_len) {
    const std::size_t m = cells.size();
    std::optional<std::size_t> best;
    std::size_t best_dist = 0;
    for (std::size_t p = 1; p < m; ++p) {
        if (same_key_descriptor(descriptor_of(cells[p - 1]),
                                descriptor_of(cells[p]))) {
            continue;  // inside a chain
        }
        if (!leaf_half_fits(cells, 0, p, derived_separator_stored(cells[p]))) {
            continue;
        }
        if (!leaf_half_fits(cells, p, m, old_high_stored_len)) continue;
        const std::size_t dist = (2 * p >= m) ? (2 * p - m) : (m - 2 * p);
        if (!best || dist < best_dist) {
            best = p;
            best_dist = dist;
        }
    }
    return best;
}

std::size_t sep_cell_total(const Tree::SepData& sep) {
    return kSlotSize + kInternalCellOverhead + sep.key.size();
}

bool internal_half_fits(const std::vector<Tree::SepData>& seps,
                        std::size_t begin, std::size_t end,
                        std::size_t high_key_stored_len) {
    // kSlotSize + kInternalCellOverhead is the slot-0 pseudo-cell
    // (its slot and its content), matching TreePage's accounting.
    std::size_t used = kHeaderSize + high_key_stored_len + kSlotSize +
                       kInternalCellOverhead;
    for (std::size_t i = begin; i < end; ++i) used += sep_cell_total(seps[i]);
    return used <= kPageSize;
}

// Midpoint index `mid`: seps[mid] moves up (it is dropped from both
// halves); left = seps[0, mid) under a high key denoting
// seps[mid]'s string, right = seps(mid, size) under the old high
// key, with seps[mid].child as the right page's leftmost child.
std::optional<std::size_t> choose_internal_split(
    const std::vector<Tree::SepData>& seps,
    std::size_t old_high_stored_len) {
    const std::size_t m = seps.size();
    std::optional<std::size_t> best;
    std::size_t best_dist = 0;
    for (std::size_t mid = 0; mid < m; ++mid) {
        if (!internal_half_fits(seps, 0, mid, seps[mid].key.size())) {
            continue;
        }
        if (!internal_half_fits(seps, mid + 1, m, old_high_stored_len)) {
            continue;
        }
        const std::size_t dist = (2 * mid >= m) ? (2 * mid - m) : (m - 2 * mid);
        if (!best || dist < best_dist) {
            best = mid;
            best_dist = dist;
        }
    }
    return best;
}

// ------------------------------------------------------------------
// Multi-page split fallback. Rarely, no two-way split position
// fits (a page can hold version cells that cannot be separated
// into two pages once the high keys they would carry are
// accounted for). The merged sequence is then partitioned into
// a chain of pages by a right-to-left feasibility DP whose
// reconstruction greedily takes the longest feasible group at
// each step; that greedy choice is not guaranteed to use the
// fewest pages. Group [begin, end) carries the separator
// derived at its right boundary (or the old high key for the
// last group). Returns the group start indices, beginning with
// 0 and ending with the sequence length, or nullopt if no
// partition exists at all.
// ------------------------------------------------------------------

std::optional<std::vector<std::size_t>> partition_leaf(
    const std::vector<Tree::LeafData>& cells,
    std::size_t old_high_stored_len) {
    const std::size_t m = cells.size();
    std::vector<std::size_t> prefix(m + 1, 0);
    for (std::size_t i = 0; i < m; ++i) {
        prefix[i + 1] = prefix[i] + leaf_cell_total(cells[i]);
    }
    auto group_fits = [&](std::size_t begin, std::size_t end) {
        // A group boundary must fall on a chain boundary
        // (design-mvcc/01 section 3.1), as in choose_leaf_split.
        if (end < m && same_key_descriptor(descriptor_of(cells[end - 1]),
                                           descriptor_of(cells[end]))) {
            return false;
        }
        const std::size_t hk = (end < m)
                                   ? derived_separator_stored(cells[end])
                                   : old_high_stored_len;
        return kHeaderSize + hk + (prefix[end] - prefix[begin]) <= kPageSize;
    };
    std::vector<char> feasible(m + 1, 0);
    feasible[m] = 1;
    for (std::size_t i = m; i-- > 0;) {
        for (std::size_t end = i + 1; end <= m; ++end) {
            if (group_fits(i, end) && feasible[end]) {
                feasible[i] = 1;
                break;
            }
        }
    }
    if (!feasible[0]) return std::nullopt;
    std::vector<std::size_t> starts{0};
    std::size_t i = 0;
    while (i < m) {
        std::size_t chosen = m;
        for (std::size_t end = m; end > i; --end) {
            if (group_fits(i, end) && feasible[end]) {
                chosen = end;
                break;
            }
        }
        starts.push_back(chosen);
        i = chosen;
    }
    return starts;
}

// The same partition for internal nodes, in separator space: a
// group is a run of separators kept together; the separator after
// a group (its cut) moves up instead of being kept. Returns group
// start indices with a final sentinel of seps.size() + 1: group g
// holds seps[starts[g], starts[g + 1] - 1), the cut separator
// between groups g and g + 1 is seps[starts[g + 1] - 1], and group
// g + 1's leftmost child is that separator's child.
std::optional<std::vector<std::size_t>> partition_internal(
    const std::vector<Tree::SepData>& seps,
    std::size_t old_high_stored_len) {
    const std::size_t m = seps.size();
    std::vector<std::size_t> prefix(m + 1, 0);
    for (std::size_t i = 0; i < m; ++i) {
        prefix[i + 1] = prefix[i] + sep_cell_total(seps[i]);
    }
    auto group_fits = [&](std::size_t begin, std::size_t end) {
        // Group holds seps[begin, end); `end` is the cut index (or m).
        // Its high key denotes the cut separator's string (or the
        // old high key), charged at that descriptor's stored size.
        const std::size_t hk =
            (end < m) ? seps[end].key.size() : old_high_stored_len;
        return kHeaderSize + hk + kSlotSize + kInternalCellOverhead +
                   (prefix[end] - prefix[begin]) <=
               kPageSize;
    };
    // feasible[s]: seps[s, m) can be partitioned; the group starting
    // at s ends at a cut e (seps[e] moves up) and continues at e + 1.
    std::vector<char> feasible(m + 1, 0);
    feasible[m] = 1;
    for (std::size_t s = m; s-- > 0;) {
        for (std::size_t e = s; e <= m; ++e) {
            if (group_fits(s, e) && (e == m || feasible[e + 1])) {
                feasible[s] = 1;
                break;
            }
        }
    }
    if (!feasible[0]) return std::nullopt;
    std::vector<std::size_t> starts{0};
    std::size_t s = 0;
    while (s < m) {
        std::size_t chosen = m;
        for (std::size_t e = m; e >= s; --e) {
            if (group_fits(s, e) && (e == m || feasible[e + 1])) {
                chosen = e;
                break;
            }
            if (e == 0) break;
        }
        if (chosen == m) {
            starts.push_back(m + 1);  // sentinel
            s = m;
        } else {
            starts.push_back(chosen + 1);
            s = chosen + 1;
        }
    }
    if (starts.back() != m + 1) starts.push_back(m + 1);
    return starts;
}

template <typename T, typename U>
std::expected<T, ErrorState> fail_like(const std::expected<U, ErrorState>& r) {
    return std::unexpected(r.error());
}

// The before-image of a page the caller is about to modify,
// copied out under its write latch (design-mvcc/03 section 2.3's
// capture mechanism): after the modification the tree hands the
// snapshot and the live guard to the PageChangeSink, which diffs
// the two images into the WAL record's spans.
PageImage snapshot_of(const PageGuard& guard) {
    PageImage image;
    const auto bytes = guard.bytes();
    std::copy(bytes.begin(), bytes.end(), image.begin());
    return image;
}

}  // namespace

std::expected<void, ErrorState> validate_key_arg(std::string_view key, bool allow_empty) {
    return validate_key(key, allow_empty);
}

// ------------------------------------------------------------------
// Descent (03 section 3)
// ------------------------------------------------------------------

std::expected<PageGuard, ErrorState> Tree::locate(std::span<const std::byte> key, bool has_key,
                               std::uint16_t stop_level,
                               LatchMode leaf_mode) {
    PageId page_id = inner_.root_page_id();  // root latch: copy + release
    PageGuard parent;  // coupling: the page we came from, held while
                       // the next page is being fetched
    LatchMode mode = LatchMode::kRead;  // ancestors are always shared
    for (;;) {
        auto fetched = inner_.pool.fetch(page_id, mode);
        if (!fetched) return fail_like<PageGuard>(fetched);
        PageGuard page = std::move(fetched).value();
        parent = PageGuard{};  // child is latched: release the parent
        TreePage view(page.bytes());
        if (view.level() < stop_level) {
            // The tree is shorter than the level the caller asked
            // for: structural corruption (cannot occur through the
            // tree's own operations).
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        if (has_key && view.high_key_total_length() != 0) {
            // The move-right rule, decided on the FULL high key
            // (design-mvcc/06 section 4.4): the stored prefix
            // alone cannot decide when the target shares it.
            auto cmp = chains_.compare(view.high_key_descriptor(), key);
            if (!cmp) return fail_like<PageGuard>(cmp);
            if (cmp.value() <= 0) {  // key >= high key
                page_id = view.right_link();  // move right (B-link step)
                parent = std::move(page);     // sibling latched first
                continue;
            }
        }
        if (view.level() == stop_level) {
            if (mode == leaf_mode) {
                return page;
            }
            // The target page was reached shared but the caller
            // needs it exclusively: release and re-fetch the same
            // page in write mode, then loop to re-check the high
            // key — a split may have moved the key's range right
            // while the page was unlatched.
            mode = leaf_mode;
            continue;  // `page` is destroyed: unlatch + unpin
        }
        auto child = child_for_key(chains_, view, key, has_key);
        if (!child) return fail_like<PageGuard>(child);
        page_id = child.value();
        parent = std::move(page);
    }
}

// ------------------------------------------------------------------
// Chain reads (03 section 4, design-mvcc/01 section 5.1)
// ------------------------------------------------------------------

std::expected<void, ErrorState> Tree::visit_chain(std::string_view key,
                                                  const ChainVisitor& visit) {
    // Every public tree operation holds an operation-epoch
    // ticket for its whole duration (design-mvcc/05 section
    // 5.3): while any ticket taken before a vacuum splice is
    // outstanding, the spliced-out page stays Quarantined and
    // its PageID cannot be reused under this operation's feet.
    // The ticket is RAII — returned on every exit path — and
    // operations nest freely (scan_latest over scan_chains
    // simply holds two).
    auto op_ticket = inner_.begin_op_ticket();
    auto valid = validate_key(key, /*allow_empty=*/false);
    if (!valid) return valid;
    if (inner_.is_closed()) {
        return std::unexpected(ErrorState{Error::DbClosed});
    }
    const auto key_bytes = as_bytes(key);
    auto leaf = locate(key_bytes, /*has_key=*/true, /*stop_level=*/0,
                       LatchMode::kRead);
    if (!leaf) return fail_like<void>(leaf);
    PageGuard guard = std::move(leaf).value();
    TreePage view(guard.bytes());
    auto range = chain_range(chains_, view, key_bytes);
    if (!range) return fail_like<void>(range);
    const auto [begin, end] = range.value();
    // The evaluation point of 01 section 5.1: the chain is
    // copied out and evaluated while the read latch is held.
    visit(read_chain(view, begin, end));
    return {};
}

std::expected<Tree::HeadState, ErrorState> Tree::head_state(
    std::string_view key) {
    auto op_ticket = inner_.begin_op_ticket();
    auto valid = validate_key(key, /*allow_empty=*/false);
    if (!valid) return fail_like<HeadState>(valid);
    if (inner_.is_closed()) {
        return std::unexpected(ErrorState{Error::DbClosed});
    }
    const auto key_bytes = as_bytes(key);
    auto leaf = locate(key_bytes, /*has_key=*/true, /*stop_level=*/0,
                       LatchMode::kRead);
    if (!leaf) return fail_like<HeadState>(leaf);
    PageGuard guard = std::move(leaf).value();
    TreePage view(guard.bytes());
    auto range = chain_range(chains_, view, key_bytes);
    if (!range) return fail_like<HeadState>(range);
    const auto [begin, end] = range.value();
    HeadState out;
    if (begin < end) {
        const auto head = view.leaf_cell(begin);
        out.exists = true;
        out.creator = head.creator;
        out.deleter = head.deleter;
        out.value = ValueData{to_bytes(head.value), head.value_length,
                              head.value_chain_head};
        out.key_length = head.key_length;
        out.key_chain_head = head.key_chain_head;
        out.key_stored = to_bytes(head.key);
    }
    return out;
}

// ------------------------------------------------------------------
// Writer primitives (design-mvcc/01 section 5.3)
// ------------------------------------------------------------------

std::expected<void, ErrorState> Tree::insert_here(
    PageGuard guard, const PageImage& before, std::string_view key,
    const LeafData& cell, PageChangeSink& sink) {
    TreePage view(guard.bytes());
    const auto key_bytes = as_bytes(key);
    auto pos = leaf_lower_bound(chains_, view, key_bytes);
    if (!pos) return std::unexpected(pos.error());
    if (view.insert_leaf_cell(pos.value(), page_cell_of(cell))) {
        return sink.data_page_changed(guard, before);
    }
    // Does not fit even after compaction: split with the merged
    // sequence (the new cell inserted in key order, at the head
    // of its chain).
    auto merged = read_leaf_cells(view);
    merged.insert(merged.begin() + static_cast<std::ptrdiff_t>(pos.value()),
                  cell);
    return split_leaf(std::move(guard), merged, before, sink);
}

std::expected<void, ErrorState> Tree::rewrite_here(
    PageGuard guard, const PageImage& before, std::size_t slot,
    const ValueData& value, PageChangeSink& sink) {
    TreePage view(guard.bytes());
    // In place if the page holds the result once the old cell is
    // removed (03 section 5, step 2); otherwise split with the
    // merged sequence. Sizes are the STORED sizes: a chained
    // value occupies no cell bytes however long it is
    // (design-mvcc/06 section 3.1).
    const auto old = view.leaf_cell(slot);
    const std::size_t old_total = kLeafCellOverhead + old.key.size() +
                                  old.value.size();
    const std::size_t new_total =
        kLeafCellOverhead + old.key.size() + value.stored.size();
    const std::size_t used_after = kHeaderSize + view.high_key_length() +
                                   kSlotSize * view.cell_count() +
                                   view.live_content_bytes() - old_total +
                                   new_total;
    if (used_after <= kPageSize) {
        LeafData cell;
        cell.key = to_bytes(old.key);
        cell.value = value.stored;
        cell.key_length = old.key_length;
        cell.value_length = value.total_length;
        cell.key_chain_head = old.key_chain_head;
        cell.value_chain_head = value.chain_head;
        cell.creator = old.creator;
        cell.deleter = old.deleter;
        // The batch link rides along untouched: when the
        // rewritten cell is the group's oldest, the segment's
        // spill history stays linked (01 section 3.4).
        cell.version_chain_head = old.version_chain_head;
        view.erase_cell(slot);
        const bool inserted =
            view.insert_leaf_cell(slot, page_cell_of(cell));
        if (!inserted) return std::unexpected(ErrorState{Error::Corrupt});
        return sink.data_page_changed(guard, before);
    }
    auto merged = read_leaf_cells(view);
    merged[slot].value = value.stored;
    merged[slot].value_length = value.total_length;
    merged[slot].value_chain_head = value.chain_head;
    return split_leaf(std::move(guard), merged, before, sink);
}

std::expected<void, ErrorState> Tree::insert_version(
    std::string_view key, const ValueData& value, PageId key_chain_head,
    TxId creator, PageChangeSink& sink) {
    auto op_ticket = inner_.begin_op_ticket();
    auto valid = validate_key(key, /*allow_empty=*/false);
    if (!valid) return valid;
    if (inner_.is_closed()) return std::unexpected(ErrorState{Error::DbClosed});
    const auto key_bytes = as_bytes(key);
    auto leaf = locate(key_bytes, /*has_key=*/true, /*stop_level=*/0,
                       LatchMode::kWrite);
    if (!leaf) return fail_like<void>(leaf);
    PageGuard guard = std::move(leaf).value();
    TreePage view(guard.bytes());
    auto range = chain_range(chains_, view, key_bytes);
    if (!range) return fail_like<void>(range);
    const auto [begin, end] = range.value();
    const PageImage before = snapshot_of(guard);
    LeafData cell;
    cell.value = value.stored;
    cell.value_length = value.total_length;
    cell.value_chain_head = value.chain_head;
    cell.creator = creator;
    if (begin < end) {
        // The key already has cells here: every version cell of
        // a key carries the same key descriptor (design-mvcc/06
        // section 3.2), so the new cell adopts the existing
        // cells' stored prefix and chain head, whatever the
        // caller passed.
        const auto head = view.leaf_cell(begin);
        cell.key = to_bytes(head.key);
        cell.key_length = head.key_length;
        cell.key_chain_head = head.key_chain_head;
        // The spill rule of 01 section 3.4, evaluated before
        // this insert is applied: if the group plus the incoming
        // cell would exceed the high mark, the group's oldest
        // versions spill into one new batch first. Every
        // existing version is spillable — the incoming cell
        // becomes the head — so the protected slot is `end`,
        // which no existing slot equals.
        const std::ptrdiff_t growth = static_cast<std::ptrdiff_t>(
            kSlotSize + kLeafCellOverhead + cell.key.size() +
            cell.value.size());
        std::size_t spilled_through = end;
        PageId batch_head = 0;
        auto spilled = spill_group_if_needed(guard, begin, end, end,
                                             growth, sink,
                                             &spilled_through,
                                             &batch_head);
        if (!spilled) return spilled;
        if (spilled_through == begin) {
            // Every existing version spilled: no cell remains to
            // hold the batch link, so the incoming cell — the
            // segment's oldest cell once inserted — carries it.
            cell.version_chain_head = batch_head;
        }
    } else if (key.size() > kKeyInlineMax) {
        // A brand-new long key: the cell stores the 64-byte
        // prefix; the caller created the key chain holding the
        // rest and passes its head.
        cell.key = to_bytes(key_bytes.subspan(0, kKeyPrefixBytes));
        cell.key_length = key.size();
        cell.key_chain_head = key_chain_head;
    } else {
        cell.key = to_bytes(key_bytes);
        cell.key_length = key.size();
        cell.key_chain_head = 0;
    }
    return insert_here(std::move(guard), before, key, cell, sink);
}

std::expected<void, ErrorState> Tree::rewrite_version_value(
    std::string_view key, TxId creator, const ValueData& value,
    PageChangeSink& sink) {
    auto op_ticket = inner_.begin_op_ticket();
    auto valid = validate_key(key, /*allow_empty=*/false);
    if (!valid) return valid;
    if (inner_.is_closed()) return std::unexpected(ErrorState{Error::DbClosed});
    const auto key_bytes = as_bytes(key);
    auto leaf = locate(key_bytes, /*has_key=*/true, /*stop_level=*/0,
                       LatchMode::kWrite);
    if (!leaf) return fail_like<void>(leaf);
    PageGuard guard = std::move(leaf).value();
    TreePage view(guard.bytes());
    auto range = chain_range(chains_, view, key_bytes);
    if (!range) return fail_like<void>(range);
    const auto [begin, end] = range.value();
    std::size_t slot = end;  // not found
    for (std::size_t i = begin; i < end; ++i) {
        if (view.leaf_cell(i).creator == creator) {
            slot = i;
            break;
        }
    }
    if (slot == end) {
        // Not in the leaf: the version may sit in a spill
        // batch — an undo target a later insert spilled (01
        // section 4.3, rule 2). Rewrite it by batch copy. (The
        // forward callers always name the head, which is always
        // in the leaf, so this path is undo-only in practice.)
        if (begin == end) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        auto done = compensate_in_batches(
            guard, view, end - 1,
            [creator](const VersionRecord& r) { return r.creator == creator; },
            [creator, &value](const std::vector<VersionRecord>& records,
                              bool& found) {
                std::vector<VersionRecord> out = records;
                for (VersionRecord& r : out) {
                    if (r.creator == creator) {
                        r.value = value;
                        found = true;
                    }
                }
                return out;
            },
            sink);
        if (!done) return std::unexpected(done.error());
        if (!done.value()) {
            // The caller (the key lock's holder, or recovery
            // walking a chain in undo order) guarantees the
            // version exists somewhere in the logical chain.
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        return {};
    }
    const PageImage before = snapshot_of(guard);
    // The spill rule, evaluated before the rewrite is applied
    // (01 section 3.4): the growth is the target cell's size
    // delta, and the protected slot is the group's head — every
    // other version, the target included, is spillable.
    {
        const auto old_cell = view.leaf_cell(slot);
        const std::size_t new_total =
            kSlotSize + kLeafCellOverhead + old_cell.key.size() +
            value.stored.size();
        const std::ptrdiff_t growth =
            static_cast<std::ptrdiff_t>(new_total) -
            static_cast<std::ptrdiff_t>(leaf_cell_total(old_cell));
        std::size_t spilled_through = end;
        PageId batch_head = 0;
        auto spilled = spill_group_if_needed(guard, begin, end, begin,
                                             growth, sink,
                                             &spilled_through,
                                             &batch_head);
        if (!spilled) return spilled;
        if (slot >= spilled_through) {
            // The spill moved the target itself into the batch
            // it just wrote (now the group's newest batch):
            // apply the rewrite there, by batch copy. The copy's
            // link switch reports the leaf whole — the spill's
            // leaf change and the switch ride that one
            // PageRewrite, and the caller's chain bookkeeping
            // closes the nested top action as for any batch
            // copy.
            TreePage after(guard.bytes());
            auto done = compensate_in_batches(
                guard, after, spilled_through - 1,
                [creator](const VersionRecord& r) {
                    return r.creator == creator;
                },
                [creator, &value](const std::vector<VersionRecord>& records,
                                  bool& found) {
                    std::vector<VersionRecord> out = records;
                    for (VersionRecord& r : out) {
                        if (r.creator == creator) {
                            r.value = value;
                            found = true;
                        }
                    }
                    return out;
                },
                sink);
            if (!done) return std::unexpected(done.error());
            if (!done.value()) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
            return {};
        }
    }
    return rewrite_here(std::move(guard), before, slot, value, sink);
}

std::expected<void, ErrorState> Tree::mark_head_deleted(
    std::string_view key, TxId deleter, PageChangeSink& sink) {
    auto op_ticket = inner_.begin_op_ticket();
    auto valid = validate_key(key, /*allow_empty=*/false);
    if (!valid) return valid;
    if (inner_.is_closed()) return std::unexpected(ErrorState{Error::DbClosed});
    const auto key_bytes = as_bytes(key);
    auto leaf = locate(key_bytes, /*has_key=*/true, /*stop_level=*/0,
                       LatchMode::kWrite);
    if (!leaf) return fail_like<void>(leaf);
    PageGuard guard = std::move(leaf).value();
    TreePage view(guard.bytes());
    auto range = chain_range(chains_, view, key_bytes);
    if (!range) return fail_like<void>(range);
    const auto [begin, end] = range.value();
    if (begin == end) {
        return std::unexpected(ErrorState{Error::NotFound});
    }
    const PageImage before = snapshot_of(guard);
    view.set_leaf_deleter(begin, deleter);
    return sink.data_page_changed(guard, before);
}

std::expected<bool, ErrorState> Tree::erase_version(std::string_view key,
                                                    TxId creator,
                                                    PageChangeSink& sink) {
    auto op_ticket = inner_.begin_op_ticket();
    auto valid = validate_key(key, /*allow_empty=*/false);
    if (!valid) return fail_like<bool>(valid);
    if (inner_.is_closed()) return std::unexpected(ErrorState{Error::DbClosed});
    const auto key_bytes = as_bytes(key);
    auto leaf = locate(key_bytes, /*has_key=*/true, /*stop_level=*/0,
                       LatchMode::kWrite);
    if (!leaf) return fail_like<bool>(leaf);
    PageGuard guard = std::move(leaf).value();
    TreePage view(guard.bytes());
    auto range = chain_range(chains_, view, key_bytes);
    if (!range) return fail_like<bool>(range);
    const auto [begin, end] = range.value();
    std::size_t slot = end;
    for (std::size_t i = begin; i < end; ++i) {
        if (view.leaf_cell(i).creator == creator) {
            slot = i;
            break;
        }
    }
    if (slot == end) {
        // Not in the leaf: the version may sit in a spill
        // batch — the aborting transaction's own earlier
        // version, spilled by a later insert (01 section 4.3,
        // rule 2). Remove it by batch copy. No group at all
        // means no batch either (the head is always in-leaf).
        if (begin == end) return false;
        return compensate_in_batches(
            guard, view, end - 1,
            [creator](const VersionRecord& r) {
                return r.creator == creator;
            },
            [creator](const std::vector<VersionRecord>& records,
                      bool& found) {
                std::vector<VersionRecord> out;
                out.reserve(records.size());
                for (const VersionRecord& r : records) {
                    if (r.creator == creator) {
                        found = true;
                        continue;  // the record leaves the chain
                    }
                    out.push_back(r);
                }
                return out;
            },
            sink);
    }
    const PageImage before = snapshot_of(guard);
    if (end - begin == 1 &&
        view.leaf_cell(slot).version_chain_head != 0) {
        // The version is the group's ONLY in-leaf cell and a
        // batch tail survives behind it: removing it outright
        // would leave the chain with no in-leaf head, which
        // the format forbids (01 section 3.1 — the head is
        // always in the leaf). Promote the newest batch record
        // into the leaf in its place, by batch copy: the copy
        // keeps the source batch's strictly older records and
        // is published first; then the leaf — target gone,
        // promoted cell in, tail link switched to the copy —
        // is reported whole by PageRewrite (or, when the
        // promoted cell outgrows the page, by a split). The
        // source batch's pages are quarantined like any
        // copied-from batch (05 section 5.3).
        const auto target = view.leaf_cell(slot);
        auto batch =
            chains_.read_batch(target.version_chain_head);
        if (!batch) return std::unexpected(batch.error());
        const VersionRecord promoted = batch.value().records.front();
        std::vector<VersionRecord> rest(batch.value().records.begin() + 1,
                                        batch.value().records.end());
        PageId new_link = batch.value().previous_batch_head;
        if (!rest.empty()) {
            PageId copy_head = 0;
            auto written = chains_.write_batch(
                sink, rest, batch.value().previous_batch_head,
                &copy_head);
            if (!written) {
                if (copy_head != 0) {
                    (void)chains_.free_chain(copy_head);
                }
                return std::unexpected(written.error());
            }
            new_link = written.value();
        }
        LeafData cell;
        cell.key = to_bytes(target.key);
        cell.key_length = target.key_length;
        cell.key_chain_head = target.key_chain_head;
        cell.value = promoted.value.stored;
        cell.value_length = promoted.value.total_length;
        cell.value_chain_head = promoted.value.chain_head;
        cell.creator = promoted.creator;
        cell.deleter = promoted.deleter;
        cell.version_chain_head = new_link;
        // The promoted cell can be larger than the erased one
        // (a chained-value target replaced by an inline-value
        // record), so the swap goes in place only when the page
        // holds the result; otherwise the merged sequence —
        // target already replaced by the promoted cell — goes
        // through the split machinery, like a rewrite that
        // outgrows its leaf. Either way the source batch's
        // pages are quarantined once the leaf names the copy.
        const std::size_t old_total = kLeafCellOverhead +
                                      target.key.size() +
                                      target.value.size();
        const std::size_t new_total = kLeafCellOverhead +
                                      cell.key.size() +
                                      cell.value.size();
        const std::size_t used_after = kHeaderSize +
                                       view.high_key_length() +
                                       kSlotSize * view.cell_count() +
                                       view.live_content_bytes() -
                                       old_total + new_total;
        if (used_after <= kPageSize) {
            view.erase_cell(slot);
            const bool inserted =
                view.insert_leaf_cell(slot, page_cell_of(cell));
            if (!inserted) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
            auto reported = sink.page_rewrite(guard);
            if (!reported) return fail_like<bool>(reported);
        } else {
            auto merged = read_leaf_cells(view);
            merged[slot] = cell;
            auto split = split_leaf(std::move(guard), std::move(merged),
                                    before, sink);
            if (!split) return std::unexpected(split.error());
        }
        const std::uint64_t release_after = inner_.op_tickets_issued();
        for (const PageId page_id : batch.value().pages) {
            inner_.note_page_quarantined(page_id, release_after);
        }
        return true;
    }
    const PageId link = view.leaf_cell(slot).version_chain_head;
    view.erase_cell(slot);  // the content becomes a hole; no merge
    if (slot == end - 1 && link != 0) {
        // The erased cell was the group's tail and carried the
        // batch link: the link moves to the new tail, so the
        // logical chain survives the removal (01 section 3.4).
        view.set_leaf_version_chain_head(slot - 1, link);
    }
    auto reported = sink.data_page_changed(guard, before);
    if (!reported) return fail_like<bool>(reported);
    return true;
}

std::expected<bool, ErrorState> Tree::clear_deleter(std::string_view key,
                                                    TxId deleter,
                                                    PageChangeSink& sink) {
    auto op_ticket = inner_.begin_op_ticket();
    auto valid = validate_key(key, /*allow_empty=*/false);
    if (!valid) return fail_like<bool>(valid);
    if (inner_.is_closed()) return std::unexpected(ErrorState{Error::DbClosed});
    const auto key_bytes = as_bytes(key);
    auto leaf = locate(key_bytes, /*has_key=*/true, /*stop_level=*/0,
                       LatchMode::kWrite);
    if (!leaf) return fail_like<bool>(leaf);
    PageGuard guard = std::move(leaf).value();
    TreePage view(guard.bytes());
    auto range = chain_range(chains_, view, key_bytes);
    if (!range) return fail_like<bool>(range);
    const auto [begin, end] = range.value();
    std::size_t slot = end;
    for (std::size_t i = begin; i < end; ++i) {
        if (view.leaf_cell(i).deleter == deleter) {
            slot = i;
            break;
        }
    }
    if (slot == end) {
        // Not in the leaf: the marked version may sit in a
        // spill batch (a later insert spilled it after the
        // mark). Clear the mark there, by batch copy.
        if (begin == end) return false;
        return compensate_in_batches(
            guard, view, end - 1,
            [deleter](const VersionRecord& r) {
                return r.deleter == deleter;
            },
            [deleter](const std::vector<VersionRecord>& records,
                      bool& found) {
                std::vector<VersionRecord> out = records;
                for (VersionRecord& r : out) {
                    if (r.deleter == deleter) {
                        r.deleter = 0;
                        found = true;
                    }
                }
                return out;
            },
            sink);
    }
    const PageImage before = snapshot_of(guard);
    view.set_leaf_deleter(slot, 0);
    auto reported = sink.data_page_changed(guard, before);
    if (!reported) return fail_like<bool>(reported);
    return true;
}

// ------------------------------------------------------------------
// Version spill and batch compensation (design-mvcc/01
// section 3.4)
// ------------------------------------------------------------------

std::expected<void, ErrorState> Tree::spill_group_if_needed(
    PageGuard& guard, std::size_t begin, std::size_t end,
    std::size_t protected_slot, std::ptrdiff_t growth,
    PageChangeSink& sink, std::size_t* spilled_through,
    PageId* batch_head_out) {
    TreePage view(guard.bytes());
    std::size_t group_bytes = 0;
    for (std::size_t i = begin; i < end; ++i) {
        group_bytes += leaf_cell_total(view.leaf_cell(i));
    }
    *spilled_through = end;
    *batch_head_out = 0;
    if (static_cast<std::ptrdiff_t>(group_bytes) + growth <=
        static_cast<std::ptrdiff_t>(kVersionSpillHighBytes)) {
        return {};  // the pending change fits the budget: no spill
    }
    // Choose the spill suffix: the group's oldest versions,
    // taken from the tail until the group is at most the low
    // mark or nothing spillable remains. The protected slot
    // (a rewrite's head) is never taken; for an insert the
    // caller passes `end`, which no suffix slot equals.
    std::size_t s = end;
    std::size_t remaining = group_bytes;
    while (remaining > kVersionSpillLowBytes && s > begin &&
           s - 1 != protected_slot) {
        --s;
        remaining -= leaf_cell_total(view.leaf_cell(s));
    }
    if (s == end) return {};  // nothing spillable: the change proceeds
    // Build the batch from the suffix's cells, in their chain
    // order (newest first), each cell becoming one record with
    // its content untouched — creator, deleter and value
    // representation carry over verbatim (01 section 9,
    // invariant 7).
    std::vector<VersionRecord> records;
    records.reserve(end - s);
    for (std::size_t i = s; i < end; ++i) {
        const auto cell = view.leaf_cell(i);
        VersionRecord record;
        record.creator = cell.creator;
        record.deleter = cell.deleter;
        record.value = ValueData{to_bytes(cell.value), cell.value_length,
                                 cell.value_chain_head};
        records.push_back(std::move(record));
    }
    const PageId previous = view.leaf_cell(end - 1).version_chain_head;
    PageId batch_head = 0;
    auto written =
        chains_.write_batch(sink, records, previous, &batch_head);
    if (!written) {
        // A write failure partway: the partial batch was never
        // referenced by any record, so it is freed like a
        // partial value chain (06 section 5.3) and the whole
        // operation fails with the original error — no spill
        // has happened.
        if (batch_head != 0) {
            (void)chains_.free_chain(batch_head);
        }
        return std::unexpected(written.error());
    }
    // The batch is published; only now does the leaf change:
    // the spilled cells leave, and the group's new oldest cell
    // takes the batch link. The caller reports the leaf change
    // with its own data record (the before-image predates the
    // spill), so the physiological diff covers spill and
    // operation together.
    for (std::size_t i = s; i < end; ++i) {
        view.erase_cell(s);  // each erase shifts the next suffix cell into s
    }
    if (s > begin) {
        view.set_leaf_version_chain_head(s - 1, batch_head);
    }
    // When s == begin every existing version spilled: no cell
    // remains to hold the link, and the caller — an insert,
    // the only operation that can empty the segment — sets it
    // on the incoming cell instead, from *batch_head_out.
    *spilled_through = s;
    *batch_head_out = batch_head;
    return {};
}

std::expected<bool, ErrorState> Tree::batch_copy_compensate(
    PageGuard& leaf_guard, std::size_t leaf_tail_slot,
    PageId inbound_batch, PageId batch_head,
    const BatchTransform& apply, PageChangeSink& sink) {
    auto batch = chains_.read_batch(batch_head);
    if (!batch) return std::unexpected(batch.error());
    bool found = false;
    std::vector<VersionRecord> copy = apply(batch.value().records, found);
    if (!found) return false;
    // Publish the copy before any record names it (the
    // chain-staging rule). An emptied copy is not written: the
    // inbound link takes the old batch's previous-batch value,
    // unlinking the batch altogether.
    PageId new_link = batch.value().previous_batch_head;
    if (!copy.empty()) {
        PageId copy_head = 0;
        auto written = chains_.write_batch(
            sink, copy, batch.value().previous_batch_head, &copy_head);
        if (!written) {
            if (copy_head != 0) {
                (void)chains_.free_chain(copy_head);
            }
            return std::unexpected(written.error());
        }
        new_link = written.value();
    }
    // Switch the inbound link by a system PageRewrite of the
    // page that holds it (03 section 2.6): the leaf's tail
    // field, or the newer batch's previous-batch field. No FPI
    // precedes a PageRewrite — it is a post-image (06 section
    // 5.1) — and the sink's report is what makes the caller
    // close this nested top action with its dummy CLR.
    if (inbound_batch == 0) {
        TreePage view(leaf_guard.bytes());
        view.set_leaf_version_chain_head(leaf_tail_slot, new_link);
        auto reported = sink.page_rewrite(leaf_guard);
        if (!reported) return std::unexpected(reported.error());
    } else {
        auto guard = inner_.pool.fetch(inbound_batch, LatchMode::kWrite);
        if (!guard) return std::unexpected(guard.error());
        OverflowPage page(guard.value().bytes());
        page.set_previous_batch_head(new_link);
        auto reported = sink.page_rewrite(guard.value());
        if (!reported) return std::unexpected(reported.error());
    }
    // The old batch leaves the chain. Its pages are NOT freed
    // here: a reader may be streaming them at this moment,
    // holding only an operation ticket (01 section 5.2), so
    // they pass through the operation-epoch quarantine (05
    // section 5.3) and become reusable only once every ticket
    // taken before this moment has returned.
    const std::uint64_t release_after = inner_.op_tickets_issued();
    for (const PageId page_id : batch.value().pages) {
        inner_.note_page_quarantined(page_id, release_after);
    }
    return true;
}

std::expected<bool, ErrorState> Tree::compensate_in_batches(
    PageGuard& leaf_guard, const TreePage& view, std::size_t tail_slot,
    const BatchPredicate& pred, const BatchTransform& apply,
    PageChangeSink& sink) {
    PageId head = view.leaf_cell(tail_slot).version_chain_head;
    PageId inbound = 0;  // 0: the leaf itself holds the link
    while (head != 0) {
        auto batch = chains_.read_batch(head);
        if (!batch) return std::unexpected(batch.error());
        bool any = false;
        for (const VersionRecord& record : batch.value().records) {
            if (pred(record)) {
                any = true;
                break;
            }
        }
        if (any) {
            return batch_copy_compensate(leaf_guard, tail_slot, inbound,
                                         head, apply, sink);
        }
        inbound = head;
        head = batch.value().previous_batch_head;
    }
    return false;
}

// ------------------------------------------------------------------
// Latest-state convenience form (the tree suite's single writer)
// ------------------------------------------------------------------

std::expected<void, ErrorState> Tree::put(std::string_view key,
                       std::span<const std::byte> value, TxId self,
                       PageChangeSink& sink) {
    auto op_ticket = inner_.begin_op_ticket();
    auto valid = validate_key(key, /*allow_empty=*/false);
    if (!valid) return valid;
    if (inner_.is_closed()) return std::unexpected(ErrorState{Error::DbClosed});
    const auto key_bytes = as_bytes(key);

    // The representation decisions (design-mvcc/06 sections 3.2
    // to 3.4) are taken from the head state, exactly as the
    // transaction layer takes them; this convenience form's
    // single fictitious writer makes the head stable between
    // the read and the primitives, the assumption the class
    // comment states. Chains this call creates are tracked so a
    // failure can free the ones nothing ended up referencing.
    auto head = head_state(key);
    if (!head) return fail_like<void>(head);
    const HeadState& hs = head.value();

    std::vector<PageId> created;    // unreferenced until installed
    std::vector<PageId> detached;   // unreferenced by a success
    auto free_all = [this](const std::vector<PageId>& heads) {
        for (const PageId h : heads) {
            auto freed = chains_.free_chain(h);
            (void)freed;  // freeing never fails the operation (06 5.3)
        }
    };

    // The new version's value representation: a chain for a
    // value past the inline threshold, the bytes otherwise.
    ValueData new_value;
    if (value.size() > kValueInlineMax) {
        PageId chain_head = 0;
        auto written = chains_.write_chain(sink, kChainKindValue, value,
                                           &chain_head);
        if (chain_head != 0) created.push_back(chain_head);
        if (!written) {
            free_all(created);
            return fail_like<void>(written);
        }
        new_value = ValueData{{}, static_cast<std::uint64_t>(value.size()),
                              chain_head};
    } else {
        new_value = ValueData{to_bytes(value),
                              static_cast<std::uint64_t>(value.size()), 0};
    }

    if (hs.exists && hs.creator == self && hs.deleter == 0) {
        // Own live version: overwrite in place (01 section 5.3);
        // the chain does not grow. The superseded representation's
        // chain (if any) is detached by the rewrite and freed
        // once it lands.
        if (hs.value.has_value() && hs.value->chain_head != 0) {
            detached.push_back(hs.value->chain_head);
        }
        auto rewritten = rewrite_version_value(key, self, new_value, sink);
        if (!rewritten) {
            free_all(created);
            return rewritten;
        }
        free_all(detached);
        return {};
    }

    // Insert path: a new head version is created. First the
    // conversion of 06 section 3.4: the current head, if it
    // holds its (non-empty) value inline, moves it into a chain
    // — after this insert only the newest version may hold a
    // value inline.
    if (hs.exists && hs.value.has_value() &&
        hs.value->chain_head == 0 && hs.value->total_length > 0) {
        PageId conv_head = 0;
        auto written = chains_.write_chain(sink, kChainKindValue,
                                           as_bytes(hs.value->stored),
                                           &conv_head);
        if (conv_head != 0) created.push_back(conv_head);
        if (!written) {
            free_all(created);
            return fail_like<void>(written);
        }
        const ValueData chained{{}, hs.value->total_length, conv_head};
        auto converted =
            rewrite_version_value(key, hs.creator, chained, sink);
        if (!converted) {
            free_all(created);
            return converted;
        }
        // The conversion chain is referenced by the head cell now.
        created.erase(std::remove(created.begin(), created.end(), conv_head),
                      created.end());
    }
    // A brand-new long key gets its key chain (06 section 3.2);
    // an existing key's chain is reused by insert_version.
    PageId key_chain = 0;
    if (!hs.exists && key.size() > kKeyInlineMax) {
        auto written = chains_.write_chain(
            sink, kChainKindKey, key_bytes.subspan(kKeyPrefixBytes),
            &key_chain);
        if (key_chain != 0) created.push_back(key_chain);
        if (!written) {
            free_all(created);
            return fail_like<void>(written);
        }
    }
    auto inserted = insert_version(key, new_value, key_chain, self, sink);
    if (!inserted) {
        free_all(created);
        return inserted;
    }
    return {};
}

std::expected<void, ErrorState> Tree::erase(std::string_view key, TxId self,
                                            PageChangeSink& sink) {
    auto op_ticket = inner_.begin_op_ticket();
    auto valid = validate_key(key, /*allow_empty=*/false);
    if (!valid) return valid;
    if (inner_.is_closed()) return std::unexpected(ErrorState{Error::DbClosed});
    const auto key_bytes = as_bytes(key);
    auto leaf = locate(key_bytes, /*has_key=*/true, /*stop_level=*/0,
                       LatchMode::kWrite);
    if (!leaf) return fail_like<void>(leaf);
    PageGuard guard = std::move(leaf).value();
    TreePage view(guard.bytes());
    auto range = chain_range(chains_, view, key_bytes);
    if (!range) return fail_like<void>(range);
    const auto [begin, end] = range.value();
    if (begin == end || view.leaf_cell(begin).deleter != 0) {
        // No chain, or the head is already deleted in the latest
        // state (01 section 5.3's delete rows).
        return std::unexpected(ErrorState{Error::NotFound});
    }
    const PageImage before = snapshot_of(guard);
    view.set_leaf_deleter(begin, self);
    return sink.data_page_changed(guard, before);
}

std::expected<std::vector<std::byte>, ErrorState> Tree::get_latest(
    std::string_view key) {
    auto op_ticket = inner_.begin_op_ticket();
    std::optional<VersionInfo> head;
    auto visited = visit_chain(
        key, [&](const std::vector<VersionInfo>& chain) {
            if (!chain.empty() && chain.front().deleter == 0) {
                head = chain.front();
            }
        });
    if (!visited) return fail_like<std::vector<std::byte>>(visited);
    if (!head) return std::unexpected(ErrorState{Error::NotFound});
    if (head->value_chain_head == 0) return head->value;
    // The head's value lives in its chain: materialise it (the
    // chain is write-once, so reading it after the leaf latch
    // was released is sound).
    return chains_.read_chain(head->value_chain_head, head->value_length,
                              kChainKindValue);
}

// ------------------------------------------------------------------
// Separator derivation (design-mvcc/06 section 4.3)
// ------------------------------------------------------------------

namespace {

// An owned key descriptor: the stored bytes in a vector, for
// the split code paths that must keep a descriptor alive across
// page rebuilds (a KeyDescriptor's span would dangle into the
// page being re-initialised).
struct OwnedDescriptor {
    std::vector<std::byte> stored;
    std::uint64_t total_length = 0;
    PageId chain_head = 0;

    KeyDescriptor descriptor() const {
        return KeyDescriptor{stored, total_length, chain_head};
    }
};

OwnedDescriptor own_descriptor(const KeyDescriptor& d) {
    return OwnedDescriptor{to_bytes(d.stored), d.total_length, d.chain_head};
}

// Derives the separator between the adjacent keys A (the left
// page's greatest key) and B (the right page's least key): the
// shortest prefix of B that is still greater than A — B's bytes
// up to one past the first position where A and B differ
// (design-mvcc/06 section 4.3). The result denotes a string S
// with A < S <= B. When S is longer than the stored prefix, the
// separator gets its own key chain holding S's bytes past the
// prefix; the chain is written (and published through `sink`)
// before any page is rebuilt, so a failure here leaves the
// tree untouched.
std::expected<Tree::SepData, ErrorState> derive_separator(
    OverflowChains& chains, PageChangeSink& sink,
    const Tree::LeafData& left_last, const Tree::LeafData& right_first) {
    const KeyDescriptor a = descriptor_of(left_last);
    const KeyDescriptor b = descriptor_of(right_first);
    auto diff = chains.first_difference(a, b);
    if (!diff) return std::unexpected(diff.error());
    const std::size_t s_len = diff.value() + 1;  // <= b.total_length
    Tree::SepData sep;
    sep.key_length = s_len;
    const std::size_t stored_len = std::min(s_len, kKeyPrefixBytes);
    // B's stored bytes always cover S's stored prefix: they hold
    // B's first min(total, 64) bytes at least (more when B is an
    // inline key), and S is a prefix of B.
    sep.key.assign(b.stored.begin(), b.stored.begin() + stored_len);
    if (s_len > kKeyPrefixBytes) {
        auto head = chains.write_chain_copy(sink, kChainKindKey, b,
                                            kKeyPrefixBytes,
                                            s_len - kKeyPrefixBytes);
        if (!head) return std::unexpected(head.error());
        sep.key_chain_head = head.value();
    }
    return sep;
}

// A second, independently owned representation of the string
// `source` denotes, for a split page's high key: the descriptor
// a page header carries must own its chain (design-mvcc/06
// section 4.2's exactly-one-owner rule), so a chained string is
// copied into a fresh chain; an unchained one copies for free.
std::expected<OwnedDescriptor, ErrorState> copy_for_high_key(
    OverflowChains& chains, PageChangeSink& sink,
    const KeyDescriptor& source) {
    OwnedDescriptor out = own_descriptor(source);
    if (source.chain_head != 0) {
        auto head = chains.write_chain_copy(
            sink, kChainKindKey, source, source.stored.size(),
            static_cast<std::size_t>(source.total_length -
                                     source.stored.size()));
        if (!head) return std::unexpected(head.error());
        out.chain_head = head.value();
    }
    return out;
}

}  // namespace

std::expected<void, ErrorState> Tree::split_leaf(PageGuard leaf,
                              const std::vector<LeafData>& merged,
                              const PageImage& leaf_before,
                              PageChangeSink& sink) {
    TreePage view(leaf.bytes());
    const OwnedDescriptor old_high = own_descriptor(view.high_key_descriptor());
    const PageId old_right = view.right_link();
    const PageId leaf_id = leaf.page_id();

    const auto pos = choose_leaf_split(merged, old_high.stored.size());
    if (!pos) {
        // No two-way split position fits: partition the merged
        // sequence into a chain of pages instead.
        const auto starts = partition_leaf(merged, old_high.stored.size());
        if (!starts) {
            // No partition exists. By the spill budget's
            // arithmetic (01 section 3.4) every group fits a
            // leaf alone, so a partition always exists; reaching
            // here means the page contents contradict the
            // format — an internal invariant failure, reported
            // as Corrupt. (Error::BufferFull names buffer-pool
            // exhaustion only, 06 section 6.1.)
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        return split_leaf_chain(std::move(leaf), merged, *starts,
                                old_high.descriptor(), old_right, leaf_before,
                                sink);
    }
    const std::size_t p = *pos;

    // The separator and the left page's own high-key
    // representation are derived (and their chains written)
    // before any page is rebuilt: a failure leaves the tree
    // untouched, and the pages below only copy descriptors.
    auto separator = derive_separator(chains_, sink, merged[p - 1],
                                      merged[p]);
    if (!separator) return fail_like<void>(separator);
    auto left_high =
        copy_for_high_key(chains_, sink, separator.value().descriptor());
    if (!left_high) return fail_like<void>(left_high);

    auto allocated = inner_.allocate_page();
    if (!allocated) return fail_like<void>(allocated);
    const PageId sibling_id = allocated.value();
    auto fetched = inner_.pool.new_page(sibling_id, LatchMode::kWrite);
    if (!fetched) return fail_like<void>(fetched);
    PageGuard sibling = std::move(fetched).value();

    // The right sibling: upper half, the old high key and right
    // link. (Two pages latched: leaf + sibling, left to right.)
    {
        TreePage::init(sibling.bytes(), PageType::kLeaf, /*level=*/0,
                       old_high.descriptor());
        TreePage sv(sibling.bytes());
        sv.set_right_link(old_right);
        for (std::size_t i = p; i < merged.size(); ++i) {
            if (!sv.insert_leaf_cell(i - p, page_cell_of(merged[i]))) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
        }
        auto reported = sink.page_created(sibling);
        if (!reported) return reported;
    }
    // The leaf keeps the lower half; its high key is the derived
    // separator (its own representation of it).
    {
        TreePage::init(leaf.bytes(), PageType::kLeaf, /*level=*/0,
                       left_high.value().descriptor());
        TreePage lv(leaf.bytes());
        lv.set_right_link(sibling_id);
        for (std::size_t i = 0; i < p; ++i) {
            if (!lv.insert_leaf_cell(i, page_cell_of(merged[i]))) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
        }
        auto reported = sink.structural_page_changed(leaf, leaf_before);
        if (!reported) return reported;
    }
    // Both pages are published through the right link before the
    // separator exists (I7-style reasoning); unlatch both, then post
    // the separator by re-descent.
    sibling = PageGuard{};
    leaf = PageGuard{};
    return post_separator(std::move(separator).value(), sibling_id, leaf_id,
                          /*split_level=*/0, sink);
}

// ------------------------------------------------------------------
// Separator posting and root installation (03 section 5, step 4)
// ------------------------------------------------------------------

std::expected<void, ErrorState> Tree::post_separator(SepData separator,
                                  PageId new_page, PageId split_page,
                                  std::uint16_t split_level,
                                  PageChangeSink& sink) {
    if (inner_.root_page_id() == split_page) {
        auto installed =
            install_root(separator, new_page, split_page, split_level, sink);
        if (!installed) return fail_like<void>(installed);
        if (installed.value()) return {};
        // The root changed meanwhile: fall through and post by the
        // normal re-descent.
    }
    const auto target_level =
        static_cast<std::uint16_t>(split_level + 1);
    // The re-descent compares full keys: materialise the
    // separator string (a complete separator is its stored
    // bytes; a chained one streams its chain).
    auto full = chains_.materialise(separator.descriptor());
    if (!full) return fail_like<void>(full);
    auto node = locate(as_bytes(full.value()), /*has_key=*/true, target_level,
                       LatchMode::kWrite);
    if (!node) return fail_like<void>(node);
    PageGuard guard = std::move(node).value();
    const PageImage before = snapshot_of(guard);
    TreePage view(guard.bytes());

    auto seps = read_separators(view);
    const PageId leftmost = view.internal_cell(0).child;
    std::size_t idx = 0;
    while (idx < seps.size()) {
        auto cmp = chains_.compare(seps[idx].descriptor(),
                                   separator.descriptor());
        if (!cmp) return std::unexpected(cmp.error());
        if (cmp.value() > 0) break;
        ++idx;
    }
    // Separator slots start at 1 (slot 0 is the pseudo-cell).
    if (view.insert_internal_cell(idx + 1, separator.descriptor(),
                                  new_page)) {
        return sink.structural_page_changed(guard, before);
    }
    SepData entry;
    entry.key = separator.key;
    entry.key_length = separator.key_length;
    entry.key_chain_head = separator.key_chain_head;
    entry.child = new_page;
    seps.insert(seps.begin() + static_cast<std::ptrdiff_t>(idx),
                std::move(entry));
    return split_internal(std::move(guard), seps, leftmost, target_level,
                          before, sink);
}

std::expected<void, ErrorState> Tree::split_internal(PageGuard node,
                                  const std::vector<SepData>& merged,
                                  PageId leftmost_child,
                                  std::uint16_t level,
                                  const PageImage& node_before,
                                  PageChangeSink& sink) {
    TreePage view(node.bytes());
    const OwnedDescriptor old_high = own_descriptor(view.high_key_descriptor());
    const PageId old_right = view.right_link();
    const PageId node_id = node.page_id();

    const auto mid = choose_internal_split(merged, old_high.stored.size());
    if (!mid) {
        const auto starts = partition_internal(merged, old_high.stored.size());
        if (!starts) return std::unexpected(ErrorState{Error::Corrupt});
        return split_internal_chain(std::move(node), merged, leftmost_child,
                                    level, *starts, old_high.descriptor(),
                                    old_right, node_before, sink);
    }
    const std::size_t m = *mid;
    // The separator at the midpoint moves up to the parent
    // verbatim — its descriptor (chain included) changes owner,
    // per design-mvcc/06 section 4.2 — while the node's own high
    // key, which denotes the same string, gets a fresh copy.
    const SepData up = merged[m];
    auto left_high = copy_for_high_key(chains_, sink, up.descriptor());
    if (!left_high) return fail_like<void>(left_high);

    auto allocated = inner_.allocate_page();
    if (!allocated) return fail_like<void>(allocated);
    const PageId sibling_id = allocated.value();
    auto fetched = inner_.pool.new_page(sibling_id, LatchMode::kWrite);
    if (!fetched) return fail_like<void>(fetched);
    PageGuard sibling = std::move(fetched).value();

    // The right sibling: separators after the one that moves up;
    // its leftmost child is the moved-up separator's child.
    {
        TreePage::init(sibling.bytes(), PageType::kInternal, level,
                       old_high.descriptor());
        TreePage sv(sibling.bytes());
        sv.set_right_link(old_right);
        if (!sv.set_leftmost_child(merged[m].child)) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        for (std::size_t i = m + 1; i < merged.size(); ++i) {
            if (!sv.insert_internal_cell(i - m, merged[i].descriptor(),
                                         merged[i].child)) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
        }
        auto reported = sink.page_created(sibling);
        if (!reported) return reported;
    }
    // The node keeps the separators before the moved-up one; its
    // high key denotes the moved-up separator's string.
    {
        TreePage::init(node.bytes(), PageType::kInternal, level,
                       left_high.value().descriptor());
        TreePage nv(node.bytes());
        nv.set_right_link(sibling_id);
        if (!nv.set_leftmost_child(leftmost_child)) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        for (std::size_t i = 0; i < m; ++i) {
            if (!nv.insert_internal_cell(i + 1, merged[i].descriptor(),
                                         merged[i].child)) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
        }
        auto reported = sink.structural_page_changed(node, node_before);
        if (!reported) return reported;
    }
    sibling = PageGuard{};
    node = PageGuard{};
    return post_separator(up, sibling_id, node_id, level, sink);
}

std::expected<void, ErrorState> Tree::split_leaf_chain(PageGuard leaf,
                                    const std::vector<LeafData>& merged,
                                    const std::vector<std::size_t>& starts,
                                    const KeyDescriptor& old_high,
                                    PageId old_right,
                                    const PageImage& leaf_before,
                                    PageChangeSink& sink) {
    const PageId leaf_id = leaf.page_id();
    const std::size_t groups = starts.size() - 1;
    // A chain partition has at least two groups by construction;
    // anything less would read past the merged sequence below.
    if (groups < 2) return std::unexpected(ErrorState{Error::Corrupt});
    const OwnedDescriptor old_high_owned = own_descriptor(old_high);
    // Derive every boundary separator (and every group's high-key
    // copy of it) before any page is rebuilt, as in split_leaf.
    std::vector<SepData> separators;
    std::vector<OwnedDescriptor> highs;
    for (std::size_t g = 0; g + 1 < groups; ++g) {
        auto sep = derive_separator(chains_, sink,
                                    merged[starts[g + 1] - 1],
                                    merged[starts[g + 1]]);
        if (!sep) return fail_like<void>(sep);
        auto high = copy_for_high_key(chains_, sink,
                                      sep.value().descriptor());
        if (!high) return fail_like<void>(high);
        separators.push_back(std::move(sep).value());
        highs.push_back(std::move(high).value());
    }
    // Allocate every sibling first (the allocator takes no pool
    // pins), so each page can be built with its right link known.
    std::vector<PageId> ids{leaf_id};
    for (std::size_t g = 1; g < groups; ++g) {
        auto allocated = inner_.allocate_page();
        if (!allocated) return fail_like<void>(allocated);
        ids.push_back(allocated.value());
    }
    // Build the siblings one guard at a time (pins: the leaf plus
    // one sibling). A failure here leaves the leaf untouched and
    // the built siblings unreachable.
    for (std::size_t g = 1; g < groups; ++g) {
        auto fetched = inner_.pool.new_page(ids[g], LatchMode::kWrite);
        if (!fetched) return fail_like<void>(fetched);
        PageGuard guard = std::move(fetched).value();
        const bool last = (g + 1 == groups);
        TreePage::init(guard.bytes(), PageType::kLeaf, /*level=*/0,
                       last ? old_high_owned.descriptor()
                            : highs[g].descriptor());
        TreePage sv(guard.bytes());
        sv.set_right_link(last ? old_right : ids[g + 1]);
        for (std::size_t i = starts[g]; i < starts[g + 1]; ++i) {
            if (!sv.insert_leaf_cell(i - starts[g],
                                     page_cell_of(merged[i]))) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
        }
        auto reported = sink.page_created(guard);
        if (!reported) return reported;
    }
    // The leaf keeps group 0.
    {
        TreePage::init(leaf.bytes(), PageType::kLeaf, /*level=*/0,
                       highs[0].descriptor());
        TreePage lv(leaf.bytes());
        lv.set_right_link(ids[1]);
        for (std::size_t i = 0; i < starts[1]; ++i) {
            if (!lv.insert_leaf_cell(i, page_cell_of(merged[i]))) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
        }
        auto reported = sink.structural_page_changed(leaf, leaf_before);
        if (!reported) return reported;
    }
    leaf = PageGuard{};
    // Post one separator per new sibling, in key order.
    for (std::size_t g = 1; g < groups; ++g) {
        auto posted = post_separator(separators[g - 1], ids[g], leaf_id,
                                     /*split_level=*/0, sink);
        if (!posted) return posted;
    }
    return {};
}

std::expected<void, ErrorState> Tree::split_internal_chain(
    PageGuard node, const std::vector<SepData>& merged,
    PageId leftmost_child, std::uint16_t level,
    const std::vector<std::size_t>& starts,
    const KeyDescriptor& old_high, PageId old_right,
    const PageImage& node_before, PageChangeSink& sink) {
    const PageId node_id = node.page_id();
    const std::size_t groups = starts.size() - 1;
    // A chain partition has at least two groups by construction;
    // anything less would read past the merged sequence below.
    if (groups < 2) return std::unexpected(ErrorState{Error::Corrupt});
    const OwnedDescriptor old_high_owned = own_descriptor(old_high);
    // Every group's high key denotes its cut separator's string
    // (the last group's is the old high key): write the copies
    // before any page is rebuilt, as in split_internal. The cut
    // separators themselves move up verbatim later.
    std::vector<OwnedDescriptor> highs;
    for (std::size_t g = 0; g + 1 < groups; ++g) {
        auto high = copy_for_high_key(
            chains_, sink, merged[starts[g + 1] - 1].descriptor());
        if (!high) return fail_like<void>(high);
        highs.push_back(std::move(high).value());
    }
    std::vector<PageId> ids{node_id};
    for (std::size_t g = 1; g < groups; ++g) {
        auto allocated = inner_.allocate_page();
        if (!allocated) return fail_like<void>(allocated);
        ids.push_back(allocated.value());
    }
    // Sibling group g: leftmost child is the child of the cut
    // separator before it (merged[starts[g] - 1]); its separators
    // are merged[starts[g], starts[g + 1] - 1); its high key is the
    // next cut separator's string, or the old high key for the last
    // group.
    for (std::size_t g = 1; g < groups; ++g) {
        auto fetched = inner_.pool.new_page(ids[g], LatchMode::kWrite);
        if (!fetched) return fail_like<void>(fetched);
        PageGuard guard = std::move(fetched).value();
        const bool last = (g + 1 == groups);
        TreePage::init(guard.bytes(), PageType::kInternal, level,
                       last ? old_high_owned.descriptor()
                            : highs[g].descriptor());
        TreePage sv(guard.bytes());
        sv.set_right_link(last ? old_right : ids[g + 1]);
        if (!sv.set_leftmost_child(merged[starts[g] - 1].child)) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        const std::size_t end = starts[g + 1] - 1;
        for (std::size_t i = starts[g]; i < end; ++i) {
            if (!sv.insert_internal_cell(i - starts[g] + 1,
                                         merged[i].descriptor(),
                                         merged[i].child)) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
        }
        auto reported = sink.page_created(guard);
        if (!reported) return reported;
    }
    // The node keeps group 0 under the first cut separator's string.
    {
        TreePage::init(node.bytes(), PageType::kInternal, level,
                       highs[0].descriptor());
        TreePage nv(node.bytes());
        nv.set_right_link(ids[1]);
        if (!nv.set_leftmost_child(leftmost_child)) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        const std::size_t end = starts[1] - 1;
        for (std::size_t i = 0; i < end; ++i) {
            if (!nv.insert_internal_cell(i + 1, merged[i].descriptor(),
                                         merged[i].child)) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
        }
        auto reported = sink.structural_page_changed(node, node_before);
        if (!reported) return reported;
    }
    node = PageGuard{};
    // Post each cut separator, in key order; each points at the
    // page of the group that follows it.
    for (std::size_t g = 0; g + 1 < groups; ++g) {
        auto posted = post_separator(merged[starts[g + 1] - 1], ids[g + 1],
                                     node_id, level, sink);
        if (!posted) return posted;
    }
    return {};
}

std::expected<bool, ErrorState> Tree::install_root(const SepData& separator,
                                PageId new_page, PageId split_page,
                                std::uint16_t split_level,
                                PageChangeSink& sink) {
    auto allocated = inner_.allocate_page();
    if (!allocated) return fail_like<bool>(allocated);
    const PageId root_id = allocated.value();
    auto fetched = inner_.pool.new_page(root_id, LatchMode::kWrite);
    if (!fetched) return fail_like<bool>(fetched);
    PageGuard guard = std::move(fetched).value();
    {
        TreePage::init(guard.bytes(), PageType::kInternal,
                       static_cast<std::uint16_t>(split_level + 1),
                       KeyDescriptor{});
        TreePage view(guard.bytes());
        if (!view.set_leftmost_child(split_page) ||
            !view.insert_internal_cell(1, separator.descriptor(), new_page)) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        auto reported = sink.page_created(guard);
        if (!reported) return fail_like<bool>(reported);
    }
    guard = PageGuard{};  // the root latch is held only for the swap
    auto swapped = inner_.swap_root_page_id(split_page, root_id);
    if (!swapped) return fail_like<bool>(swapped);
    return swapped.value();
}

// ------------------------------------------------------------------
// Empty-leaf unlink (design-mvcc/05 section 5.4)
// ------------------------------------------------------------------

std::expected<Tree::UnlinkResult, ErrorState> Tree::unlink_empty_leaf(
    PageId leaf_id, PageChangeSink& sink) {
    auto op_ticket = inner_.begin_op_ticket();
    UnlinkResult result;
    if (inner_.is_closed()) {
        return std::unexpected(ErrorState{Error::DbClosed});
    }
    if (leaf_id == inner_.root_page_id()) {
        return result;  // the root is never unlinked (05 section 5.4)
    }

    // Phase 1 — find the parent by structural search. Vacuum
    // addresses the leaf by PageID, not by key, so the search
    // cannot descend by key the way locate() does: it walks the
    // internal pages depth-first, comparing child PageIDs. The
    // descent path is recorded as (page, child slot) frames so
    // phase 2 can find the preceding leaf when the leaf is its
    // parent's leftmost child. Everything concluded here is
    // re-verified under the write latches in phase 3; this
    // phase only narrows down where to look.
    struct Frame {
        PageId page;
        std::size_t slot;
    };
    std::vector<Frame> path;
    PageId parent_id = kNoPage;
    std::size_t leaf_slot = 0;
    {
        std::function<std::expected<bool, ErrorState>(PageId)> search =
            [&](PageId page_id) -> std::expected<bool, ErrorState> {
            auto fetched = inner_.pool.fetch(page_id, LatchMode::kRead);
            if (!fetched) return fail_like<bool>(fetched);
            PageGuard guard = std::move(fetched).value();
            TreePage view(guard.bytes());
            if (view.type() != PageType::kInternal) return false;
            const std::size_t count = view.cell_count();
            for (std::size_t slot = 0; slot < count; ++slot) {
                if (view.internal_cell(slot).child == leaf_id) {
                    parent_id = page_id;
                    leaf_slot = slot;
                    return true;
                }
            }
            for (std::size_t slot = 0; slot < count; ++slot) {
                const PageId child = view.internal_cell(slot).child;
                auto child_fetch =
                    inner_.pool.fetch(child, LatchMode::kRead);
                if (!child_fetch) return fail_like<bool>(child_fetch);
                TreePage child_view(child_fetch.value().bytes());
                if (child_view.type() != PageType::kInternal) continue;
                path.push_back(Frame{page_id, slot});
                auto found = search(child);
                if (!found) return found;
                if (found.value()) return true;
                path.pop_back();
            }
            return false;
        };
        auto found = search(inner_.root_page_id());
        if (!found) return fail_like<UnlinkResult>(found);
        if (!found.value()) return result;  // not in the tree any more
    }

    // Phase 2 — the preceding leaf in right-link order: the
    // rightmost leaf of the subtree just left of the leaf's.
    // When the leaf is its parent's leftmost child, that
    // subtree hangs off the deepest ancestor whose descent slot
    // is not 0; when every slot on the path is 0 the leaf is
    // the tree's leftmost leaf and has no predecessor (nothing
    // points at it, so nothing needs splicing).
    auto rightmost_leaf = [this](PageId subtree_root)
        -> std::expected<PageId, ErrorState> {
        PageId current = subtree_root;
        for (;;) {
            auto fetched = inner_.pool.fetch(current, LatchMode::kRead);
            if (!fetched) return fail_like<PageId>(fetched);
            TreePage view(fetched.value().bytes());
            if (view.type() == PageType::kLeaf) return current;
            current =
                view.internal_cell(view.cell_count() - 1).child;
        }
    };
    std::optional<PageId> predecessor;
    if (leaf_slot > 0) {
        auto parent_fetch =
            inner_.pool.fetch(parent_id, LatchMode::kRead);
        if (!parent_fetch) return fail_like<UnlinkResult>(parent_fetch);
        TreePage parent_view(parent_fetch.value().bytes());
        auto found = rightmost_leaf(
            parent_view.internal_cell(leaf_slot - 1).child);
        if (!found) return fail_like<UnlinkResult>(found);
        predecessor = found.value();
    } else {
        for (auto it = path.rbegin(); it != path.rend(); ++it) {
            if (it->slot == 0) continue;
            auto ancestor_fetch =
                inner_.pool.fetch(it->page, LatchMode::kRead);
            if (!ancestor_fetch) {
                return fail_like<UnlinkResult>(ancestor_fetch);
            }
            TreePage ancestor_view(ancestor_fetch.value().bytes());
            auto found = rightmost_leaf(
                ancestor_view.internal_cell(it->slot - 1).child);
            if (!found) return fail_like<UnlinkResult>(found);
            predecessor = found.value();
            break;
        }
    }

    // Phase 3 — latch in the order 05 section 5.3 names
    // (parent, preceding leaf, leaf), re-verify, splice.
    auto parent_fetch = inner_.pool.fetch(parent_id, LatchMode::kWrite);
    if (!parent_fetch) return fail_like<UnlinkResult>(parent_fetch);
    PageGuard parent_guard = std::move(parent_fetch).value();
    std::optional<PageGuard> pred_guard;
    if (predecessor) {
        auto pred_fetch =
            inner_.pool.fetch(*predecessor, LatchMode::kWrite);
        if (!pred_fetch) return fail_like<UnlinkResult>(pred_fetch);
        pred_guard = std::move(pred_fetch).value();
    }
    auto leaf_fetch = inner_.pool.fetch(leaf_id, LatchMode::kWrite);
    if (!leaf_fetch) return fail_like<UnlinkResult>(leaf_fetch);
    PageGuard leaf_guard = std::move(leaf_fetch).value();

    TreePage parent_view(parent_guard.bytes());
    TreePage leaf_view(leaf_guard.bytes());
    // Any mismatch against the search's conclusions — the leaf
    // refilled, the parent changed shape, the preceding leaf no
    // longer points here — abandons the unlink for this round;
    // vacuum retries on a later one. None of these is an error.
    if (parent_view.type() != PageType::kInternal) return result;
    if (leaf_view.type() != PageType::kLeaf ||
        leaf_view.cell_count() != 0) {
        return result;
    }
    std::optional<std::size_t> slot_now;
    for (std::size_t slot = 0; slot < parent_view.cell_count();
         ++slot) {
        if (parent_view.internal_cell(slot).child == leaf_id) {
            slot_now = slot;
            break;
        }
    }
    if (!slot_now) return result;
    // The parent keeps at least one child: a parent left
    // childless would have to be unlinked itself, and 05
    // section 5.4 leaves shrunken internal pages in place
    // instead (no merge, no root collapse).
    if (parent_view.cell_count() < 2) return result;
    std::optional<TreePage> pred_view;
    if (pred_guard) {
        pred_view.emplace(pred_guard->bytes());
        // Exactly one leaf's right link names the leaf — its
        // immediate predecessor — so this equality is the exact
        // re-verification that the page latched is the one the
        // splice must rewrite.
        if (pred_view->type() != PageType::kLeaf ||
            pred_view->right_link() != leaf_id) {
            return result;
        }
    } else if (*slot_now != 0) {
        // The search found no predecessor, but under the
        // latches the leaf is not its parent's leftmost child:
        // the tree changed shape in between. Retry next round.
        return result;
    }

    PageImage parent_before;
    {
        const auto bytes = parent_guard.bytes();
        std::copy(bytes.begin(), bytes.end(), parent_before.begin());
    }
    std::optional<PageImage> pred_before;
    if (pred_guard) {
        pred_before = PageImage{};
        const auto bytes = pred_guard->bytes();
        std::copy(bytes.begin(), bytes.end(), pred_before->begin());
    }

    const PageId leaf_right = leaf_view.right_link();
    // The predecessor's new image, built BEFORE anything is
    // mutated: the splice extends its key range over the
    // leaf's, so it adopts the leaf's high key (the tree's
    // invariant: a page's high key is its successor's low
    // bound) as well as its right link. The stored high key
    // sits ahead of the slot array, so adopting one of a
    // different stored length means rebuilding the page — the
    // same full-image rebuild the split machinery performs —
    // rather than patching fields. The leaf's high-key chain
    // is adopted with the descriptor (its reference transfers;
    // it is NOT orphaned), so it is reported in the result
    // only when there is no predecessor to adopt it. If the
    // rebuilt page cannot hold the predecessor's cells under
    // the adopted high key (a predecessor filled to the last
    // byte under a shorter old high key), the unlink is
    // abandoned for this round: nothing has been mutated yet.
    std::optional<PageImage> pred_after;
    if (pred_view) {
        pred_after = PageImage{};
        TreePage::init(
            std::span<std::byte, kPageSize>(pred_after.value()),
            PageType::kLeaf, /*level=*/0,
            leaf_view.high_key_descriptor());
        TreePage rebuilt{
            std::span<std::byte, kPageSize>(pred_after.value())};
        rebuilt.set_right_link(leaf_right);
        bool fits = true;
        for (std::size_t i = 0; i < pred_view->cell_count(); ++i) {
            const TreePage::LeafCell cell = pred_view->leaf_cell(i);
            TreePage::LeafCellData data;
            data.key = cell.key;
            data.value = cell.value;
            data.key_length = cell.key_length;
            data.value_length = cell.value_length;
            data.key_chain_head = cell.key_chain_head;
            data.value_chain_head = cell.value_chain_head;
            data.creator = cell.creator;
            data.deleter = cell.deleter;
            data.version_chain_head = cell.version_chain_head;
            if (!rebuilt.insert_leaf_cell(i, data)) {
                fits = false;
                break;
            }
        }
        if (!fits) return result;
    } else {
        result.high_key_chain_head = leaf_view.high_key_chain_head();
    }
    if (*slot_now == 0) {
        // Leftmost child: the right sibling is promoted to
        // leftmost (slot 0's pseudo-cell) and its separator
        // slot is erased — that separator bounded the sibling,
        // which is now bounded by the parent's own low side.
        const TreePage::InternalCell sibling =
            parent_view.internal_cell(1);
        result.separator_chain_head = sibling.key_chain_head;
        if (!parent_view.set_leftmost_child(sibling.child)) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        parent_view.erase_cell(1);
    } else {
        // The separator in the leaf's own slot bounded the
        // leaf; erasing the slot removes separator and child
        // pointer together.
        const TreePage::InternalCell cell =
            parent_view.internal_cell(*slot_now);
        result.separator_chain_head = cell.key_chain_head;
        parent_view.erase_cell(*slot_now);
    }
    // Install the predecessor's rebuilt image, then report the
    // changed pages through the sink, predecessor first: the
    // caller's (tx-0) logging turns each into its FPI (when
    // due) plus an Update record, the physiological form every
    // structural change takes.
    if (pred_guard) {
        auto bytes = pred_guard->bytes();
        std::copy(pred_after->begin(), pred_after->end(), bytes.begin());
        auto reported = sink.structural_page_changed(
            *pred_guard, pred_before.value());
        if (!reported) return fail_like<UnlinkResult>(reported);
    }
    auto reported =
        sink.structural_page_changed(parent_guard, parent_before);
    if (!reported) return fail_like<UnlinkResult>(reported);
    result.unlinked = true;
    return result;
}

// ------------------------------------------------------------------
// Range scan over chains (03 section 8, design-mvcc/01 section 5.2)
// ------------------------------------------------------------------

std::expected<bool, ErrorState> Tree::scan_chains(std::string_view start,
                                    std::string_view end,
                                    const ScanChainsVisitor& visit) {
    auto op_ticket = inner_.begin_op_ticket();
    auto valid_start = validate_key(start, /*allow_empty=*/true);
    if (!valid_start) return fail_like<bool>(valid_start);
    auto valid_end = validate_key(end, /*allow_empty=*/true);
    if (!valid_end) return fail_like<bool>(valid_end);
    if (inner_.is_closed()) {
        return std::unexpected(ErrorState{Error::DbClosed});
    }
    if (!start.empty() && !end.empty() && start >= end) {
        return true;
    }
    const bool has_start = !start.empty();
    const bool has_end = !end.empty();
    const auto start_bytes = as_bytes(start);
    const auto end_bytes = as_bytes(end);

    auto leaf = locate(start_bytes, has_start, /*stop_level=*/0,
                       LatchMode::kRead);
    if (!leaf) return fail_like<bool>(leaf);
    PageGuard guard = std::move(leaf).value();

    std::vector<std::byte> last_key;  // the last FULL key returned
    bool have_last = false;
    for (;;) {
        TreePage view(guard.bytes());
        const KeyDescriptor high = view.high_key_descriptor();
        // Skip a leaf the scan has already passed (possible only
        // if a concurrent split moved its range right; 03 section
        // 8's high-key re-check against the last returned key).
        bool passed = false;
        if (have_last && high.total_length != 0) {
            auto cmp = chains_.compare(high, as_bytes(last_key));
            if (!cmp) return fail_like<bool>(cmp);
            passed = cmp.value() <= 0;  // last_key >= high key
        }
        bool hit_end = false;
        if (!passed) {
            std::size_t i = 0;
            while (i < view.cell_count()) {
                // The chain of the key at slot i: the run of
                // cells sharing its descriptor (01 section 3.1).
                const KeyDescriptor run =
                    leaf_key_descriptor(view.leaf_cell(i));
                std::size_t j = i + 1;
                while (j < view.cell_count() &&
                       same_key_descriptor(
                           leaf_key_descriptor(view.leaf_cell(j)), run)) {
                    ++j;
                }
                if (has_start) {
                    auto cmp = chains_.compare(run, start_bytes);
                    if (!cmp) return fail_like<bool>(cmp);
                    if (cmp.value() < 0) {
                        i = j;
                        continue;
                    }
                }
                if (has_end) {
                    auto cmp = chains_.compare(run, end_bytes);
                    if (!cmp) return fail_like<bool>(cmp);
                    if (cmp.value() >= 0) {
                        hit_end = true;
                        break;
                    }
                }
                // The visitor sees the FULL key (design-mvcc/06
                // section 5.5): materialise the run's string —
                // under the leaf latch, as the evaluation point
                // of 01 section 5.1 prescribes; the chain pages
                // are write-once, so the bytes are stable.
                auto full_key = chains_.materialise(run);
                if (!full_key) return fail_like<bool>(full_key);
                const std::string key(
                    reinterpret_cast<const char*>(full_key.value().data()),
                    full_key.value().size());
                if (!visit(key, read_chain(view, i, j))) {
                    return false;  // stopped early
                }
                last_key = std::move(full_key).value();
                have_last = true;
                i = j;
            }
        }
        if (hit_end) break;
        const PageId right = view.right_link();
        if (right == kNoPage) break;
        if (has_end && high.total_length != 0) {
            auto cmp = chains_.compare(high, end_bytes);
            if (!cmp) return fail_like<bool>(cmp);
            if (cmp.value() >= 0) break;  // everything further >= end
        }
        // Move right by coupling: the next leaf is latched before
        // the current one is released (the fetch happens while
        // `guard` is still held; the move-assignment then releases
        // the old leaf).
        auto next = inner_.pool.fetch(right, LatchMode::kRead);
        if (!next) return fail_like<bool>(next);
        guard = std::move(next).value();
    }
    return true;
}

std::expected<std::vector<Tree::Entry>, ErrorState> Tree::scan_latest(
    std::string_view start, std::string_view end) {
    auto op_ticket = inner_.begin_op_ticket();
    std::vector<Entry> out;
    std::optional<ErrorState> materialise_error;
    auto done = scan_chains(
        start, end,
        [&](std::string_view key, const std::vector<VersionInfo>& chain) {
            if (chain.empty() || chain.front().deleter != 0) return true;
            const VersionInfo& head = chain.front();
            if (head.value_chain_head == 0) {
                out.push_back(Entry{std::string(key), head.value});
                return true;
            }
            auto bytes = chains_.read_chain(head.value_chain_head,
                                            head.value_length,
                                            kChainKindValue);
            if (!bytes) {
                materialise_error = bytes.error();
                return false;  // stop the scan; reported below
            }
            out.push_back(Entry{std::string(key), std::move(bytes).value()});
            return true;
        });
    if (!done) return fail_like<std::vector<Entry>>(done);
    if (materialise_error) return std::unexpected(*materialise_error);
    return out;
}

}  // namespace jomodb
