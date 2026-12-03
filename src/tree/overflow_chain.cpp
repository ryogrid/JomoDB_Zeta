// Overflow chains: see overflow_chain.hpp for the model.
// This file implements chain writing (batch allocation, then
// in-order publication), strict chain reading, the streaming
// descriptor comparison of design-mvcc/06 section 4.4, and
// unlogged chain freeing (section 5.3).

#include "tree/overflow_chain.hpp"

#include <algorithm>
#include <cstring>
#include <optional>
#include <utility>

namespace jomodb {

namespace {

std::unexpected<ErrorState> corrupt() {
    return std::unexpected(ErrorState{Error::Corrupt});
}

// A forward-only cursor over the bytes a KeyDescriptor
// denotes: the stored prefix first, then the chain's pages,
// fetched one at a time as the read position crosses into
// them. Comparisons (06 section 4.4) run on two cursors, so a
// lookup against a gigabyte key walks only as far as the
// first differing byte.
class DescriptorCursor {
  public:
    DescriptorCursor(DbInner& db, const KeyDescriptor& descriptor)
        : db_(db), descriptor_(descriptor) {}

    // The byte at absolute position `pos` (which must be below
    // the descriptor's total length and non-decreasing across
    // calls).
    std::expected<std::byte, ErrorState> at(std::size_t pos) {
        if (pos < descriptor_.stored.size()) return descriptor_.stored[pos];
        const std::size_t chain_pos = pos - descriptor_.stored.size();
        auto advanced = advance_to(chain_pos);
        if (!advanced) return std::unexpected(advanced.error());
        const OverflowPage page(page_->bytes());
        return page.payload()[chain_pos - page_begin_];
    }

  private:
    // Fetches chain pages until the current page covers chain
    // offset `chain_pos`.
    std::expected<void, ErrorState> advance_to(std::size_t chain_pos) {
        if (!started_) {
            auto fetched = fetch(descriptor_.chain_head);
            if (!fetched) return std::unexpected(fetched.error());
            started_ = true;
        }
        while (true) {
            const OverflowPage page(page_->bytes());
            if (chain_pos < page_begin_ + page.payload_length()) return {};
            if (page.next_page() == 0) return corrupt();
            page_begin_ += page.payload_length();
            auto fetched = fetch(page.next_page());
            if (!fetched) return std::unexpected(fetched.error());
        }
    }

    std::expected<void, ErrorState> fetch(PageId id) {
        auto guard = db_.pool.fetch(id, LatchMode::kRead);
        if (!guard) return std::unexpected(guard.error());
        if (!OverflowPage::is_overflow_image(guard.value().bytes())) {
            return corrupt();
        }
        // The cursor only ever walks key descriptors, so every
        // page it reaches must be a key-chain page (06 section
        // 2's page format), as in read_chain.
        if (OverflowPage(guard.value().bytes()).kind() !=
            kChainKindKey) {
            return corrupt();
        }
        page_ = std::move(guard).value();
        return {};
    }

    DbInner& db_;
    KeyDescriptor descriptor_;
    std::optional<PageGuard> page_;
    std::size_t page_begin_ = 0;  // chain offset of page_'s payload start
    bool started_ = false;
};

}  // namespace

std::expected<PageId, ErrorState> OverflowChains::write_chain(
    PageChangeSink& sink, std::uint16_t kind, std::span<const std::byte> bytes,
    PageId* head_out) {
    // Precondition of the format: chains exist only for
    // non-empty strings (an empty value is stored in its cell).
    if (bytes.empty()) return corrupt();
    const std::size_t page_count =
        (bytes.size() + kOverflowPayloadSize - 1) / kOverflowPayloadSize;
    auto allocated = db_.allocate_pages(page_count);
    if (!allocated) return std::unexpected(allocated.error());
    // The batch allocator's IDs are not necessarily consecutive
    // (freed pages are reused before the file extends, 05
    // section 5.5): the chain links each page to the next ID in
    // the list, which is the only consecutiveness the format
    // needs — every reader follows next pointers, never
    // arithmetic.
    const std::vector<PageId>& ids = allocated.value();
    const PageId head = ids.front();
    if (head_out != nullptr) *head_out = head;
    for (std::size_t i = 0; i < page_count; ++i) {
        const PageId id = ids[i];
        const std::size_t begin = i * kOverflowPayloadSize;
        const std::size_t length =
            std::min(kOverflowPayloadSize, bytes.size() - begin);
        const PageId next = (i + 1 < page_count) ? ids[i + 1] : kNoPage;
        auto guard = db_.pool.new_page(id, LatchMode::kWrite);
        if (!guard) return std::unexpected(guard.error());
        OverflowPage::init(guard.value().bytes(), kind, next, bytes.size(),
                           bytes.subspan(begin, length));
        auto published = sink.page_created(guard.value());
        if (!published) return std::unexpected(published.error());
        db_.note_page_kind(id, DbInner::PageKind::kOverflow,
                           DbInner::PageState::kInUse);
    }
    return head;
}

std::expected<PageId, ErrorState> OverflowChains::write_chain_copy(
    PageChangeSink& sink, std::uint16_t kind, const KeyDescriptor& source,
    std::size_t offset, std::size_t length, PageId* head_out) {
    // The copy streams the source through a cursor and stages
    // one output page at a time; the source string itself is
    // never held whole (06 section 7's streaming rule applies
    // to copies too — a separator's source can be a long key).
    if (length == 0 || offset + length > source.total_length) {
        return corrupt();
    }
    const std::size_t page_count =
        (length + kOverflowPayloadSize - 1) / kOverflowPayloadSize;
    auto allocated = db_.allocate_pages(page_count);
    if (!allocated) return std::unexpected(allocated.error());
    // Non-consecutive IDs, as in write_chain above.
    const std::vector<PageId>& ids = allocated.value();
    const PageId head = ids.front();
    if (head_out != nullptr) *head_out = head;
    DescriptorCursor cursor(db_, source);
    std::vector<std::byte> staging;
    staging.reserve(kOverflowPayloadSize);
    for (std::size_t i = 0; i < page_count; ++i) {
        const PageId id = ids[i];
        const std::size_t chunk =
            std::min(kOverflowPayloadSize, length - i * kOverflowPayloadSize);
        staging.clear();
        for (std::size_t j = 0; j < chunk; ++j) {
            auto byte = cursor.at(offset + i * kOverflowPayloadSize + j);
            if (!byte) return std::unexpected(byte.error());
            staging.push_back(byte.value());
        }
        const PageId next = (i + 1 < page_count) ? ids[i + 1] : kNoPage;
        auto guard = db_.pool.new_page(id, LatchMode::kWrite);
        if (!guard) return std::unexpected(guard.error());
        OverflowPage::init(guard.value().bytes(), kind, next, length,
                           staging);
        auto published = sink.page_created(guard.value());
        if (!published) return std::unexpected(published.error());
        db_.note_page_kind(id, DbInner::PageKind::kOverflow,
                           DbInner::PageState::kInUse);
    }
    return head;
}

std::expected<PageId, ErrorState> OverflowChains::write_chain_streaming(
    PageChangeSink& sink, std::uint16_t kind, std::uint64_t total_length,
    const ChunkReader& reader, PageId* head_out) {
    // Same shape as write_chain — batch allocation, in-order
    // publication — but the bytes arrive page by page from the
    // reader, so the staging buffer is one page of payload no
    // matter how long the string is (07 section 7.3).
    if (total_length == 0) return corrupt();
    const std::uint64_t page_count =
        (total_length + kOverflowPayloadSize - 1) / kOverflowPayloadSize;
    auto allocated =
        db_.allocate_pages(static_cast<std::size_t>(page_count));
    if (!allocated) return std::unexpected(allocated.error());
    // Non-consecutive IDs, as in write_chain above.
    const std::vector<PageId>& ids = allocated.value();
    const PageId head = ids.front();
    if (head_out != nullptr) *head_out = head;
    std::vector<std::byte> staging;
    staging.resize(kOverflowPayloadSize);
    for (std::uint64_t i = 0; i < page_count; ++i) {
        const PageId id = ids[static_cast<std::size_t>(i)];
        const std::uint64_t begin = i * kOverflowPayloadSize;
        const std::size_t length = static_cast<std::size_t>(
            std::min<std::uint64_t>(kOverflowPayloadSize, total_length - begin));
        auto filled = reader(begin, std::span<std::byte>(staging.data(), length));
        if (!filled) return std::unexpected(filled.error());
        const PageId next =
            (i + 1 < page_count) ? ids[static_cast<std::size_t>(i + 1)]
                                 : kNoPage;
        auto guard = db_.pool.new_page(id, LatchMode::kWrite);
        if (!guard) return std::unexpected(guard.error());
        OverflowPage::init(guard.value().bytes(), kind, next,
                           static_cast<std::size_t>(total_length),
                           std::span<const std::byte>(staging.data(), length));
        auto published = sink.page_created(guard.value());
        if (!published) return std::unexpected(published.error());
        db_.note_page_kind(id, DbInner::PageKind::kOverflow,
                           DbInner::PageState::kInUse);
    }
    return head;
}

std::expected<std::vector<std::byte>, ErrorState> OverflowChains::read_chain(
    PageId head, std::uint64_t total_length, std::uint16_t kind) const {
    if (head == kNoPage || total_length == 0) return corrupt();
    const std::uint64_t page_count =
        (total_length + kOverflowPayloadSize - 1) / kOverflowPayloadSize;
    std::vector<std::byte> out;
    out.reserve(static_cast<std::size_t>(total_length));
    PageId current = head;
    for (std::uint64_t i = 0; i < page_count; ++i) {
        auto guard = db_.pool.fetch(current, LatchMode::kRead);
        if (!guard) return std::unexpected(guard.error());
        if (!OverflowPage::is_overflow_image(guard.value().bytes())) {
            return corrupt();
        }
        const OverflowPage page(guard.value().bytes());
        if (page.kind() != kind) return corrupt();
        if (page.total_length() != total_length) return corrupt();
        const bool last = i + 1 == page_count;
        const std::uint64_t expected_payload =
            last ? total_length - i * kOverflowPayloadSize
                 : kOverflowPayloadSize;
        if (page.payload_length() != expected_payload) return corrupt();
        if (last ? page.next_page() != kNoPage : page.next_page() == kNoPage) {
            return corrupt();
        }
        const auto payload = page.payload();
        out.insert(out.end(), payload.begin(), payload.end());
        current = page.next_page();
    }
    return out;
}

std::expected<std::vector<std::byte>, ErrorState>
OverflowChains::materialise(const KeyDescriptor& descriptor) const {
    std::vector<std::byte> out(descriptor.stored.begin(),
                               descriptor.stored.end());
    if (descriptor.chain_head == 0) {
        if (out.size() != descriptor.total_length) return corrupt();
        return out;
    }
    if (descriptor.total_length <= descriptor.stored.size()) {
        return corrupt();
    }
    auto rest = read_chain(descriptor.chain_head,
                           descriptor.total_length - descriptor.stored.size(),
                           kChainKindKey);
    if (!rest) return std::unexpected(rest.error());
    out.insert(out.end(), rest.value().begin(), rest.value().end());
    return out;
}

std::expected<int, ErrorState> OverflowChains::compare(
    const KeyDescriptor& descriptor, std::span<const std::byte> target) const {
    const KeyDescriptor target_descriptor{
        target, static_cast<std::uint64_t>(target.size()), kNoPage};
    return compare(descriptor, target_descriptor);
}

std::expected<int, ErrorState> OverflowChains::compare(
    const KeyDescriptor& a, const KeyDescriptor& b) const {
    auto diff = first_difference(a, b);
    if (!diff) return std::unexpected(diff.error());
    const std::size_t i = diff.value();
    const std::uint64_t shared =
        std::min(a.total_length, b.total_length);
    if (i == shared) {
        // One string is a prefix of the other (or they are
        // equal): the shorter one sorts first.
        if (a.total_length == b.total_length) return 0;
        return a.total_length < b.total_length ? -1 : 1;
    }
    DescriptorCursor cursor_a(db_, a);
    DescriptorCursor cursor_b(db_, b);
    auto byte_a = cursor_a.at(i);
    if (!byte_a) return std::unexpected(byte_a.error());
    auto byte_b = cursor_b.at(i);
    if (!byte_b) return std::unexpected(byte_b.error());
    return std::to_integer<unsigned char>(byte_a.value()) <
                   std::to_integer<unsigned char>(byte_b.value())
               ? -1
               : 1;
}

std::expected<std::size_t, ErrorState> OverflowChains::first_difference(
    const KeyDescriptor& a, const KeyDescriptor& b) const {
    const std::uint64_t shared = std::min(a.total_length, b.total_length);
    // The common case decides inside the stored prefixes
    // without touching a page: both descriptors store the
    // first min(total, 64) bytes of their strings.
    const std::size_t prefix_shared = static_cast<std::size_t>(std::min(
        shared, static_cast<std::uint64_t>(std::min(a.stored.size(),
                                                    b.stored.size()))));
    for (std::size_t i = 0; i < prefix_shared; ++i) {
        if (a.stored[i] != b.stored[i]) return i;
    }
    if (shared <= prefix_shared) return static_cast<std::size_t>(shared);
    // The prefixes agree over their whole stored length: walk
    // both chains in step (06 section 4.4 — a comparison never
    // decides equality, or a difference position, from an
    // agreeing prefix).
    DescriptorCursor cursor_a(db_, a);
    DescriptorCursor cursor_b(db_, b);
    for (std::uint64_t i = prefix_shared; i < shared; ++i) {
        auto byte_a = cursor_a.at(static_cast<std::size_t>(i));
        if (!byte_a) return std::unexpected(byte_a.error());
        auto byte_b = cursor_b.at(static_cast<std::size_t>(i));
        if (!byte_b) return std::unexpected(byte_b.error());
        if (byte_a.value() != byte_b.value()) {
            return static_cast<std::size_t>(i);
        }
    }
    return static_cast<std::size_t>(shared);
}

std::expected<void, ErrorState> OverflowChains::free_chain(PageId head) {
    if (head == kNoPage) return {};
    // Enumerate first, mark afterwards: the walk reads the
    // pages, so a page must not be handed to any reuse before
    // its successor is known (this phase never reuses, but the
    // order is the one 06 section 5.3 prescribes for Phase 3).
    std::vector<PageId> pages;
    PageId current = head;
    std::uint64_t bound = 0;  // page-count bound from the head's total
    while (current != kNoPage) {
        auto guard = db_.pool.fetch(current, LatchMode::kRead);
        if (!guard) return std::unexpected(guard.error());
        if (!OverflowPage::is_overflow_image(guard.value().bytes())) {
            break;  // the unpublished tail of a partial chain
        }
        const OverflowPage page(guard.value().bytes());
        if (pages.empty()) {
            bound = (page.total_length() + kOverflowPayloadSize - 1) /
                    kOverflowPayloadSize;
            if (bound == 0) break;
        }
        // The bound is checked BEFORE the page joins the list:
        // a chain longer than its head's declared total (a
        // corrupt cycle, a next pointer looping back) stops the
        // walk without the extra page ever being marked free.
        if (pages.size() >= bound) break;
        pages.push_back(current);
        current = page.next_page();
    }
    for (const PageId id : pages) db_.mark_page_free(id);
    return {};
}

}  // namespace jomodb
