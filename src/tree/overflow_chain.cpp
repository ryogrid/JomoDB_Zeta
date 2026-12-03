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
    // The declared total comes from an on-disk descriptor: a
    // corrupt one must not size the allocation below before a
    // single page is validated. A chain's pages all live in
    // this database file, so no chain can declare more payload
    // than the whole file could hold.
    if (total_length > db_.page_count() * kOverflowPayloadSize) {
        return corrupt();
    }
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

namespace {

// ------------------------------------------------------------------
// Spill batch record codec (design-mvcc/01 section 3.4)
// ------------------------------------------------------------------

// The record fixed part: creator, deleter, value total length,
// value chain head — four 8-byte fields, little-endian like
// every multi-byte integer in the files.
constexpr std::size_t kRecordFixedSize = 32;
constexpr std::size_t kRecOffCreator = 0;
constexpr std::size_t kRecOffDeleter = 8;
constexpr std::size_t kRecOffValueLength = 16;
constexpr std::size_t kRecOffValueChainHead = 24;

void store_u64_at(std::vector<std::byte>& out, std::uint64_t v) {
    for (int i = 0; i < 8; ++i) {
        out.push_back(static_cast<std::byte>((v >> (8 * i)) & 0xFF));
    }
}

std::uint64_t load_u64_at(std::span<const std::byte> in, std::size_t off) {
    std::uint64_t v = 0;
    for (int i = 0; i < 8; ++i) {
        v |= static_cast<std::uint64_t>(
                 std::to_integer<unsigned>(in[off + i]))
             << (8 * i);
    }
    return v;
}

// Appends one record's bytes to the batch's byte string. The
// stored value bytes are the record's whole value when its
// chain head is 0 and nothing otherwise (the representation
// rule the cell format uses too); the caller guarantees the
// ValueData is in that form, as every producer of records
// (spill, batch copy) takes it from a cell or a parsed record.
void append_record(std::vector<std::byte>& out,
                   const VersionRecord& record) {
    store_u64_at(out, record.creator);
    store_u64_at(out, record.deleter);
    store_u64_at(out, record.value.total_length);
    store_u64_at(out, record.value.chain_head);
    out.insert(out.end(), record.value.stored.begin(),
               record.value.stored.end());
}

}  // namespace

std::expected<PageId, ErrorState> OverflowChains::write_batch(
    PageChangeSink& sink, const std::vector<VersionRecord>& records,
    PageId previous_batch_head, PageId* head_out) {
    if (records.empty()) return corrupt();
    std::vector<std::byte> bytes;
    for (const VersionRecord& record : records) {
        append_record(bytes, record);
    }
    // The write_chain shape — batch allocation, in-order
    // publication — with the version-chain kind and the
    // previous-batch link on the first page.
    const std::size_t page_count =
        (bytes.size() + kOverflowPayloadSize - 1) / kOverflowPayloadSize;
    auto allocated = db_.allocate_pages(page_count);
    if (!allocated) return std::unexpected(allocated.error());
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
        OverflowPage::init(guard.value().bytes(), kChainKindVersion, next,
                           bytes.size(),
                           std::span<const std::byte>(bytes.data() + begin,
                                                      length),
                           i == 0 ? previous_batch_head : 0);
        auto published = sink.page_created(guard.value());
        if (!published) return std::unexpected(published.error());
        db_.note_page_kind(id, DbInner::PageKind::kOverflow,
                           DbInner::PageState::kInUse);
    }
    return head;
}

std::expected<BatchContents, ErrorState> OverflowChains::read_batch(
    PageId head) const {
    if (head == kNoPage) return corrupt();
    // The chain walk of read_chain, specialised to a batch:
    // the total length is the batch's own (its first page
    // declares it), and the previous-batch link is read from
    // the first page alongside.
    BatchContents out;
    std::vector<std::byte> bytes;
    PageId current = head;
    std::uint64_t total = 0;
    bool first = true;
    while (current != kNoPage) {
        auto guard = db_.pool.fetch(current, LatchMode::kRead);
        if (!guard) return std::unexpected(guard.error());
        if (!OverflowPage::is_overflow_image(guard.value().bytes())) {
            return corrupt();
        }
        const OverflowPage page(guard.value().bytes());
        if (page.kind() != kChainKindVersion) return corrupt();
        if (first) {
            total = page.total_length();
            if (total == 0) return corrupt();
            // As in read_chain: the batch's declared total
            // comes from disk and must be plausible for this
            // file before it sizes anything.
            if (total > db_.page_count() * kOverflowPayloadSize) {
                return corrupt();
            }
            out.previous_batch_head = page.previous_batch_head();
            bytes.reserve(static_cast<std::size_t>(total));
            first = false;
        } else if (page.total_length() != total) {
            return corrupt();
        }
        const auto payload = page.payload();
        bytes.insert(bytes.end(), payload.begin(), payload.end());
        if (bytes.size() > total) return corrupt();
        out.pages.push_back(current);
        current = page.next_page();
        // A batch's page count is bounded by its declared
        // total, as in read_chain: a next pointer that loops
        // or runs long is damage, not a longer batch.
        if (out.pages.size() >
            (total + kOverflowPayloadSize - 1) / kOverflowPayloadSize) {
            return corrupt();
        }
    }
    if (bytes.size() != total) return corrupt();
    // Parse the record stream: fixed part, then the stored
    // value bytes the fixed part implies. The stream must end
    // exactly on a record boundary.
    std::size_t pos = 0;
    while (pos < bytes.size()) {
        if (bytes.size() - pos < kRecordFixedSize) return corrupt();
        VersionRecord record;
        record.creator = load_u64_at(bytes, pos + kRecOffCreator);
        record.deleter = load_u64_at(bytes, pos + kRecOffDeleter);
        record.value.total_length =
            load_u64_at(bytes, pos + kRecOffValueLength);
        record.value.chain_head =
            load_u64_at(bytes, pos + kRecOffValueChainHead);
        const std::uint64_t stored =
            record.value.chain_head == 0 ? record.value.total_length : 0;
        pos += kRecordFixedSize;
        if (bytes.size() - pos < stored) return corrupt();
        record.value.stored.assign(
            bytes.begin() + static_cast<std::ptrdiff_t>(pos),
            bytes.begin() + static_cast<std::ptrdiff_t>(pos + stored));
        pos += static_cast<std::size_t>(stored);
        out.records.push_back(std::move(record));
    }
    return out;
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
