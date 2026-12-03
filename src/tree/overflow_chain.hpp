#pragma once

// Overflow chains (design-mvcc/06): the byte strings too long
// for a cell — the tail of a long key, a long value, a long
// separator — live in chains of write-once overflow pages
// (page type 3, 4,032 payload bytes each), referenced by head
// PageID from the owning cell or page header. This module is
// the one place that knows how chains are written, read,
// compared and freed; the tree, the version store, the
// transaction layer and recovery all go through it.
//
// The WAL model (06 section 5.1, 03 section 2.7): a chain
// page's only WAL record is the first-publication PageImage
// the caller's PageChangeSink appends from write_chain — there are
// no per-chain or per-page-freeing records. Freeing is direct
// and unlogged (06 section 5.3): free_chain only updates the
// page-kind bookkeeping (core/db_inner.hpp) that Phase 3's
// FSM will consume; the caller guarantees the chain is
// already unreferenced (the reference-removal-first rule).

#include <cstddef>
#include <cstdint>
#include <expected>
#include <functional>
#include <span>
#include <vector>

#include "core/db_inner.hpp"
#include "jomodb/jomodb.hpp"
#include "storage/page.hpp"
#include "tree/page_change_sink.hpp"

namespace jomodb {

// One version record of a spill batch (design-mvcc/01 section
// 3.4): a spilled version's creator/deleter IDs and its value
// representation, in owned form. A batch's byte string is the
// concatenation of its records, newest first; on disk a record
// is a 32-byte fixed part (creator, deleter, value total
// length, value chain head) followed by the stored value bytes
// (the whole value when the chain head is 0, none otherwise —
// the representation rule of design-mvcc/06 section 1.2). The
// key is not stored: a batch belongs to one key, named only by
// the reference that reaches it.
struct VersionRecord {
    TxId creator = 0;
    TxId deleter = 0;
    ValueData value;

    bool operator==(const VersionRecord&) const = default;
};

// The full contents of one spill batch, read strictly (see
// OverflowChains::read_batch): its records in chain order
// (newest first), the previous-batch link its first page
// carries, and the batch's own pages in walk order (the list
// the quarantine marking of 05 section 5.3 enumerates).
struct BatchContents {
    std::vector<VersionRecord> records;
    PageId previous_batch_head = 0;
    std::vector<PageId> pages;
};

class OverflowChains {
  public:
    explicit OverflowChains(DbInner& db) : db_(db) {}

    // Writes `bytes` as a fresh chain of kind `kind`
    // (kChainKindValue / kChainKindKey) and returns its head
    // PageID. The pages are allocated as one batch (so each
    // page's next pointer is known before any page is filled),
    // formatted, and published through `sink` in chain order;
    // *head_out (when given) is set as soon as the allocation
    // lands, before any page is filled, so a caller whose
    // publication fails midway can still enumerate and free
    // the partial chain by that head (free_chain tolerates a
    // chain whose tail was never written). `bytes` must be
    // non-empty: an empty string has no chain.
    std::expected<PageId, ErrorState> write_chain(
        PageChangeSink& sink, std::uint16_t kind, std::span<const std::byte> bytes,
        PageId* head_out = nullptr);
    // The copy form (06 section 4.3): writes the `length`
    // bytes of the string `source` denotes, starting at byte
    // `offset`, as a fresh chain — the operation that gives a
    // split's second owner (a page's high key, a parent's
    // separator cell) its own chain for a string another page
    // already chains. The source may itself be chained or
    // complete; the copy streams it page by page.
    std::expected<PageId, ErrorState> write_chain_copy(
        PageChangeSink& sink, std::uint16_t kind, const KeyDescriptor& source,
        std::size_t offset, std::size_t length, PageId* head_out = nullptr);
    // The streaming form (design-mvcc/07 section 7.3): writes
    // `total_length` bytes produced by `reader` — which fills
    // `out` with the source bytes starting at `offset` — as a
    // fresh chain, one page of staging at a time. This is how a
    // spill-staged payload reaches its chain at commit: the
    // payload crosses the commit path in bounded chunks and is
    // never assembled whole in memory. `*head_out` behaves as
    // in write_chain.
    using ChunkReader =
        std::function<std::expected<void, ErrorState>(
            std::uint64_t offset, std::span<std::byte> out)>;
    std::expected<PageId, ErrorState> write_chain_streaming(
        PageChangeSink& sink, std::uint16_t kind, std::uint64_t total_length,
        const ChunkReader& reader, PageId* head_out = nullptr);

    // Reads the chain at `head` strictly: every page must be a
    // well-formed overflow page of chain kind `kind`
    // (kChainKindValue / kChainKindKey — a page of the other
    // kind is a deviation, per 06 section 2's page format)
    // whose total-length field is `total_length` (the byte
    // count the chain itself holds), payload lengths must sum
    // to exactly that, and the walk must end at a null next
    // pointer after exactly
    // ceil(total_length / kOverflowPayloadSize) pages. Any
    // deviation is Corrupt — a chain is write-once, so a
    // malformed one means the file is damaged, never that the
    // chain is "still being written" (publication is atomic at
    // the referencing record, 06 section 5.2).
    std::expected<std::vector<std::byte>, ErrorState> read_chain(
        PageId head, std::uint64_t total_length, std::uint16_t kind) const;
    // The full byte string a descriptor denotes: its stored
    // bytes followed by its chain's bytes (just the stored
    // bytes when the descriptor is complete). A descriptor with
    // total length 0 materialises to the empty string.
    std::expected<std::vector<std::byte>, ErrorState> materialise(
        const KeyDescriptor& descriptor) const;

    // The ordering primitive of 06 section 4.4: compares the
    // string `descriptor` denotes against `target` (a complete
    // in-memory string) and against another descriptor,
    // returning <0 / 0 / >0. The stored prefix decides whenever
    // it differs; only an agreeing prefix reaches the chain,
    // which is then walked page by page — the full string is
    // never materialised for a comparison. A prefix comparison
    // can therefore never produce a wrong equality: equality
    // requires the totals to match and every byte to agree.
    std::expected<int, ErrorState> compare(
        const KeyDescriptor& descriptor,
        std::span<const std::byte> target) const;
    std::expected<int, ErrorState> compare(const KeyDescriptor& a,
                                           const KeyDescriptor& b) const;
    // The first index at which the two denoted strings differ,
    // or min(total_a, total_b) when one is a prefix of the
    // other (06 section 4.3's separator derivation starts
    // here). Both strings must be non-empty.
    std::expected<std::size_t, ErrorState> first_difference(
        const KeyDescriptor& a, const KeyDescriptor& b) const;

    // Frees the chain at `head` (06 section 5.3): enumerates
    // its pages by walking the next pointers — stopping, not
    // failing, at the first page that is not a well-formed
    // overflow page, which is how the never-published tail of
    // a partially written chain presents — and marks each one
    // Free in the page-kind bookkeeping. Idempotent: freeing
    // the same chain twice, or a head of 0, is a no-op success.
    // The pages' bytes are not touched (no WAL, no write).
    std::expected<void, ErrorState> free_chain(PageId head);

    // Writes `records` (newest first, non-empty) as one spill
    // batch — a chain of kind kChainKindVersion whose byte
    // string is the records' concatenation — with the first
    // page's previous-batch field set to `previous_batch_head`
    // (the next older batch, 0 for none). Publication is the
    // chain rule: pages allocated as one batch, filled in
    // order, each published through `sink` (a first-publication
    // PageImage under the acting context) before any record
    // anywhere names the batch (01 section 3.4's chain-staging
    // rule). *head_out behaves as in write_chain, so a caller
    // whose publication fails midway can free the partial
    // batch (free_chain — a batch, like a value chain, is
    // freed directly while nothing references it yet).
    std::expected<PageId, ErrorState> write_batch(
        PageChangeSink& sink, const std::vector<VersionRecord>& records,
        PageId previous_batch_head, PageId* head_out = nullptr);
    // Reads the batch at `head` strictly, as in read_chain:
    // every page a well-formed overflow page of kind
    // kChainKindVersion, one shared total length, payload
    // lengths summing to exactly it, the page count exact, and
    // the record stream parsing exactly into whole records.
    // Any deviation is Corrupt — a batch is write-once (the
    // previous-batch field of its first page excepted, and that
    // field is link, not content).
    std::expected<BatchContents, ErrorState> read_batch(PageId head) const;

  private:
    DbInner& db_;
};

}  // namespace jomodb
