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
    // count the chain itself holds) — or, on a page whose
    // streamed bit is set (design-mvcc/08 section 3.2), the
    // cumulative length through that page,
    // min(total_length, (i+1) * kOverflowPayloadSize) — payload
    // lengths must sum to exactly that, and the walk must end
    // at a null next pointer after exactly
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
    // Free in the page-kind bookkeeping. The walk's page bound
    // comes from the head page: ceil(its total length / page
    // payload) for a chain written whole, or — for a streamed
    // chain (flags bit 1), whose head declares only its own
    // cumulative length — the file's page count (06 section
    // 5.3's "Enumerating a chain from its head"). Idempotent:
    // freeing the same chain twice, or a head of 0, is a no-op
    // success. The pages' bytes are not touched (no WAL, no
    // write).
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

// The incremental chain writer of design-mvcc/08 section 3: a
// stream_put assembles its value chain page by page as the
// bytes arrive, instead of in one write_chain call. Pages are
// allocated ONE at a time (the total is not known when the
// stream starts, so the batch allocation of write_chain is
// impossible), formatted with the streamed bit (flags bit 1)
// and the cumulative-length convention, and published through
// the caller's sink by the first-publication PageImage rule —
// with publication lagging one page: a page's next pointer is
// set when its successor is allocated, and that is when the
// page is published; finish() publishes the tail. The writer
// retains one page of staging and the head/tail PageIDs —
// never the value (08 section 2.2). The caller registers
// head() in its created_chains when it first becomes nonzero
// (08 section 3.3), so a half-written chain is abort-cleanup
// property from its first page on.
class ChainWriter {
  public:
    explicit ChainWriter(DbInner& db) : db_(db) {}

    // Appends bytes to the chain, flushing (and publishing
    // the predecessor of) each page as it fills. The sink is
    // passed per call because the transaction layer builds a
    // fresh capture sink for each stream call.
    std::expected<void, ErrorState> append(
        PageChangeSink& sink, std::span<const std::byte> bytes);
    // Flushes the final partial page (if any) and publishes
    // the tail page with a null next pointer; returns the
    // chain's head (kNoPage when nothing was ever appended).
    std::expected<PageId, ErrorState> finish(PageChangeSink& sink);
    PageId head() const { return head_; }
    // Bytes appended so far (the chain's total length once
    // finish() has run).
    std::uint64_t total() const { return total_; }

  private:
    // Writes the staging buffer's page frame and makes it the
    // pending (flushed, unpublished) page, publishing the
    // previous pending page with its next pointer set to the
    // freshly allocated page.
    std::expected<void, ErrorState> flush_page(PageChangeSink& sink);
    // Publishes the pending page through the sink with its
    // next pointer set to `next` (0 for the tail, at finish).
    std::expected<void, ErrorState> publish_pending(PageChangeSink& sink,
                                                    PageId next);

    DbInner& db_;
    std::vector<std::byte> staging_;
    PageId head_ = kNoPage;
    PageId pending_ = kNoPage;  // flushed, not yet published
    std::uint64_t flushed_ = 0;  // bytes in flushed pages (incl. pending)
    std::uint64_t total_ = 0;    // bytes appended
    bool finished_ = false;
};

// The streaming strict reader over one chain (design-mvcc/08
// sections 4.2 and 5.2): serves the chain's bytes in order
// through a forward-only cursor, one page at a time — fetch a
// page, copy its payload out, unpin — with read_chain's
// strictness applied per page as it is reached: kind, the
// total-length field (by the cumulative formula when the
// page's streamed bit is set, by equality otherwise), the
// payload length the page's position implies, and the next
// pointer's nullness exactly on the last page. Any deviation
// is Corrupt, and the walk is bounded by
// ceil(total / kOverflowPayloadSize) pages (06 section 7).
class ChainReader {
  public:
    ChainReader(DbInner& db, PageId head, std::uint64_t total_length,
                std::uint16_t kind)
        : db_(db), head_(head), total_(total_length), kind_(kind) {}

    // Copies the next bytes of the chain into `dst` and
    // returns how many were copied: dst.size(), or fewer at
    // the chain's end; 0 once the chain is exhausted.
    std::expected<std::size_t, ErrorState> read(std::span<std::byte> dst);
    std::uint64_t size() const { return total_; }
    std::uint64_t position() const { return served_; }

  private:
    // Fetches and validates the page at the cursor's page
    // index, copying its payload into payload_.
    std::expected<void, ErrorState> load_page();

    DbInner& db_;
    PageId head_;
    std::uint64_t total_;
    std::uint16_t kind_;
    std::uint64_t served_ = 0;
    std::uint64_t page_index_ = 0;  // page payload_ holds
    PageId current_ = kNoPage;      // page payload_ was copied from
    PageId next_ = kNoPage;         // successor named by that page
    std::vector<std::byte> payload_;
    std::size_t page_offset_ = 0;  // read position within payload_
    bool loaded_ = false;
};

}  // namespace jomodb
