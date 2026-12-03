#pragma once

// Page-change reporting between the tree layer and its caller
// (design-mvcc/03 section 2.3, 04 section 5): the tree snapshots
// every page it is about to modify and, once the modification is
// complete — still under the page's write latch — reports it to a
// PageChangeSink together with the before-image. The sink (the
// transaction layer, core/tx.cpp) diffs the two images into byte
// spans and appends the physiological WAL record, then stamps the
// page with the record's LSN. Reporting under the latch is what
// keeps the WAL rule enforceable: the record exists, and the page
// carries its LSN, before any write-back of the page can begin.
//
// Three kinds of change are reported separately because the WAL
// treats them differently:
//
//   - data_page_changed: the page holding the key the operation
//     directly wrote (a put/erase target leaf). During rollback
//     this is the compensation proper and becomes the transaction's
//     CLR; during forward execution it is a plain Update.
//   - structural_page_changed: a page changed by split machinery
//     (a split's source page, a separator posting, a chain split's
//     source). Forward execution logs these as Updates of the
//     triggering transaction (the Phase 1 choice in the task
//     brief); during rollback/recovery undo they are nested top
//     actions and are logged redo-only under transaction 0
//     (03 section 2.6).
//   - page_created: a newly allocated page, fully built under the
//     guard. It is logged as an as-published PageImage record
//     (03 section 3.1, trigger 2), never as a diff.
//
//   - page_rewrite: a page whose whole current image is the
//     change — logged as a system PageRewrite post-image record
//     (03 section 2.6). The tree asks for this form for exactly
//     one thing: switching a version batch's inbound link during
//     a batch copy (design-mvcc/01 section 3.4) — the leaf's
//     version chain head, or a newer batch's previous-batch
//     field — where the copy's compensation lives in the new
//     batch's pages, not in the link page's bytes. A batch copy
//     is a nested top action, so sinks that log for a
//     transaction record the fact alongside (the caller then
//     owes the dummy CLR that closes it). No FPI precedes a
//     PageRewrite: it is a post-image (06 section 5.1).

#include <expected>

#include "jomodb/jomodb.hpp"
#include "storage/buffer_pool.hpp"
#include "storage/page.hpp"

namespace jomodb {

class PageChangeSink {
  public:
    virtual ~PageChangeSink() = default;

    // The page that holds the key the operation wrote, after the
    // modification. `before` is the page image from before the
    // modification, taken under the same guard.
    virtual std::expected<void, ErrorState> data_page_changed(
        PageGuard& guard, const PageImage& before) = 0;
    // A page modified by split machinery; same contract.
    virtual std::expected<void, ErrorState> structural_page_changed(
        PageGuard& guard, const PageImage& before) = 0;
    // A newly allocated page, fully built under the guard.
    virtual std::expected<void, ErrorState> page_created(PageGuard& guard) = 0;
    // The guard's page, already carrying its final image, is
    // published whole as a system PageRewrite (see the header
    // comment). The default refuses: only sinks that serve
    // paths which can perform a batch copy (the transaction
    // layer's undo sink, recovery's undo sink) override it —
    // a forward-path sink never sees the call, because batch
    // copies happen only inside undo and vacuum, and vacuum
    // does not drive the tree's compensation paths.
    virtual std::expected<void, ErrorState> page_rewrite(PageGuard& guard) {
        (void)guard;
        return std::unexpected(ErrorState{Error::Corrupt});
    }
};

}  // namespace jomodb
