/-
Page-image diffing and the page-change sink — port of
`src/tree/page_diff.hpp` and `src/tree/page_change_sink.hpp`:
the byte spans that turn one page image into another (design-mvcc/03
section 2.2), and the reporting channel through which the tree
tells its caller about every page it modifies (design-mvcc/03
section 2.3, 04 section 5).

The diff is shared by the runtime write path (the transaction
layer, `src/core/tx.cpp`, which turns diffs into Update and CLR
records) and by crash recovery (`src/recovery/recovery.cpp`,
whose undo writes CLRs through the same mechanism, and whose redo
applies spans with the splice ported below).

The sink: the tree snapshots every page it is about to modify
and, once the modification is complete — still under the page's
write latch — reports it to a `PageChangeSink` together with the
before-image. The sink (the transaction layer) diffs the two
images into byte spans and appends the physiological WAL record,
then stamps the page with the record's LSN. Reporting under the
latch is what keeps the WAL rule enforceable: the record exists,
and the page carries its LSN, before any write-back of the page
can begin.

The C++ sink implementations land with their own phases, as
there: the transaction layer's `CaptureSink` (tx.cpp, Phase 6),
recovery undo's `RecoveryUndoSink` (recovery.cpp, Phase 5), and
vacuum's `VacuumSink` (vacuum.cpp, Phase 7). This module is the
interface they implement and the diff/splice pair they share.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.BufferPool

namespace JomoDB

-- ------------------------------------------------------------------
-- Log spans (src/wal/log_record.hpp)
-- ------------------------------------------------------------------

/-- One byte range of a physiological log record (C++
`LogSpan`, `src/wal/log_record.hpp`): the `before` bytes of the
page range starting at `offset` are replaced by the `after`
bytes. Spans this module's writer produces are equal-length
overwrites; the codec also admits length-changing spans, and
the splice below applies both forms. The type is C++
`LogRecord`'s field type; it lands here because the diff is
its first consumer — `JomoDB/LogRecord.lean` (Phase 4) uses
the same one. -/
structure LogSpan where
  /-- Byte offset within the 4 KiB page. -/
  offset : UInt16 := 0
  before : ByteArray := ByteArray.empty
  after : ByteArray := ByteArray.empty
  deriving DecidableEq, Inhabited

-- ------------------------------------------------------------------
-- Diffing (src/tree/page_diff.hpp)
-- ------------------------------------------------------------------

/-- Runs of differing bytes separated by at most this many
unchanged bytes are merged into one span (the C++
`kCoalesceGap` in `diff_page_spans`): page edits cluster
(header fields, a slot, a cell), and each span costs a fixed
6-byte header in the record. -/
def kCoalesceGap : Nat := 16

/-- The byte spans in which `afterImage` differs from `before`
(C++ `diff_page_spans`). Every span this writer produces is an
equal-length overwrite (the before and after ranges have the
same length): page edits never move bytes within the page
image the WAL sees, they rewrite ranges in place. The page
stamp field is first normalised to the before-image's stamp in
both images: the stamp is written separately (it becomes the
modifying record's LSN) and never appears inside a span, which
is what lets redo apply spans to a page whose stamp has since
moved on. If the span list would encode larger than a single
whole-page span, it collapses to one: the whole page as a
single span always satisfies the record size bound of 03
section 2.3. -/
def diffPageSpans (before afterImage : PageImage) : Array LogSpan := Id.run do
  let after := TreePage.setPageLsn afterImage (TreePage.pageLsnOf before)
  let mut spans : Array LogSpan := #[]
  let mut i : Nat := 0
  while i < kPageSize do
    if after[i]! == before[i]! then
      i := i + 1
    else
      let start := i
      let mut lastDiff := i
      i := i + 1
      while i < kPageSize do
        if after[i]! != before[i]! then
          lastDiff := i
          i := i + 1
          continue
        if i - lastDiff > kCoalesceGap then break
        i := i + 1
      spans := spans.push
        { offset := start.toUInt16
          before := before.extract start (lastDiff + 1)
          after := after.extract start (lastDiff + 1) }
  let mut encoded : Nat := 0
  for span in spans do
    encoded := encoded + 6 + span.before.size + span.after.size
  if encoded > 6 + 2 * kPageSize then
    return #[{ offset := 0, before := before, after := after }]
  return spans

-- ------------------------------------------------------------------
-- Applying spans (src/recovery/recovery.cpp's splice)
-- ------------------------------------------------------------------

/-- Splices `spans` into `image`: forward (redo) replaces each
span's before-range with its after-range; backward (undo) the
reverse. Span offsets always address the image the splice
starts from. A result that is not exactly one page, or spans
that overlap or run past the page, is `Error.corrupt`. In the
C++ this is recovery.cpp's file-local `splice_spans`, taking
the spans from a `LogRecord`; it lands here, taking the span
list directly, because it is the diff mechanism's other half —
recovery (Phase 5) passes its records' spans. -/
def spliceSpans (image : PageImage) (spans : Array LogSpan)
    (forward : Bool) : Result PageImage := Id.run do
  let mut out : ByteArray := ByteArray.empty
  let mut cursor : Nat := 0
  for span in spans do
    let replaced := if forward then span.before else span.after
    let replacement := if forward then span.after else span.before
    let off := span.offset.toNat
    if off < cursor || off + replaced.size > kPageSize then
      return .error { error := .corrupt }
    out := out ++ image.extract cursor off
    out := out ++ replacement
    cursor := off + replaced.size
  out := out ++ image.extract cursor image.size
  if out.size != kPageSize then
    return .error { error := .corrupt }
  return .ok out

-- ------------------------------------------------------------------
-- The page-change sink (src/tree/page_change_sink.hpp)
-- ------------------------------------------------------------------

/-- Page-change reporting between the tree layer and its caller
(C++ `PageChangeSink`): a structure of the four callbacks, on
the buffer pool's WAL-hook pattern — the C++ abstract class's
implementations are records of closures over their own state.
Three kinds of change are reported separately because the WAL
treats them differently:

- `dataPageChanged`: the page holding the key the operation
  directly wrote (a put/erase target leaf). During rollback
  this is the compensation proper and becomes the transaction's
  CLR; during forward execution it is a plain Update.
- `structuralPageChanged`: a page changed by split machinery
  (a split's source page, a separator posting, a chain split's
  source). Forward execution logs these as Updates of the
  triggering transaction; during rollback/recovery undo they
  are nested top actions and are logged redo-only under
  transaction 0 (03 section 2.6).
- `pageCreated`: a newly allocated page, fully built under the
  guard. It is logged as an as-published PageImage record (03
  section 3.1, trigger 2), never as a diff.
- `pageRewrite`: a page whose whole current image is the
  change — logged as a system PageRewrite post-image record
  (03 section 2.6). The tree asks for this form for exactly one
  thing: switching a version batch's inbound link during a
  batch copy (design-mvcc/01 section 3.4) — the leaf's version
  chain head, or a newer batch's previous-batch field — where
  the copy's compensation lives in the new batch's pages, not
  in the link page's bytes. A batch copy is a nested top
  action, so sinks that log for a transaction record the fact
  alongside (the caller then owes the dummy CLR that closes
  it). No FPI precedes a PageRewrite: it is a post-image (06
  section 5.1).

The C++ class is abstract in the first three callbacks and
gives `page_rewrite` a default that refuses; the structure
mirrors that — `pageRewrite` has the refusing default, so a
sink that serves no batch-copy path omits the field. Only
sinks that serve paths which can perform a batch copy (the
transaction layer's undo sink, recovery's undo sink) override
it — a forward-path sink never sees the call, because batch
copies happen only inside undo and vacuum, and vacuum does
not drive the tree's compensation paths.

The chain layer's one use of the sink is `pageCreated`, whose
field type is exactly the `PageGuard → IO (Result Unit)`
parameter `JomoDB/OverflowChain.lean`'s write operations take:
callers pass `sink.pageCreated` there, so that module needed
no change when the full sink landed. -/
structure PageChangeSink where
  /-- The page that holds the key the operation wrote, after
  the modification. `before` is the page image from before the
  modification, taken under the same guard. -/
  dataPageChanged : PageGuard → PageImage → IO (Result Unit)
  /-- A page modified by split machinery; same contract as
  `dataPageChanged`. -/
  structuralPageChanged : PageGuard → PageImage → IO (Result Unit)
  /-- A newly allocated page, fully built under the guard. -/
  pageCreated : PageGuard → IO (Result Unit)
  /-- The guard's page, already carrying its final image, is
  published whole as a system PageRewrite (see the structure
  comment). The default refuses with `Error.corrupt`, as the
  C++ default does. -/
  pageRewrite : PageGuard → IO (Result Unit) :=
    fun _ => return .error { error := .corrupt }

end JomoDB
