/-
Meta page codec and copy selection — port of
`src/storage/meta_page.hpp` / `src/storage/meta_page.cpp`
(design-mvcc/03-wal-and-checkpoint-meta.md section 6). The meta
page holds the database's restart state: tree root, page-ID
high-water mark, transaction ID seed, and the checkpoint-derived
pointers (last completed checkpoint, redo start, log start, FSM
snapshot) that let open avoid scanning the whole WAL.

Format version 2 keeps TWO copies of the meta page — page 0
(copy A) and page 1 (copy B) — written alternately with a
generation counter, so a torn write costs at most the update
itself: the other copy still holds the previous state. Tree
pages start at page 2. A version-1 file (single meta page,
magic "JomoDB01") is rejected: its pages fail the checks below
like any other invalid copy, and no migration is provided
(03 section 6.1).

This layer is a pure codec over page images, like the tree page
codec in `JomoDB/Page.lean`: it knows byte formats and copy
selection, nothing about files. DbInner owns the copies'
placement and the publish protocol (write the alternate copy,
then fsync).

Fast restart (03 section 6.4) is what the checkpoint-derived
fields are for. `lastCheckpointLsn` names the EndCheckpoint
record of the last completed checkpoint: open reads that record
directly at that LSN and loads its ATT/DPT snapshots instead of
rebuilding them from the log's beginning, then starts analysis
at the checkpoint's begin LSN. `redoStartLsn` (the redo point
stored by that EndCheckpoint) is where redo starts,
`logStartLsn` bounds analysis below — no log byte below it is
ever read — and `fsmSnapshotLsn` names the newest FSM snapshot
chunk set. With `logSegmentSize` verified against the build's
constant (a mismatch would renumber every LSN), no step of open
scans the retained log beyond the window since the last
checkpoint began. The open dispatch that consumes these fields
is Phase 9; this module is the codec and the copy selection it
starts from.
-/
import JomoDB.Api
import JomoDB.Page

namespace JomoDB

-- ------------------------------------------------------------------
-- Constants (meta_page.hpp)
-- ------------------------------------------------------------------

/-- The on-disk format version written by this build (03
section 6.1: bumped from 1 to 2 for the A/B meta pages). -/
def kFormatVersion : UInt32 := 2

/-- Page ID of meta copy A; tree pages start after both copies. -/
def kMetaCopyAPageId : PageId := 0
/-- Page ID of meta copy B. -/
def kMetaCopyBPageId : PageId := 1
/-- The first page ID available to the tree. -/
def kFirstTreePageId : PageId := 2

/-- The WAL segment size a database is created with, in bytes
(03 sections 5.2 and 6.2). Mirrors the compiled-in default of
the config key `wal.segment_size_bytes` (`Config.lean`): the
value is recorded in every meta page at creation, and open
verifies it, because changing it would renumber every LSN. The
WAL itself is not segmented yet; until it is, this constant is
the only value ever recorded or accepted. -/
def kLogSegmentSize : UInt64 := 16777216  -- 16 MiB

/-- Which physical page holds a meta copy. -/
inductive MetaCopy where
  | a
  | b
deriving DecidableEq, Repr, Inhabited

/-- The page ID of a meta copy (page 0 for A, page 1 for B). -/
def metaCopyPageId : MetaCopy → PageId
  | .a => kMetaCopyAPageId
  | .b => kMetaCopyBPageId

/-- The other meta copy: the one the next publish writes. -/
def otherMetaCopy : MetaCopy → MetaCopy
  | .a => .b
  | .b => .a

-- ------------------------------------------------------------------
-- The decoded content of one meta page (03 section 6.2)
-- ------------------------------------------------------------------

/-- The decoded content of one meta page (03 section 6.2). All
fields are plain values; `encodeMetaPage` lays them out and
seals the checksum. -/
structure MetaPage where
  /-- Increases by 1 on every meta write; of two valid copies
  the higher generation is current. -/
  generation : UInt64 := 0
  /-- Current B-link tree root. -/
  rootPageId : PageId := 0
  /-- Pages in the DB file = the page-ID high-water mark; the
  next PageId to allocate. -/
  pageCount : UInt64 := 0
  /-- Seed for the transaction ID counter at open. -/
  nextTxId : UInt64 := 0
  /-- The EndCheckpoint LSN of the last completed checkpoint
  (03 section 4.1); 0 = no checkpoint has completed. -/
  lastCheckpointLsn : Lsn := 0
  /-- The redo point stored by that EndCheckpoint. -/
  redoStartLsn : Lsn := 0
  /-- The oldest retained log byte; analysis never reads below
  it. -/
  logStartLsn : Lsn := 0
  /-- Segment size the WAL was written with (`kLogSegmentSize`). -/
  logSegmentSize : UInt64 := 0
  /-- LSN of the first chunk of the most recent FsmSnapshot
  chunk set; 0 = no snapshot yet. -/
  fsmSnapshotLsn : Lsn := 0
  /-- Library version that created the file. -/
  createdWithVersion : UInt64 := 0
  /-- Advisory only (03 section 6.2): set by shutdown's final
  meta write, cleared by the first meta write of the next open.
  Recovery's correctness never depends on it. -/
  cleanShutdown : Bool := false
  /-- The log end recorded by shutdown's final meta write;
  meaningful only when `cleanShutdown` is set. -/
  logEndAtShutdown : Lsn := 0
deriving DecidableEq, Repr, Inhabited

-- Field offsets (meta_page.cpp; 03 section 6.2's table). The
-- `meta` prefix keeps them apart from the tree page codec's
-- offsets in `JomoDB/Page.lean`.
private def metaOffMagic : Nat := 0              -- 8: "JomoDB02"
private def metaOffFormatVersion : Nat := 8      -- 4
private def metaOffPageSize : Nat := 12          -- 4
private def metaOffGeneration : Nat := 16        -- 8
private def metaOffRootPageId : Nat := 24        -- 8
private def metaOffPageCount : Nat := 32         -- 8
private def metaOffNextTxId : Nat := 40          -- 8
private def metaOffLastCheckpointLsn : Nat := 48 -- 8
private def metaOffRedoStartLsn : Nat := 56      -- 8
private def metaOffLogStartLsn : Nat := 64       -- 8
private def metaOffLogSegmentSize : Nat := 72    -- 8
private def metaOffFsmSnapshotLsn : Nat := 80    -- 8
private def metaOffCreatedWithVersion : Nat := 88 -- 8
private def metaOffFlags : Nat := 96             -- 1 (+ 7 reserved)
private def metaOffLogEndAtShutdown : Nat := 104 -- 8
private def metaOffChecksum : Nat := 4084        -- 4

private def flagCleanShutdown : UInt8 := 1

/-- The 8-byte magic at offset 0 of every format-2 meta page. -/
private def metaMagic : ByteArray := "JomoDB02".toUTF8

private def magicMatches (img : ByteArray) : Bool :=
  (List.range 8).all fun i => img[i]! == metaMagic[i]!

/-- Lays the fields out in a fresh page image (fully zeroed
first, as the C++ fills its `out` image with zeros) and seals
the checksum (CRC-32C of bytes [0, 4084), stored at offset
4084). -/
def encodeMetaPage (m : MetaPage) : PageImage :=
  let img := zeroPage
  let img := copyRange metaMagic 0 img metaOffMagic 8
  let img := storeU32 img metaOffFormatVersion kFormatVersion
  let img := storeU32 img metaOffPageSize kPageSize.toUInt32
  let img := storeU64 img metaOffGeneration m.generation
  let img := storeU64 img metaOffRootPageId m.rootPageId
  let img := storeU64 img metaOffPageCount m.pageCount
  let img := storeU64 img metaOffNextTxId m.nextTxId
  let img := storeU64 img metaOffLastCheckpointLsn m.lastCheckpointLsn
  let img := storeU64 img metaOffRedoStartLsn m.redoStartLsn
  let img := storeU64 img metaOffLogStartLsn m.logStartLsn
  let img := storeU64 img metaOffLogSegmentSize m.logSegmentSize
  let img := storeU64 img metaOffFsmSnapshotLsn m.fsmSnapshotLsn
  let img := storeU64 img metaOffCreatedWithVersion m.createdWithVersion
  let img := img.set! metaOffFlags
    (if m.cleanShutdown then flagCleanShutdown else 0)
  let img := storeU64 img metaOffLogEndAtShutdown m.logEndAtShutdown
  let crc := (Crc32c.fresh.updateRange img 0 metaOffChecksum).value
  storeU32 img metaOffChecksum crc

/-- Validates one copy: checksum, magic, format version and
page size must all match. Any mismatch is `Error.corrupt` —
which, for a single copy, simply means "this copy is not
usable"; callers deciding the database's fate use
`selectMetaPage` over both copies. -/
def decodeMetaPage (image : PageImage) : Result MetaPage :=
  let stored := loadU32 image metaOffChecksum
  let actual := (Crc32c.fresh.updateRange image 0 metaOffChecksum).value
  if stored != actual then
    .error { error := .corrupt }
  else if !magicMatches image then
    -- A version-1 page (magic "JomoDB01", format version 1)
    -- fails here and at the version check below: format 1 is
    -- rejected, not migrated (03 section 6.1).
    .error { error := .corrupt }
  else if loadU32 image metaOffFormatVersion != kFormatVersion then
    .error { error := .corrupt }
  else if loadU32 image metaOffPageSize != kPageSize.toUInt32 then
    .error { error := .corrupt }
  else
    .ok {
      generation := loadU64 image metaOffGeneration
      rootPageId := loadU64 image metaOffRootPageId
      pageCount := loadU64 image metaOffPageCount
      nextTxId := loadU64 image metaOffNextTxId
      lastCheckpointLsn := loadU64 image metaOffLastCheckpointLsn
      redoStartLsn := loadU64 image metaOffRedoStartLsn
      logStartLsn := loadU64 image metaOffLogStartLsn
      logSegmentSize := loadU64 image metaOffLogSegmentSize
      fsmSnapshotLsn := loadU64 image metaOffFsmSnapshotLsn
      createdWithVersion := loadU64 image metaOffCreatedWithVersion
      cleanShutdown :=
        (image[metaOffFlags]! &&& flagCleanShutdown) != 0
      logEndAtShutdown := loadU64 image metaOffLogEndAtShutdown
    }

-- ------------------------------------------------------------------
-- Copy selection (03 section 6.5's ladder starts here)
-- ------------------------------------------------------------------

/-- The outcome of examining both meta copies at open (03
section 6.5's ladder starts here). Recovery's fallback for the
both-invalid case is a later layer's job; this structure is the
raw result it will consume: which copies validated, and — when
at least one did — the winning (highest-generation) copy and
its content. -/
structure MetaSelection where
  aValid : Bool := false
  bValid : Bool := false
  /-- The copy holding the newest valid content; meaningful
  only when `anyValid`. The next publish writes the OTHER
  copy. -/
  newestCopy : MetaCopy := .a
  /-- The winning copy's decoded content (the C++ field is
  named `meta`; Lean reserves that word, so the port spells it
  `metaPage`); meaningful only when `anyValid`. -/
  metaPage : MetaPage := {}
deriving DecidableEq, Repr, Inhabited

/-- At least one copy validated. -/
def MetaSelection.anyValid (s : MetaSelection) : Bool :=
  s.aValid || s.bValid

/-- Neither copy validated. -/
def MetaSelection.bothInvalid (s : MetaSelection) : Bool :=
  !s.anyValid

/-- Decodes both copies and picks the valid one with the
higher generation. A tie cannot arise from the publish
protocol (creation writes generations 0 and 1, every publish
adds 1 to the alternate copy); if one is ever observed, copy B
wins, so the choice is at least deterministic. -/
def selectMetaPage (copyA copyB : PageImage) : MetaSelection :=
  let a := decodeMetaPage copyA
  let b := decodeMetaPage copyB
  let base : MetaSelection := { aValid := a.isOk, bValid := b.isOk }
  match a, b with
  | .ok ma, .ok mb =>
    -- Both valid: the higher generation is current. A tie
    -- cannot arise from the publish protocol; copy B wins it
    -- so the choice is deterministic (see the header).
    if ma.generation > mb.generation then
      { base with newestCopy := .a, metaPage := ma }
    else
      { base with newestCopy := .b, metaPage := mb }
  | .ok ma, .error _ => { base with newestCopy := .a, metaPage := ma }
  | .error _, .ok mb => { base with newestCopy := .b, metaPage := mb }
  | .error _, .error _ => base

end JomoDB
