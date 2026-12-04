/-
Page layer — port of `src/storage/page.hpp` / `src/storage/page.cpp`:
constants and the slotted tree page layout of 02-files-and-pages.md,
with the leaf cell format of design-mvcc/01 section 3.1 as revised
by design-mvcc/06 section 3.1 (versioned cells: a 56-byte fixed part
carrying the total key/value lengths, the overflow chain heads, the
creator/deleter transaction IDs, and the version chain head of 01
section 3.4's spill batches), the internal cell and high-key formats
of design-mvcc/06 section 4.2 (separator descriptors: total length,
chain head, stored prefix), and the overflow page format of
design-mvcc/06 section 2.1. This layer knows byte formats only — no
files, no buffer pool, no tree logic. The meta page codec lives in
`JomoDB/MetaPage.lean` (Phase 2, format version 2 there).

The C++ `TreePage` / `OverflowPage` are mutable views over a
caller-owned page image. Here every operation is a pure function
over the 4 KiB `ByteArray` image: accessors read it, mutators return
the updated image. The byte format is identical (fixed-width
little-endian throughout), so pages written by either implementation
are interchangeable. See PORTING.md.
-/
import JomoDB.Crc32c

namespace JomoDB

/-- Page identifier: the page's index in the DB file. -/
abbrev PageId := UInt64
/-- Log sequence number. -/
abbrev Lsn := UInt64
/-- Transaction identifier. -/
abbrev TxId := UInt64

-- ------------------------------------------------------------------
-- Fixed constants (02-files-and-pages.md section 5, page.hpp).
-- `kMaxKeySize` and `kMaxValueSize` are API-contract constants and
-- live in `JomoDB/Api.lean`.
-- ------------------------------------------------------------------

/-- Page size in bytes: every page image is exactly this long. -/
def kPageSize : Nat := 4096
/-- Tree page header size; the high key's stored bytes follow it. -/
def kHeaderSize : Nat := 64
/-- Slot array entry size (a uint16 page offset). -/
def kSlotSize : Nat := 2
/-- The leaf cell's fixed part (design-mvcc/06 section 3.1): key
total length, key chain head, value total length, value chain head,
creator TxId, deleter TxId, version chain head — seven 8-byte
fields. The version chain head (design-mvcc/01 section 3.4) names
the key's newest spill batch and is meaningful only on the OLDEST
cell of a key's in-leaf segment; it is 0 in every other cell. -/
def kLeafCellOverhead : Nat := 56
/-- The version-spill placement budget (design-mvcc/01 section
3.4): a group-growing operation whose result would exceed the high
mark first spills the group's oldest versions into one overflow
batch, down to at most the low mark. Placement policy, not format. -/
def kVersionSpillHighBytes : Nat := 1536
/-- See `kVersionSpillHighBytes`. -/
def kVersionSpillLowBytes : Nat := 768
/-- The internal cell's fixed part (design-mvcc/06 section 4.2):
separator total length, separator chain head, child PageID — three
8-byte fields, then the stored separator bytes. -/
def kInternalCellOverhead : Nat := 24
/-- Overflow thresholds (design-mvcc/06 section 1.2): a key of at
most `kKeyInlineMax` bytes is stored whole in its cell; a longer
key stores only its first `kKeyPrefixBytes` bytes in the cell and
the rest in a key overflow chain. A value of at most
`kValueInlineMax` bytes is stored in its cell, and only in the
newest version of its key (design-mvcc/06 section 3.4); any other
value lives whole in a value overflow chain. The thresholds are
format constants, not configuration. -/
def kKeyInlineMax : Nat := 1024
/-- See `kKeyInlineMax`. -/
def kKeyPrefixBytes : Nat := 64
/-- See `kKeyInlineMax`. -/
def kValueInlineMax : Nat := 1024
/-- The largest value any leaf can hold: an otherwise empty
rightmost leaf (no high key) with a 1-byte key — header + one slot +
the cell's fixed part + the key byte. -/
def kAbsoluteMaxValueSize : Nat :=
  kPageSize - kHeaderSize - kSlotSize - kLeafCellOverhead - 1

/-- Null PageId (right link "none"). -/
def kNoPage : PageId := 0

/-- A 4 KiB page image. -/
abbrev PageImage := ByteArray

/-- An all-zero page image. -/
def zeroPage : PageImage := ⟨Array.replicate kPageSize 0⟩

/-- Copy `len` bytes of `src` starting at `sOff` into `dst` at
`dOff`, returning the updated `dst`. -/
def copyRange (src : ByteArray) (sOff : Nat) (dst : ByteArray)
    (dOff len : Nat) : ByteArray := Id.run do
  let mut d := dst
  for i in [0:len] do
    d := d.set! (dOff + i) src[sOff + i]!
  return d

-- ------------------------------------------------------------------
-- Little-endian load/store helpers (page.cpp). All multi-byte
-- integers in both files are little-endian (02 section 1); the
-- helpers assemble/disassemble byte by byte.
-- ------------------------------------------------------------------

def loadU16 (img : ByteArray) (off : Nat) : UInt16 :=
  (img[off]!.toUInt16) ||| (img[off + 1]!.toUInt16 <<< 8)

def loadU32 (img : ByteArray) (off : Nat) : UInt32 :=
  (loadU16 img off).toUInt32 ||| ((loadU16 img (off + 2)).toUInt32 <<< 16)

def loadU64 (img : ByteArray) (off : Nat) : UInt64 :=
  (loadU32 img off).toUInt64 ||| ((loadU32 img (off + 4)).toUInt64 <<< 32)

def storeU16 (img : ByteArray) (off : Nat) (v : UInt16) : ByteArray :=
  let img := img.set! off (v &&& 0xFF).toUInt8
  img.set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8

def storeU32 (img : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  let img := storeU16 img off (v &&& 0xFFFF).toUInt16
  storeU16 img (off + 2) ((v >>> 16) &&& 0xFFFF).toUInt16

def storeU64 (img : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  let img := storeU32 img off (v &&& 0xFFFFFFFF).toUInt32
  storeU32 img (off + 4) ((v >>> 32) &&& 0xFFFFFFFF).toUInt32

-- Header field offsets (02 section 3.1, with the high-key fields
-- revised by design-mvcc/06 section 4.2: the stored length stays at
-- 24, the checksum at 28, and the formerly reserved bytes at 32..47
-- become the high key's total length and chain head).
def offType : Nat := 0
def offFlags : Nat := 1
def offLevel : Nat := 2
def offCellCount : Nat := 4
def offContentStart : Nat := 6
def offPageLsn : Nat := 8
def offRightLink : Nat := 16
def offHighKeyLen : Nat := 24
def offChecksum : Nat := 28
def offHighKeyTotal : Nat := 32
def offHighKeyChainHead : Nat := 40

def flagInitialized : UInt8 := 1

-- Leaf cell fixed-part field offsets (design-mvcc/06 section 3.1):
-- seven 8-byte fields, then the stored key bytes, then the stored
-- value bytes.
private def leafOffKeyLength : Nat := 0
private def leafOffKeyChainHead : Nat := 8
private def leafOffValueLength : Nat := 16
private def leafOffValueChainHead : Nat := 24
private def leafOffCreator : Nat := 32
private def leafOffDeleter : Nat := 40
private def leafOffVersionChainHead : Nat := 48

-- Internal cell field offsets (design-mvcc/06 section 4.2).
private def intOffTotalLength : Nat := 0
private def intOffChainHead : Nat := 8
private def intOffChild : Nat := 16
private def intOffStored : Nat := 24

/-- The stored byte count of an internal cell's separator, derived
from its total length (design-mvcc/06 section 1.2: stored =
min(total, kKeyPrefixBytes), with no separate stored length field —
the representation is a pure function of the total). -/
private def internalStoredSize (totalLength : UInt64) : Nat :=
  min totalLength.toNat kKeyPrefixBytes

/-- The stored byte count of a leaf cell's key, derived from its
fixed part (design-mvcc/06 section 1.2). A key whose chain head is
set stores only its prefix. -/
private def leafStoredKeySize (keyLength : UInt64)
    (keyChainHead : PageId) : Nat :=
  if keyChainHead == 0 then keyLength.toNat else kKeyPrefixBytes

/-- The stored byte count of a leaf cell's value, derived from its
fixed part (design-mvcc/06 section 1.2). A value whose chain head
is set stores nothing. -/
private def leafStoredValueSize (valueLength : UInt64)
    (valueChainHead : PageId) : Nat :=
  if valueChainHead == 0 then valueLength.toNat else 0

/-- CRC-32C of the whole tree page with the checksum field treated
as zero (02 section 3.1): three spans, the field contributes four
zero bytes. -/
def pageChecksum (img : ByteArray) : UInt32 :=
  let crc := Crc32c.fresh.updateRange img 0 offChecksum
  let crc := crc.updateRange ⟨#[0, 0, 0, 0]⟩ 0 4
  let crc := crc.updateRange img (offChecksum + 4)
    (kPageSize - (offChecksum + 4))
  crc.value

-- ------------------------------------------------------------------
-- Stored key / value descriptors (design-mvcc/06 sections 1.2,
-- 3.1, 4.2 and 4.4)
-- ------------------------------------------------------------------

/-- A stored key descriptor: the bytes physically stored in a cell
or a page header, the total length of the byte string they denote,
and the overflow chain holding the rest of the string (0 iff the
stored bytes are the whole string). A total length of 0 denotes "no
string" (the leftmost pseudo-cell, a page with no high key); real
keys and separators are never empty. The representation is a pure
function of the string and the section 1.2 thresholds: stored length
is the total length when the chain head is 0, else
`kKeyPrefixBytes`. -/
structure KeyDescriptor where
  stored : ByteArray
  totalLength : UInt64 := 0
  chainHead : PageId := 0
  deriving DecidableEq, Inhabited

namespace KeyDescriptor

/-- Whether the stored bytes are the whole string. -/
def complete (d : KeyDescriptor) : Bool := d.chainHead == 0

end KeyDescriptor

/-- The owned form of a version's value representation
(design-mvcc/06 sections 1.2 and 3.1): the bytes stored in the
version's cell (the whole value when `chainHead` is 0, nothing when
it is not), the value's total length, and the value overflow chain's
head PageID (0 iff the value is stored in the cell). -/
structure ValueData where
  stored : ByteArray
  totalLength : UInt64 := 0
  chainHead : PageId := 0
  deriving DecidableEq, Inhabited

-- ------------------------------------------------------------------
-- Tree page (pages >= 2; pages 0 and 1 are the meta copies,
-- `JomoDB/MetaPage.lean`), 02-files-and-pages.md section 3.
-- ------------------------------------------------------------------

/-- Page type byte: 1 = leaf, 2 = internal, 3 = overflow
(design-mvcc/06 section 2.1). -/
inductive PageType where
  | leaf
  | internal
  | overflow
  deriving DecidableEq, Repr, Inhabited

namespace PageType

def toByte : PageType → UInt8
  | .leaf => 1
  | .internal => 2
  | .overflow => 3

/-- The C++ `type()` casts the byte to the enum, so a byte that
names no page type still compares unequal to `kLeaf` and falls into
the internal branch of the cell-size parser. That is mirrored here:
1 reads as leaf, 3 as overflow, and every other byte as internal. -/
def ofByte (b : UInt8) : PageType :=
  if b == 1 then .leaf else if b == 3 then .overflow else .internal

end PageType

/- Operations on a tree page image (the C++ `TreePage` view).
Mutators return the updated image; the insert operations return
`none` when the cell does not fit even after compaction — the tree
treats that as the split trigger (03 section 5), so it is not an
error at this layer. The C++ precondition asserts (slot ranges,
descriptor shapes) are not checked, as in the original port: they
are documented on each operation instead.

The readers mirror the C++ defensive clamping: the parsers run on
pages whose damage the open path deliberately tolerates (03 section
3.2), so no on-page count, offset, or length is trusted past the
page end. -/
namespace TreePage

/-- Formats the image as an empty page of the given type and level
with the given high key (a descriptor with total length 0 = no high
key, the rightmost node on its level). The checksum field is left
zero; whoever writes the page to disk seals it first (the buffer
pool's write-back seals its copy; see 04 section 5). Precondition:
the descriptor's stored bytes are the first
min(total_length, kKeyPrefixBytes) bytes of the high key (its whole
length when the chain head is 0). -/
def init (type : PageType) (level : UInt16) (highKey : KeyDescriptor) :
    PageImage := Id.run do
  let mut img := zeroPage
  img := img.set! offType type.toByte
  img := img.set! offFlags flagInitialized
  img := storeU16 img offLevel level
  img := storeU16 img offCellCount 0
  img := storeU16 img offContentStart kPageSize.toUInt16
  img := storeU16 img offHighKeyLen highKey.stored.size.toUInt16
  img := storeU64 img offHighKeyTotal highKey.totalLength
  img := storeU64 img offHighKeyChainHead highKey.chainHead
  img := copyRange highKey.stored 0 img kHeaderSize highKey.stored.size
  return img

/-- The checksum covers the whole page with the checksum field
treated as zero (02 section 3.1). -/
def verifyChecksum (image : ByteArray) : Bool :=
  loadU32 image offChecksum == pageChecksum image

/-- Seals the checksum field over the current bytes. -/
def sealChecksum (img : PageImage) : PageImage :=
  storeU32 img offChecksum (pageChecksum img)

-- Header fields.

def type (img : ByteArray) : PageType := PageType.ofByte img[offType]!

def level (img : ByteArray) : UInt16 := loadU16 img offLevel

def cellCount (img : ByteArray) : Nat := (loadU16 img offCellCount).toNat

def contentStart (img : ByteArray) : Nat :=
  (loadU16 img offContentStart).toNat

def pageLsn (img : ByteArray) : Lsn := loadU64 img offPageLsn

/-- The page LSN of an image the caller holds only const (the C++
`page_lsn_of`): the same field `pageLsn` reads. Every image is a
value here, so this is the same function; it exists for parity with
the C++ surface. -/
def pageLsnOf (img : ByteArray) : Lsn := loadU64 img offPageLsn

def setPageLsn (img : PageImage) (lsn : Lsn) : PageImage :=
  storeU64 img offPageLsn lsn

def rightLink (img : ByteArray) : PageId := loadU64 img offRightLink

def setRightLink (img : PageImage) (page : PageId) : PageImage :=
  storeU64 img offRightLink page

/-- The high key's stored length (design-mvcc/06 section 4.2: the
stored prefix at offset 64, its length at offset 24). -/
def highKeyLength (img : ByteArray) : Nat :=
  (loadU16 img offHighKeyLen).toNat

/-- The high key's stored bytes, clamped to the page: a damaged
page can claim more bytes than the page holds, and yields a
truncated (but in-bounds) result instead of an out-of-page view. A
well-formed page's high key always fits, so the clamp is a no-op
there. -/
def highKey (img : ByteArray) : ByteArray :=
  let stored := min (highKeyLength img) (kPageSize - kHeaderSize)
  img.extract kHeaderSize (kHeaderSize + stored)

/-- The high key's total length (offset 32). -/
def highKeyTotalLength (img : ByteArray) : UInt64 :=
  loadU64 img offHighKeyTotal

/-- The high key's overflow chain head (offset 40). -/
def highKeyChainHead (img : ByteArray) : PageId :=
  loadU64 img offHighKeyChainHead

/-- The high key as a descriptor. -/
def highKeyDescriptor (img : ByteArray) : KeyDescriptor :=
  { stored := highKey img
    totalLength := highKeyTotalLength img
    chainHead := highKeyChainHead img }

def slotsBegin (img : ByteArray) : Nat :=
  kHeaderSize + highKeyLength img

/-- The free gap between the end of the slot array and
content_start. Holes left by erased cells are not included. -/
def freeSpace (img : ByteArray) : Nat :=
  contentStart img - (slotsBegin img + kSlotSize * cellCount img)

/-- The offset stored in `slot`'s slot-array entry. On a damaged
page the entry can fall outside the page; offset 0 is reported
then — parsing proceeds on in-bounds bytes (the header, misread as
a cell) and the damage surfaces through the ordinary value checks,
never through an out-of-page read. -/
def slotOffset (img : ByteArray) (slot : Nat) : Nat :=
  let pos := slotsBegin img + kSlotSize * slot
  if pos + kSlotSize > kPageSize then 0
  else (loadU16 img pos).toNat

def writeSlot (img : PageImage) (slot : Nat) (offset : Nat) :
    PageImage :=
  let pos := slotsBegin img + kSlotSize * slot
  if pos + kSlotSize > kPageSize then img
  else storeU16 img pos offset.toUInt16

/-- The content size of the cell at byte `offset` in the page,
derived from the cell's own fixed part. A cell whose fixed part
does not fit at its offset, or whose declared stored bytes run
past the page end, is damaged: only what genuinely remains in the
page is reported. -/
def cellSizeAt (img : ByteArray) (offset : Nat) : Nat :=
  if offset ≥ kPageSize then 0
  else
    let remaining := kPageSize - offset
    if type img == .leaf then
      if remaining < kLeafCellOverhead then 0
      else
        let k := loadU64 img (offset + leafOffKeyLength)
        let kHead := loadU64 img (offset + leafOffKeyChainHead)
        let v := loadU64 img (offset + leafOffValueLength)
        let vHead := loadU64 img (offset + leafOffValueChainHead)
        let size := kLeafCellOverhead +
          min (leafStoredKeySize k kHead) kPageSize +
          min (leafStoredValueSize v vHead) kPageSize
        min size remaining
    else
      if remaining < kInternalCellOverhead then 0
      else
        let total := loadU64 img (offset + intOffTotalLength)
        min (kInternalCellOverhead + internalStoredSize total) remaining

/-- Sum of the live cell content sizes (holes excluded). -/
def liveContentBytes (img : ByteArray) : Nat := Id.run do
  let mut total := 0
  for i in [0:cellCount img] do
    total := total + cellSizeAt img (slotOffset img i)
  return total

/-- Would a cell of this content size fit, compacting first if
needed? (02 section 5's fit rule, at page granularity.) -/
def fits (img : ByteArray) (cellContentSize : Nat) : Bool :=
  let used := kHeaderSize + highKeyLength img +
    kSlotSize * (cellCount img + 1) + liveContentBytes img +
    cellContentSize
  decide (used ≤ kPageSize)

/-- The content bytes of the cell in `slot` (`slotOffset` and
`cellSizeAt` are both page-bounded, so the result is always inside
the page). -/
def cellContent (img : ByteArray) (slot : Nat) : ByteArray :=
  let off := slotOffset img slot
  img.extract off (off + cellSizeAt img off)

/-- One leaf cell, decoded (design-mvcc/06 section 3.1). The total
lengths are the full key/value lengths; `key` and `value` are the
bytes stored in this cell — the whole key or value when the
matching chain head is 0, a key prefix (or nothing, for a value)
when it is not. On a damaged page the stored spans are clamped to
the bytes the cell actually has in the page; a cell whose fixed
part does not fit decodes as an empty cell. -/
structure LeafCell where
  keyLength : UInt64 := 0
  keyChainHead : PageId := 0
  valueLength : UInt64 := 0
  valueChainHead : PageId := 0
  creator : TxId := 0
  deleter : TxId := 0
  /-- The newest spill batch of this key's version group
  (design-mvcc/01 section 3.4); meaningful only on the group's
  oldest cell, 0 elsewhere. -/
  versionChainHead : PageId := 0
  key : ByteArray := ByteArray.empty
  value : ByteArray := ByteArray.empty
  deriving DecidableEq, Inhabited

def leafCell (img : ByteArray) (slot : Nat) : LeafCell :=
  let content := cellContent img slot
  if content.size < kLeafCellOverhead then
    -- The cell's fixed part does not fit in the page (damaged slot
    -- offset or length fields): decode as an empty cell rather
    -- than reading past the content.
    {}
  else
    let keyLength := loadU64 content leafOffKeyLength
    let keyChainHead := loadU64 content leafOffKeyChainHead
    let valueLength := loadU64 content leafOffValueLength
    let valueChainHead := loadU64 content leafOffValueChainHead
    -- The stored sizes derive from the declared total lengths; on
    -- a damaged page they can exceed the bytes the cell actually
    -- has in the page. Clamp both spans to the content (a
    -- well-formed cell never triggers the clamp).
    let avail := content.size - kLeafCellOverhead
    let storedKey := min (leafStoredKeySize keyLength keyChainHead) avail
    let storedValue :=
      min (leafStoredValueSize valueLength valueChainHead)
        (avail - storedKey)
    { keyLength := keyLength
      keyChainHead := keyChainHead
      valueLength := valueLength
      valueChainHead := valueChainHead
      creator := loadU64 content leafOffCreator
      deleter := loadU64 content leafOffDeleter
      versionChainHead := loadU64 content leafOffVersionChainHead
      key := content.extract kLeafCellOverhead
        (kLeafCellOverhead + storedKey)
      value := content.extract (kLeafCellOverhead + storedKey)
        (kLeafCellOverhead + storedKey + storedValue) }

/-- The write-side form of a leaf cell: everything `insertLeafCell`
needs. The key/value arrays are the STORED bytes; the totals are
the full lengths (equal to the array sizes whenever the matching
chain head is 0). -/
structure LeafCellData where
  key : ByteArray
  value : ByteArray
  keyLength : UInt64 := 0
  valueLength : UInt64 := 0
  keyChainHead : PageId := 0
  valueChainHead : PageId := 0
  creator : TxId := 0
  deleter : TxId := 0
  versionChainHead : PageId := 0
  deriving DecidableEq, Inhabited

/-- One internal cell, decoded (design-mvcc/06 section 4.2): `key`
is the stored separator bytes (empty for slot 0, the pseudo-cell),
`keyLength` the separator string's total length, `keyChainHead` its
overflow chain (0 iff the separator is fully stored). A cell whose
fixed part does not fit decodes as an empty cell. -/
structure InternalCell where
  key : ByteArray := ByteArray.empty
  keyLength : UInt64 := 0
  keyChainHead : PageId := 0
  child : PageId := 0
  deriving DecidableEq, Inhabited

namespace InternalCell

/-- The cell's separator as a key descriptor. -/
def descriptor (c : InternalCell) : KeyDescriptor :=
  { stored := c.key, totalLength := c.keyLength, chainHead := c.keyChainHead }

end InternalCell

def internalCell (img : ByteArray) (slot : Nat) : InternalCell :=
  let content := cellContent img slot
  if content.size < kInternalCellOverhead then
    -- As in `leafCell`: a fixed part that does not fit means a
    -- damaged page; decode as an empty cell.
    {}
  else
    let keyLength := loadU64 content intOffTotalLength
    { key := content.extract kInternalCellOverhead
        (kInternalCellOverhead +
          min (internalStoredSize keyLength)
            (content.size - kInternalCellOverhead))
      keyLength := keyLength
      keyChainHead := loadU64 content intOffChainHead
      child := loadU64 content intOffChild }

/-- Rewrites cell contents contiguously against the end of the
page, in slot order, reclaiming holes. If the live cells claim
more bytes than the page holds (damaged count/offset/length
fields), the page is left untouched. -/
def compact (img : PageImage) : PageImage := Id.run do
  let count := cellCount img
  let mut newOffsets : Array Nat := #[]
  let mut sizes : Array Nat := #[]
  let mut write := kPageSize
  for i in [0:count] do
    let size := cellSizeAt img (slotOffset img i)
    if size > write then
      -- The live cells claim more bytes than the page holds:
      -- leave the page untouched rather than wrapping the write
      -- cursor out of the scratch image.
      return img
    write := write - size
    newOffsets := newOffsets.push write
    sizes := sizes.push size
  let mut scratch := zeroPage
  for i in [0:count] do
    scratch := copyRange img (slotOffset img i) scratch
      newOffsets[i]! sizes[i]!
  let mut out := copyRange scratch write img write (kPageSize - write)
  for i in [0:count] do
    out := writeSlot out i newOffsets[i]!
  out := storeU16 out offContentStart write.toUInt16
  return out

/-- The shared insert machinery: places `content` at slot position
`pos` (0..cell_count), shifting later slots up. Compacts the page
first if the free gap is too small but the live bytes fit. Returns
`none` if the cell does not fit even after compaction, or if the
page's layout fields disagree (damage). -/
def insertCell (img : PageImage) (pos : Nat)
    (content : ByteArray) : Option PageImage := Id.run do
  let mut img := img
  if content.size + kSlotSize > freeSpace img then
    if !fits img content.size then return none
    img := compact img
  if content.size > contentStart img then
    -- The content cannot start below offset 0; on a damaged page
    -- (a content_start field smaller than the cell) refuse the
    -- insert rather than computing a wrapped start.
    return none
  let newStart := contentStart img - content.size
  if newStart < slotsBegin img + kSlotSize * cellCount img then
    -- The new content would overwrite the slot array: the page's
    -- layout fields disagree (damage), refuse.
    return none
  img := copyRange content 0 img newStart content.size
  -- Shift slots at and above `pos` one up, from the top down.
  let count := cellCount img
  let mut out := img
  let mut i := count
  while i > pos do
    out := writeSlot out i (slotOffset out (i - 1))
    i := i - 1
  out := writeSlot out pos newStart
  out := storeU16 out offCellCount (count + 1).toUInt16
  out := storeU16 out offContentStart newStart.toUInt16
  return some out

/-- Inserts a leaf cell at slot position `pos` (0..cell_count),
shifting later slots up. Compacts first if needed; returns `none`
if the cell does not fit even after compaction — the tree treats
that as the split trigger (03 section 5). Preconditions (the C++
asserts): the stored spans are exactly the stored representation
of design-mvcc/06 section 3.1 — the whole string when there is no
chain, the 64-byte prefix (keys) or nothing (values) when there is;
the stored key is at most `kKeyInlineMax` bytes and the stored
value at most `kAbsoluteMaxValueSize`. -/
def insertLeafCell (img : PageImage) (pos : Nat)
    (cell : LeafCellData) : Option PageImage :=
  let content := ⟨Array.replicate
    (kLeafCellOverhead + cell.key.size + cell.value.size) 0⟩
  let content := storeU64 content leafOffKeyLength cell.keyLength
  let content := storeU64 content leafOffKeyChainHead cell.keyChainHead
  let content := storeU64 content leafOffValueLength cell.valueLength
  let content := storeU64 content leafOffValueChainHead
    cell.valueChainHead
  let content := storeU64 content leafOffCreator cell.creator
  let content := storeU64 content leafOffDeleter cell.deleter
  let content := storeU64 content leafOffVersionChainHead
    cell.versionChainHead
  let content := copyRange cell.key 0 content kLeafCellOverhead
    cell.key.size
  let content := copyRange cell.value 0 content
    (kLeafCellOverhead + cell.key.size) cell.value.size
  insertCell img pos content

/-- Rewrites the deleter field of the leaf cell at `slot` in place
(design-mvcc/01 section 5.3: a Delete only ever marks; undo only
ever unmarks). The field sits at a fixed offset in the cell's fixed
part, so no other byte moves. On a damaged page (slot entry outside
the page, or the field running past the page end) the image is
returned unchanged. Precondition: `slot < cellCount img`. -/
def setLeafDeleter (img : PageImage) (slot : Nat) (deleter : TxId) :
    PageImage :=
  let entry := slotsBegin img + kSlotSize * slot
  if entry + kSlotSize > kPageSize then img
  else
    let fieldOff := slotOffset img slot + leafOffDeleter
    if fieldOff + 8 > kPageSize then img
    else storeU64 img fieldOff deleter

/-- Rewrites the version chain head of the leaf cell at `slot` in
place (design-mvcc/01 section 3.4): the spill, batch-copy and
vacuum paths move a group's batch link between cells without
disturbing any other byte of the cell. Damage handling and the
precondition are as in `setLeafDeleter`. -/
def setLeafVersionChainHead (img : PageImage) (slot : Nat)
    (head : PageId) : PageImage :=
  let entry := slotsBegin img + kSlotSize * slot
  if entry + kSlotSize > kPageSize then img
  else
    let fieldOff := slotOffset img slot + leafOffVersionChainHead
    if fieldOff + 8 > kPageSize then img
    else storeU64 img fieldOff head

/-- Inserts a separator cell at slot position `pos`. Separator
cells live in slots 1..n; slot 0 is the pseudo-cell (see
`setLeftmostChild`). Returns `none` when the cell does not fit.
Preconditions (the C++ asserts): `pos ≥ 1`, the separator is never
empty, and the descriptor's stored bytes are its first
min(total_length, kKeyPrefixBytes) bytes. -/
def insertInternalCell (img : PageImage) (pos : Nat)
    (key : KeyDescriptor) (child : PageId) : Option PageImage :=
  let content := ⟨Array.replicate
    (kInternalCellOverhead + key.stored.size) 0⟩
  let content := storeU64 content intOffTotalLength key.totalLength
  let content := storeU64 content intOffChainHead key.chainHead
  let content := storeU64 content intOffChild child
  let content := copyRange key.stored 0 content kInternalCellOverhead
    key.stored.size
  insertCell img pos content

/-- Writes slot 0's pseudo-cell (total length 0, no chain, child
only). Creates it if the page is empty; afterwards overwrites the
child in place (the content size is fixed at `kInternalCellOverhead`
bytes). Returns `none` if the pseudo-cell does not fit, or if slot
0's entry lies outside the page (damage). -/
def setLeftmostChild (img : PageImage) (child : PageId) :
    Option PageImage :=
  if cellCount img > 0 then
    -- The pseudo-cell's content size is fixed; overwrite in place.
    -- Refuse when slot 0's entry itself lies outside the page
    -- (slotOffset would report its 0 sentinel and the write would
    -- land in the page header).
    let entry := slotsBegin img
    if entry + kSlotSize > kPageSize then none
    else
      let fieldOff := slotOffset img 0 + intOffChild
      if fieldOff + 8 > kPageSize then none
      else some (storeU64 img fieldOff child)
  else
    let content := ⟨Array.replicate kInternalCellOverhead 0⟩
    let content := storeU64 content intOffTotalLength 0
    let content := storeU64 content intOffChainHead 0
    let content := storeU64 content intOffChild child
    insertCell img 0 content

/-- Removes the slot; the content bytes become a hole until the
next compaction (02 section 3). Precondition: `pos < cellCount
img`. -/
def eraseCell (img : PageImage) (pos : Nat) : PageImage := Id.run do
  let count := cellCount img
  let mut out := img
  let mut i := pos
  while i + 1 < count do
    out := writeSlot out i (slotOffset out (i + 1))
    i := i + 1
  out := storeU16 out offCellCount (count - 1).toUInt16
  return out

end TreePage

-- ------------------------------------------------------------------
-- Overflow page (design-mvcc/06 section 2.1)
-- ------------------------------------------------------------------

/-- Overflow page type byte (page type 3). -/
def kOverflowPageType : UInt8 := 3
/-- Overflow header size; the payload follows it. -/
def kOverflowHeaderSize : Nat := 64
/-- Payload bytes per overflow page: 4,032. -/
def kOverflowPayloadSize : Nat := kPageSize - kOverflowHeaderSize
/-- Chain kinds (design-mvcc/06 section 2.3). -/
def kChainKindValue : UInt16 := 1
/-- See `kChainKindValue`. -/
def kChainKindKey : UInt16 := 2
/-- A version chain (design-mvcc/01 section 3.4): one spill batch —
a byte string of version records, newest first. The batch's first
page also carries the previous-batch head in the overflow header's
offset-32 field (design-mvcc/06 section 2.1). -/
def kChainKindVersion : UInt16 := 3

-- Overflow header field offsets (design-mvcc/06 section 2.1). The
-- header mirrors the tree header's field positions where they
-- coincide (type at 0, flags at 1, page LSN at 8), so the page LSN
-- handling stays uniform; the checksum sits at offset 60.
private def ovOffKind : Nat := 2
private def ovOffPayloadLength : Nat := 4
private def ovOffPageLsn : Nat := 8
private def ovOffNextPage : Nat := 16
private def ovOffTotalLength : Nat := 24
private def ovOffPreviousBatch : Nat := 32
private def ovOffChecksum : Nat := 60
private def ovOffPayload : Nat := 64

private def ovFlagInitialized : UInt8 := 1
/-- Flags bit 1: a streamed chain page (design-mvcc/06 section 2.1,
design-mvcc/08 section 3.2). -/
private def ovFlagStreamed : UInt8 := 2

/-- CRC-32C of the whole overflow page with the checksum field (at
offset 60) treated as zero (design-mvcc/06 section 2.1). -/
private def overflowChecksum (img : ByteArray) : UInt32 :=
  let crc := Crc32c.fresh.updateRange img 0 ovOffChecksum
  let crc := crc.updateRange ⟨#[0, 0, 0, 0]⟩ 0 4
  let crc := crc.updateRange img (ovOffChecksum + 4)
    (kPageSize - (ovOffChecksum + 4))
  crc.value

/- Operations on an overflow page image (the C++ `OverflowPage`
view). One contiguous run of one byte string's bytes. Write-once: a
page is created with its final content and never modified
afterwards, so this codec has an init and field readers but no
mutators beyond the page LSN stamp the publication path shares with
tree pages. The exceptions are the previous-batch head of a version
chain's first page (design-mvcc/06 section 2.2) and the next pointer
of a streamed chain's page (design-mvcc/08 section 3.2), each
rewritten under the rules stated on its setter. -/
namespace OverflowPage

/-- Formats the image as an overflow page holding `payload` (at
most `kOverflowPayloadSize` bytes) of the chain of kind `kind`
(`kChainKindValue` / `kChainKindKey` / `kChainKindVersion`), with
`nextPage` naming the chain's next page (0 = last) and
`totalLength` the whole string's length (identical in every page of
the chain). `previousBatchHead` is the version-chain link of
design-mvcc/06 section 2.1: meaningful only on a version chain's
FIRST page (the caller passes 0 for every other page and kind). The
checksum field is left zero; the buffer pool's write-back seals it,
as for tree pages. `streamed` sets flags bit 1 (design-mvcc/06
section 2.1, design-mvcc/08 section 3.2): the page belongs to a
value chain a stream_put is assembling incrementally, and its
`totalLength` argument is then the CUMULATIVE length — the bytes
stored up to and including this page — not the whole string's
length. -/
def init (kind : UInt16) (nextPage : PageId) (totalLength : UInt64)
    (payload : ByteArray) (previousBatchHead : PageId := 0)
    (streamed : Bool := false) : PageImage := Id.run do
  let mut img := zeroPage
  img := img.set! offType kOverflowPageType
  img := img.set! offFlags
    (ovFlagInitialized ||| (if streamed then ovFlagStreamed else 0))
  img := storeU16 img ovOffKind kind
  img := storeU16 img ovOffPayloadLength payload.size.toUInt16
  img := storeU64 img ovOffNextPage nextPage
  img := storeU64 img ovOffTotalLength totalLength
  img := storeU64 img ovOffPreviousBatch previousBatchHead
  img := copyRange payload 0 img ovOffPayload payload.size
  return img

/-- The checksum covers the whole page with the checksum field (at
offset 60) treated as zero (design-mvcc/06 section 2.1). -/
def verifyChecksum (image : ByteArray) : Bool :=
  loadU32 image ovOffChecksum == overflowChecksum image

/-- Seals the checksum field over the current bytes. -/
def sealChecksum (img : PageImage) : PageImage :=
  storeU32 img ovOffChecksum (overflowChecksum img)

/-- Whether the image's type byte marks it as an overflow page. -/
def isOverflowImage (image : ByteArray) : Bool :=
  image[0]! == kOverflowPageType

def kind (img : ByteArray) : UInt16 := loadU16 img ovOffKind

def payloadLength (img : ByteArray) : UInt16 :=
  loadU16 img ovOffPayloadLength

def pageLsn (img : ByteArray) : Lsn := loadU64 img ovOffPageLsn

def setPageLsn (img : PageImage) (lsn : Lsn) : PageImage :=
  storeU64 img ovOffPageLsn lsn

def nextPage (img : ByteArray) : PageId := loadU64 img ovOffNextPage

/-- The streamed-chain writer's one post-format field write
(design-mvcc/08 section 3.2): a page's next pointer is set at the
moment its successor is allocated, immediately before the page's
publication — after publication the page is never modified, like
every overflow page. -/
def setNextPage (img : PageImage) (next : PageId) : PageImage :=
  storeU64 img ovOffNextPage next

def totalLength (img : ByteArray) : UInt64 :=
  loadU64 img ovOffTotalLength

/-- Flags bit 1 (design-mvcc/06 section 2.1): this page belongs to
a streamed chain, so its total-length field holds the cumulative
length through this page rather than the whole string's length.
Every reader that consults the total-length field consults this bit
first. -/
def streamed (img : ByteArray) : Bool :=
  (img[offFlags]! &&& ovFlagStreamed) != 0

/-- The previous-batch head (offset 32): the next older batch's
head PageID on a version chain's first page, 0 for "no older batch"
and on every other page. -/
def previousBatchHead (img : ByteArray) : PageId :=
  loadU64 img ovOffPreviousBatch

/-- Rewrites the previous-batch head. The severing and batch-copy
paths rewrite this one field, always as a logged system PageRewrite
of the whole page (design-mvcc/06 section 2.2). -/
def setPreviousBatchHead (img : PageImage) (head : PageId) :
    PageImage :=
  storeU64 img ovOffPreviousBatch head

/-- The payload bytes. The payload length is an on-page field;
clamped to the payload area so a damaged page cannot produce a view
past the page end (a well-formed page never triggers the clamp). -/
def payload (img : ByteArray) : ByteArray :=
  let stored := min (payloadLength img).toNat kOverflowPayloadSize
  img.extract ovOffPayload (ovOffPayload + stored)

end OverflowPage

-- ------------------------------------------------------------------
-- Checksum dispatch for a page of either format
-- ------------------------------------------------------------------

/-- Checksum verification for a page of either format, dispatched
on the type byte: the buffer pool's write-back and load paths are
format-agnostic apart from this (the page LSN sits at offset 8 in
both layouts). An image whose type byte is not 3 is treated as a
tree page, exactly as in the C++. -/
def verifyPageChecksum (image : ByteArray) : Bool :=
  if OverflowPage.isOverflowImage image then
    OverflowPage.verifyChecksum image
  else
    TreePage.verifyChecksum image

/-- Checksum sealing for a page of either format; see
`verifyPageChecksum`. -/
def sealPageChecksum (image : PageImage) : PageImage :=
  if OverflowPage.isOverflowImage image then
    OverflowPage.sealChecksum image
  else
    TreePage.sealChecksum image

end JomoDB
