/-
WAL record codec — port of `src/wal/log_record.hpp` /
`src/wal/log_record.cpp` (design-mvcc/03 section 2): the ARIES
record set. A record is a self-describing byte string: total
length, type, transaction ID, prev LSN (the previous record of
the same transaction, 0 for its first), a type-specific body,
and a trailing CRC-32C over all preceding bytes. The record's
LSN is its byte offset in the logical log stream (03 section
5.2); it is not stored inside the record.

All integers are little-endian, assembled byte by byte like the
page layer, so the format does not depend on host layout. The
encoding is byte-identical to the C++: `decodeLogRecord` of
`encodeLogRecord r` returns `r`, and a decoded record re-encodes
to the exact bytes it was decoded from.

This module is the codec only. The segment files, the append /
flush path, and the read side (`LogReader`, its `Scanner`, and
`read_record_at`) are `src/wal/log_manager.hpp/.cpp` and land
with `JomoDB/LogManager.lean`; the scanner's stepping is just
`decodeLogRecord` applied at successive `totalLength` offsets.
The FSM snapshot loader (`load_fsm_snapshot`,
`src/storage/free_space_map.cpp`) consumes that scanner, so it
lands with the log manager too, as PORTING.md records for
`JomoDB/FreeSpaceMap.lean`.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.PageDiff
import JomoDB.Crc32c

namespace JomoDB

-- ------------------------------------------------------------------
-- Record types and body element types (log_record.hpp)
-- ------------------------------------------------------------------

/-- The ARIES record set (C++ `LogRecordType`); the values are
the on-disk encoding. -/
inductive LogRecordType where
  /-- One page changed, as byte spans (03 section 2.3). -/
  | update
  /-- Empty body. -/
  | commit
  /-- Empty body. -/
  | abort
  /-- Empty body; commit/abort fully processed. -/
  | «end»
  /-- Undo compensation (03 section 2.4). -/
  | clr
  /-- Full-page pre-image / first publication (03 section 3). -/
  | pageImage
  /-- Empty body. -/
  | beginCheckpoint
  /-- ATT/DPT snapshot + redo point (03 section 4.2). -/
  | endCheckpoint
  /-- One chunk of the free-space-map snapshot (03 section 2.6). -/
  | fsmSnapshot
  /-- Full-page post-image, system operation (03 section 2.6). -/
  | pageRewrite
deriving DecidableEq, Repr, Inhabited

namespace LogRecordType

/-- The on-disk byte of a record type. -/
def toByte : LogRecordType → UInt8
  | .update => 1
  | .commit => 2
  | .abort => 3
  | .«end» => 4
  | .clr => 5
  | .pageImage => 6
  | .beginCheckpoint => 7
  | .endCheckpoint => 8
  | .fsmSnapshot => 9
  | .pageRewrite => 10

/-- The record type of an on-disk byte; `none` outside 1..10,
which the decoder reports as `Error.corrupt` (an unknown type
is a structural defect, 03 section 2.1). -/
def ofByte? : UInt8 → Option LogRecordType
  | 1 => some .update
  | 2 => some .commit
  | 3 => some .abort
  | 4 => some .«end»
  | 5 => some .clr
  | 6 => some .pageImage
  | 7 => some .beginCheckpoint
  | 8 => some .endCheckpoint
  | 9 => some .fsmSnapshot
  | 10 => some .pageRewrite
  | _ => none

end LogRecordType

/-- Transaction status in an EndCheckpoint ATT snapshot (03
section 4.1); the values are the on-disk encoding. -/
inductive AttStatus where
  | running
  | committing
  | aborting
deriving DecidableEq, Repr, Inhabited

namespace AttStatus

/-- The on-disk byte of an ATT status. -/
def toByte : AttStatus → UInt8
  | .running => 0
  | .committing => 1
  | .aborting => 2

/-- The status of an on-disk byte; `none` above 2, which the
decoder reports as `Error.corrupt`. -/
def ofByte? : UInt8 → Option AttStatus
  | 0 => some .running
  | 1 => some .committing
  | 2 => some .aborting
  | _ => none

end AttStatus

/-- One active-transaction-table entry of an EndCheckpoint
record: the transaction's status and the LSN span undo may
still walk (first LSN is what the truncation bound of 03
section 5.1 needs, last LSN is where undo starts). -/
structure AttEntry where
  txId : TxId := 0
  status : AttStatus := .running
  firstLsn : Lsn := 0
  lastLsn : Lsn := 0
deriving DecidableEq, Repr, Inhabited

/-- One dirty-page-table entry of an EndCheckpoint record: the
oldest record whose effect on the page might not be on disk. -/
structure DptEntry where
  pageId : PageId := 0
  recLsn : Lsn := 0
deriving DecidableEq, Repr, Inhabited

/-- One free-space-map entry inside an FsmSnapshot chunk, in
the serialized form of 05 section 2: two byte figures plus the
kind and state bytes (6 bytes per page — `kFsmSnapshotEntrySize`,
defined in `JomoDB/FreeSpaceMap.lean`). The kind/state values
are owned by the FSM (05 section 2); the codec carries them as
bytes. -/
structure FsmSnapshotEntry where
  freeBytes : UInt16 := 0
  garbageBytes : UInt16 := 0
  kind : UInt8 := 0
  state : UInt8 := 0
deriving DecidableEq, Repr, Inhabited

-- ------------------------------------------------------------------
-- The record (log_record.hpp)
-- ------------------------------------------------------------------

/-- One WAL record (C++ `LogRecord`): a flat structure whose
fields serve every record type, exactly as in the C++ — each
type's body reads and writes only its own fields. -/
structure LogRecord where
  type : LogRecordType := .update
  /-- 0 for checkpoint and system records. -/
  txId : TxId := 0
  /-- The previous record of the same transaction; 0 = its
  first record. -/
  prevLsn : Lsn := 0
  -- Update and CLR bodies: the page changed and the byte spans
  -- changed within it, in ascending offset order, never
  -- overlapping. An Update carries at least one span; a CLR may
  -- carry none (the dummy CLR that closes a nested top action,
  -- 03 section 2.6).
  pageId : PageId := 0
  spans : Array LogSpan := #[]
  /-- CLR only: the LSN undo must process next for this
  transaction (the undone record's prev LSN); 0 = nothing left
  to undo. -/
  undoNextLsn : Lsn := 0
  -- PageImage and PageRewrite bodies: the complete page,
  -- exactly as it would be written to the DB file (`pageId`
  -- above names it). PageImage is the pre-modification (or
  -- as-published) image; PageRewrite is vacuum's post-image.
  pageImage : PageImage := zeroPage
  -- EndCheckpoint body (03 section 4.2).
  /-- LSN of the BeginCheckpoint. -/
  beginCheckpointLsn : Lsn := 0
  /-- Min recLSN over the DPT. -/
  redoStartLsn : Lsn := 0
  /-- Tree root at snapshot time. -/
  rootPageId : PageId := 0
  /-- Page-ID high-water mark. -/
  pageCount : UInt64 := 0
  att : Array AttEntry := #[]
  dpt : Array DptEntry := #[]
  -- FsmSnapshot body (03 section 2.6): one chunk of the
  -- snapshot. The chunks of one snapshot are consecutive in
  -- the log; `chunkIndex` counts from 0, `chunkCount` is the
  -- total, and the last chunk has `finalChunk` set. The
  -- entries cover the contiguous PageID range starting at
  -- `fsmFirstPageId`.
  chunkIndex : UInt32 := 0
  chunkCount : UInt32 := 0
  finalChunk : Bool := false
  fsmFirstPageId : PageId := 0
  fsmEntries : Array FsmSnapshotEntry := #[]
deriving DecidableEq, Inhabited

/-- A decoded record and the number of bytes it occupies, so a
scanner can step to the next record (C++ `DecodedRecord`). -/
structure DecodedRecord where
  record : LogRecord
  totalLength : UInt32 := 0
deriving DecidableEq, Inhabited

-- ------------------------------------------------------------------
-- Sizes (log_record.hpp)
-- ------------------------------------------------------------------

/-- Fixed part: 4 (length) + 1 (type) + 8 (tx id) + 8 (prev
LSN). -/
def kLogRecordHeaderSize : Nat := 21

/-- Header plus the 4-byte CRC. Commit, Abort, End and
BeginCheckpoint records are exactly this long. -/
def kLogRecordMinSize : Nat := kLogRecordHeaderSize + 4

/-- The producer-side size discipline for Update and CLR
records (03 section 2.3): a record holds at most a page of
before- and after-images, and the encoder of a page change
coalesces spans (or falls back to one whole-page span) to stay
below this. The codec itself imposes no cap — EndCheckpoint
and FsmSnapshot records are legitimately larger — but every
record must fit one WAL segment (03 section 5.2). -/
def kMaxUpdateRecordSize : Nat := 9 * 1024

-- ------------------------------------------------------------------
-- Encoding (log_record.cpp)
-- ------------------------------------------------------------------

private def putU16 (out : ByteArray) (v : UInt16) : ByteArray :=
  let out := out.push (v &&& 0xFF).toUInt8
  out.push ((v >>> 8) &&& 0xFF).toUInt8

private def putU32 (out : ByteArray) (v : UInt32) : ByteArray :=
  let out := putU16 out (v &&& 0xFFFF).toUInt16
  putU16 out ((v >>> 16) &&& 0xFFFF).toUInt16

private def putU64 (out : ByteArray) (v : UInt64) : ByteArray :=
  let out := putU32 out (v &&& 0xFFFFFFFF).toUInt32
  putU32 out ((v >>> 32) &&& 0xFFFFFFFF).toUInt32

/-- The span list shared by Update and CLR bodies (03 sections
2.3 and 2.4): page ID, span count, then per span the offset,
the two lengths, and the before/after bytes. The count and the
lengths narrow to `UInt16` exactly as the C++ casts narrow
them; the codec performs no validation on encode. -/
private def putSpans (out : ByteArray) (record : LogRecord) :
    ByteArray := Id.run do
  let mut o := putU64 out record.pageId
  o := putU16 o record.spans.size.toUInt16
  for span in record.spans do
    o := putU16 o span.offset
    o := putU16 o span.before.size.toUInt16
    o := putU16 o span.after.size.toUInt16
    o := o ++ span.before
    o := o ++ span.after
  return o

private def putEndCheckpoint (out : ByteArray)
    (record : LogRecord) : ByteArray := Id.run do
  let mut o := putU64 out record.beginCheckpointLsn
  o := putU64 o record.redoStartLsn
  o := putU64 o record.rootPageId
  o := putU64 o record.pageCount
  o := putU32 o record.att.size.toUInt32
  for entry in record.att do
    o := putU64 o entry.txId
    o := o.push entry.status.toByte
    o := putU64 o entry.firstLsn
    o := putU64 o entry.lastLsn
  o := putU32 o record.dpt.size.toUInt32
  for entry in record.dpt do
    o := putU64 o entry.pageId
    o := putU64 o entry.recLsn
  return o

private def putFsmSnapshot (out : ByteArray) (record : LogRecord) :
    ByteArray := Id.run do
  let mut o := putU32 out record.chunkIndex
  o := putU32 o record.chunkCount
  o := o.push (if record.finalChunk then 1 else 0)
  o := putU64 o record.fsmFirstPageId
  o := putU32 o record.fsmEntries.size.toUInt32
  for entry in record.fsmEntries do
    o := putU16 o entry.freeBytes
    o := putU16 o entry.garbageBytes
    o := o.push entry.kind
    o := o.push entry.state
  return o

/-- Serializes the record, filling in the length and CRC
fields (C++ `encode_log_record`). -/
def encodeLogRecord (record : LogRecord) : ByteArray := Id.run do
  let mut out : ByteArray := ByteArray.empty
  out := putU32 out 0  -- length placeholder, patched below
  out := out.push record.type.toByte
  out := putU64 out record.txId
  out := putU64 out record.prevLsn
  out := match record.type with
    | .commit | .abort | .«end» | .beginCheckpoint => out
    | .update => putSpans out record
    | .clr => putSpans (putU64 out record.undoNextLsn) record
    | .pageImage | .pageRewrite =>
      (putU64 out record.pageId) ++ record.pageImage
    | .endCheckpoint => putEndCheckpoint out record
    | .fsmSnapshot => putFsmSnapshot out record
  let total : UInt32 := (out.size + 4).toUInt32
  out := storeU32 out 0 total
  return putU32 out (crc32c out)

-- ------------------------------------------------------------------
-- Decoding (log_record.cpp)
-- ------------------------------------------------------------------

/-- A bounds-checked cursor over a record body — any overrun is
a structural defect (`Error.corrupt` at the decode call site),
as in the C++ `Reader`. -/
private structure Reader where
  bytes : ByteArray
  pos : Nat := 0

namespace Reader

private def remaining (r : Reader) : Nat := r.bytes.size - r.pos

private def done (r : Reader) : Bool := r.pos == r.bytes.size

private def u8 (r : Reader) : Option (UInt8 × Reader) :=
  if r.pos + 1 > r.bytes.size then none
  else some (r.bytes[r.pos]!, { r with pos := r.pos + 1 })

private def u16 (r : Reader) : Option (UInt16 × Reader) :=
  if r.pos + 2 > r.bytes.size then none
  else some (loadU16 r.bytes r.pos, { r with pos := r.pos + 2 })

private def u32 (r : Reader) : Option (UInt32 × Reader) :=
  if r.pos + 4 > r.bytes.size then none
  else some (loadU32 r.bytes r.pos, { r with pos := r.pos + 4 })

private def u64 (r : Reader) : Option (UInt64 × Reader) :=
  if r.pos + 8 > r.bytes.size then none
  else some (loadU64 r.bytes r.pos, { r with pos := r.pos + 8 })

private def take (r : Reader) (n : Nat) :
    Option (ByteArray × Reader) :=
  if r.pos + n > r.bytes.size then none
  else some (r.bytes.extract r.pos (r.pos + n),
    { r with pos := r.pos + n })

end Reader

/-- Parses the span list of an Update or CLR body. Beyond the
structural checks, this enforces the format rule redo and undo
rely on, in the splice model's coordinates (03 section 2.3): a
span's offset and before length address the BEFORE image —
redo splices each span's after bytes into the before-range the
offset names, walking the spans in order — so the spans must
ascend without overlapping in before-image coordinates and
every before-range must stay inside the 4 KiB page. The after
lengths are deliberately NOT checked against the page in these
coordinates: a length-changing span shifts where later
after-ranges land in the after image, so an after length that
looks out of page against its before-coordinate offset can be
exactly right once the earlier spans' deltas are applied.
Whether a list actually splices onto a page — total length
preserved, result exactly one page — is the splice's own check
at application time (`spliceSpans`, `JomoDB/PageDiff.lean`). -/
private def readSpans (r0 : Reader) :
    Option (PageId × Array LogSpan × Reader) := do
  let (pageId, r1) ← r0.u64
  let (count, r2) ← r1.u16
  let rec loop (r : Reader) (beforeEnd : Nat)
      (spans : Array LogSpan) : Nat → Option (Array LogSpan × Reader)
    | 0 => some (spans, r)
    | n + 1 => do
      let (offset, r) ← r.u16
      let (beforeLen, r) ← r.u16
      let (afterLen, r) ← r.u16
      if offset.toNat < beforeEnd then none
      else if offset.toNat + beforeLen.toNat > kPageSize then none
      else
        let (before, r) ← r.take beforeLen.toNat
        let (after, r) ← r.take afterLen.toNat
        loop r (offset.toNat + beforeLen.toNat)
          (spans.push { offset, before, after }) n
  let (spans, r3) ← loop r2 0 #[] count.toNat
  return (pageId, spans, r3)

private def readAttEntries (r : Reader) (entries : Array AttEntry) :
    Nat → Option (Array AttEntry × Reader)
  | 0 => some (entries, r)
  | n + 1 => do
    let (txId, r) ← r.u64
    let (statusByte, r) ← r.u8
    let status ← AttStatus.ofByte? statusByte
    let (firstLsn, r) ← r.u64
    let (lastLsn, r) ← r.u64
    readAttEntries r (entries.push { txId, status, firstLsn, lastLsn }) n

private def readDptEntries (r : Reader) (entries : Array DptEntry) :
    Nat → Option (Array DptEntry × Reader)
  | 0 => some (entries, r)
  | n + 1 => do
    let (pageId, r) ← r.u64
    let (recLsn, r) ← r.u64
    readDptEntries r (entries.push { pageId, recLsn }) n

private def readFsmEntries (r : Reader)
    (entries : Array FsmSnapshotEntry) :
    Nat → Option (Array FsmSnapshotEntry × Reader)
  | 0 => some (entries, r)
  | n + 1 => do
    let (freeBytes, r) ← r.u16
    let (garbageBytes, r) ← r.u16
    let (kind, r) ← r.u8
    let (state, r) ← r.u8
    readFsmEntries r
      (entries.push { freeBytes, garbageBytes, kind, state }) n

private def decodeEndCheckpoint (record : LogRecord) (r : Reader) :
    Option (LogRecord × Reader) := do
  let (beginCheckpointLsn, r) ← r.u64
  let (redoStartLsn, r) ← r.u64
  let (rootPageId, r) ← r.u64
  let (pageCount, r) ← r.u64
  let (attCount, r) ← r.u32
  -- A count read from the stream must fit in the bytes actually
  -- present (an ATT entry takes 25) before it sizes anything.
  if attCount.toNat > r.remaining / 25 then none
  let (att, r) ← readAttEntries r #[] attCount.toNat
  let (dptCount, r) ← r.u32
  if dptCount.toNat > r.remaining / 16 then none
  let (dpt, r) ← readDptEntries r #[] dptCount.toNat
  return ({ record with
    beginCheckpointLsn, redoStartLsn, rootPageId, pageCount,
    att, dpt }, r)

private def decodeFsmSnapshot (record : LogRecord) (r : Reader) :
    Option (LogRecord × Reader) := do
  let (chunkIndex, r) ← r.u32
  let (chunkCount, r) ← r.u32
  let (finalFlag, r) ← r.u8
  if finalFlag > 1 then none
  let (fsmFirstPageId, r) ← r.u64
  let (entryCount, r) ← r.u32
  -- The chunk fields must be self-consistent (03 section 2.6):
  -- indices count from 0, and the final marker is set exactly
  -- on the last chunk.
  if chunkCount == 0 || chunkIndex >= chunkCount ||
      (finalFlag == 1) != (chunkIndex + 1 == chunkCount) then none
  if entryCount.toNat > r.remaining / 6 then none
  let (fsmEntries, r) ← readFsmEntries r #[] entryCount.toNat
  return ({ record with
    chunkIndex, chunkCount, finalChunk := finalFlag == 1,
    fsmFirstPageId, fsmEntries }, r)

/-- Parses one record body, dispatching on the type exactly as
the C++ switch does. -/
private def decodeBody (type : LogRecordType) (record : LogRecord)
    (r : Reader) : Option (LogRecord × Reader) :=
  match type with
  | .commit | .abort | .«end» | .beginCheckpoint =>
    some (record, r)  -- empty bodies; the done check pins the length
  | .update => do
    let (pageId, spans, r) ← readSpans r
    if spans.isEmpty then none
    return ({ record with pageId := pageId, spans := spans }, r)
  | .clr => do
    let (undoNextLsn, r) ← r.u64
    let (pageId, spans, r) ← readSpans r
    return ({ record with
      undoNextLsn := undoNextLsn, pageId := pageId, spans := spans }, r)
  | .pageImage | .pageRewrite => do
    let (pageId, r) ← r.u64
    let (image, r) ← r.take kPageSize
    return ({ record with pageId := pageId, pageImage := image }, r)
  | .endCheckpoint => decodeEndCheckpoint record r
  | .fsmSnapshot => decodeFsmSnapshot record r

/-- The decode proper: every failure is the same structural
defect, so the parse runs in `Option` and `decodeLogRecord`
maps failure to `Error.corrupt`. -/
private def decodeRecord? (bytes : ByteArray) :
    Option DecodedRecord := do
  if bytes.size < kLogRecordMinSize then none
  let total := (loadU32 bytes 0).toNat
  if total < kLogRecordMinSize || total > bytes.size then none
  let whole := bytes.extract 0 total
  let storedCrc := loadU32 whole (total - 4)
  if crc32c (whole.extract 0 (total - 4)) != storedCrc then none
  let type ← LogRecordType.ofByte? whole[4]!
  let record : LogRecord :=
    { type, txId := loadU64 whole 5, prevLsn := loadU64 whole 13 }
  -- The body is everything between the fixed header and the CRC.
  let r : Reader :=
    { bytes := whole.extract kLogRecordHeaderSize (total - 4) }
  let (record, r) ← decodeBody type record r
  if r.done then
    return { record, totalLength := total.toUInt32 }
  else
    none

/-- Parses the first record in `bytes` (C++
`decode_log_record`). The span may be longer than the record
(the scanner steps by `totalLength`); the record's own length
field must fit inside the span. Any structural defect — short
span, impossible length, CRC mismatch, unknown type, body
fields running past the record end, spans leaving the page or
overlapping — is `Error.corrupt`, which the recovery scanner
treats as the torn tail (03 section 2.1). -/
def decodeLogRecord (bytes : ByteArray) : Result DecodedRecord :=
  match decodeRecord? bytes with
  | some decoded => .ok decoded
  | none => .error { error := .corrupt }

end JomoDB
