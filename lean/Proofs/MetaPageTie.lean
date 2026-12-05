import JomoDB.MetaPage
import JomoDB.Page
import Proofs.Bytes
import Proofs.Crc
import Proofs.LogRecordTie

namespace JomoDB.Proofs

/-!
S1.5 (PROOF-PLAN section 6.2 item 2, F-17): the MetaPage codec
round trip and the A/B selection law, plus the tree-page
seal/verify checksum law.

`decodeMetaPage (encodeMetaPage m) = .ok m` is proved by reading
every field back through the encoder's store chain: the stores
sit at pairwise disjoint offsets, so each load peels the later
stores with the disjointness lemmas of `Proofs/Bytes.lean` and
`Proofs/LogRecordTie.lean` and lands on its own store. The
checksum check is discharged by `Crc32c.updateRange_congr`: the
sealing store at offset 4084 is outside the checksummed range
[0, 4084). The selection law then follows from the round trip by
the definition of `selectMetaPage`. The page half is the same
argument one level down: `pageChecksum` reads only bytes outside
[28, 32), so sealing the checksum field does not change it.
-/

/-- The zero page has the page size. -/
theorem zeroPage_size : zeroPage.size = 4096 := by
  show (Array.replicate kPageSize 0).size = 4096
  rw [Array.size_replicate]
  rfl

-- ------------------------------------------------------------------
-- copyRange: the encoder's only loop, as a fold of `set!`
-- ------------------------------------------------------------------

/-- Loop characterization of `copyRange`: a `List.foldl` over
`List.range len`. -/
theorem copyRange_eq_foldl (src dst : ByteArray) (sOff dOff len : Nat) :
    copyRange src sOff dst dOff len =
      List.foldl (fun d i => d.set! (dOff + i) src[sOff + i]!) dst
        (List.range len) := by
  unfold copyRange
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl]
  have hr : List.range' 0 [:len].size = List.range len := by
    rw [List.range'_eq_map_range]
    simp
  rw [hr]
  rfl

/-- The copy loop preserves the destination's size. -/
theorem foldl_copyRange_size (src : ByteArray) (sOff dOff : Nat) :
    ∀ (len : Nat) (dst : ByteArray),
      (List.foldl (fun d i => d.set! (dOff + i) src[sOff + i]!) dst
        (List.range len)).size = dst.size := by
  intro len
  induction len with
  | zero => intro dst; rfl
  | succ n ih =>
    intro dst
    rw [List.range_succ, List.foldl_append]
    show ((List.foldl (fun d i => d.set! (dOff + i) src[sOff + i]!) dst
      (List.range n)).set! (dOff + n) src[sOff + n]!).size = dst.size
    rw [ByteArray.size_set!, ih]

theorem size_copyRange (src dst : ByteArray) (sOff dOff len : Nat) :
    (copyRange src sOff dst dOff len).size = dst.size := by
  rw [copyRange_eq_foldl]
  exact foldl_copyRange_size src sOff dOff len dst

/-- Byte characterization of the copy loop: inside the copied
window the source byte, outside it the destination byte. -/
theorem getElem!_copyRange_foldl (src : ByteArray) (sOff dOff : Nat) :
    ∀ (len : Nat) (dst : ByteArray), dOff + len ≤ dst.size → ∀ j : Nat,
      (List.foldl (fun d i => d.set! (dOff + i) src[sOff + i]!) dst
          (List.range len))[j]! =
        if dOff ≤ j ∧ j < dOff + len then src[sOff + (j - dOff)]!
        else dst[j]! := by
  intro len
  induction len with
  | zero =>
    intro dst _ j
    show dst[j]! = if dOff ≤ j ∧ j < dOff + 0 then src[sOff + (j - dOff)]!
      else dst[j]!
    rw [if_neg (fun h => by omega)]
  | succ n ih =>
    intro dst hsz j
    have hszn : dOff + n ≤ dst.size := by omega
    rw [List.range_succ, List.foldl_append]
    show ((List.foldl (fun d i => d.set! (dOff + i) src[sOff + i]!) dst
      (List.range n)).set! (dOff + n) src[sOff + n]!)[j]! = _
    by_cases hj : j = dOff + n
    · subst hj
      rw [ByteArray.getElem!_set!_self _ _ _
        (by rw [foldl_copyRange_size]; omega),
        if_pos ⟨by omega, by omega⟩,
        show dOff + n - dOff = n by omega]
    · rw [ByteArray.getElem!_set!_ne _ _ _ _ (Ne.symm hj), ih dst hszn j]
      by_cases hin : dOff ≤ j ∧ j < dOff + n
      · rw [if_pos hin, if_pos ⟨hin.1, by omega⟩]
      · rw [if_neg hin, if_neg (fun h => hin ⟨h.1, by omega⟩)]

theorem getElem!_copyRange (src dst : ByteArray) (sOff dOff len : Nat)
    (hsz : dOff + len ≤ dst.size) (j : Nat) :
    (copyRange src sOff dst dOff len)[j]! =
      if dOff ≤ j ∧ j < dOff + len then src[sOff + (j - dOff)]!
      else dst[j]! := by
  rw [copyRange_eq_foldl]
  exact getElem!_copyRange_foldl src sOff dOff len dst hsz j

-- ------------------------------------------------------------------
-- Loads across a single-byte `set!`
-- ------------------------------------------------------------------

theorem loadU64_set!_ne (img : ByteArray) (off i : Nat) (v : UInt8)
    (h : i < off ∨ off + 8 ≤ i) :
    loadU64 (img.set! i v) off = loadU64 img off :=
  loadU64_congr (fun k _ =>
    ByteArray.getElem!_set!_ne img i (off + k) v (by omega))

theorem loadU32_set!_ne (img : ByteArray) (off i : Nat) (v : UInt8)
    (h : i < off ∨ off + 4 ≤ i) :
    loadU32 (img.set! i v) off = loadU32 img off :=
  loadU32_congr (fun k _ =>
    ByteArray.getElem!_set!_ne img i (off + k) v (by omega))

-- ------------------------------------------------------------------
-- Field readbacks through the encoder's store chain
-- ------------------------------------------------------------------

theorem loadU64_encodeMetaPage_generation (m : MetaPage) :
    loadU64 (encodeMetaPage m) metaOffGeneration = m.generation := by
  unfold encodeMetaPage metaOffMagic metaOffFormatVersion metaOffPageSize metaOffGeneration metaOffRootPageId metaOffPageCount metaOffNextTxId metaOffLastCheckpointLsn metaOffRedoStartLsn metaOffLogStartLsn metaOffLogSegmentSize metaOffFsmSnapshotLsn metaOffCreatedWithVersion metaOffFlags metaOffLogEndAtShutdown metaOffChecksum
  dsimp only
  rw [loadU64_storeU32_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_set!_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64 _ _ _ (by simp only [size_storeU64, size_storeU32, size_copyRange, ByteArray.size_set!, zeroPage_size]; omega)]


theorem loadU64_encodeMetaPage_rootPageId (m : MetaPage) :
    loadU64 (encodeMetaPage m) metaOffRootPageId = m.rootPageId := by
  unfold encodeMetaPage metaOffMagic metaOffFormatVersion metaOffPageSize metaOffGeneration metaOffRootPageId metaOffPageCount metaOffNextTxId metaOffLastCheckpointLsn metaOffRedoStartLsn metaOffLogStartLsn metaOffLogSegmentSize metaOffFsmSnapshotLsn metaOffCreatedWithVersion metaOffFlags metaOffLogEndAtShutdown metaOffChecksum
  dsimp only
  rw [loadU64_storeU32_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_set!_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64 _ _ _ (by simp only [size_storeU64, size_storeU32, size_copyRange, ByteArray.size_set!, zeroPage_size]; omega)]


theorem loadU64_encodeMetaPage_pageCount (m : MetaPage) :
    loadU64 (encodeMetaPage m) metaOffPageCount = m.pageCount := by
  unfold encodeMetaPage metaOffMagic metaOffFormatVersion metaOffPageSize metaOffGeneration metaOffRootPageId metaOffPageCount metaOffNextTxId metaOffLastCheckpointLsn metaOffRedoStartLsn metaOffLogStartLsn metaOffLogSegmentSize metaOffFsmSnapshotLsn metaOffCreatedWithVersion metaOffFlags metaOffLogEndAtShutdown metaOffChecksum
  dsimp only
  rw [loadU64_storeU32_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_set!_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64 _ _ _ (by simp only [size_storeU64, size_storeU32, size_copyRange, ByteArray.size_set!, zeroPage_size]; omega)]


theorem loadU64_encodeMetaPage_nextTxId (m : MetaPage) :
    loadU64 (encodeMetaPage m) metaOffNextTxId = m.nextTxId := by
  unfold encodeMetaPage metaOffMagic metaOffFormatVersion metaOffPageSize metaOffGeneration metaOffRootPageId metaOffPageCount metaOffNextTxId metaOffLastCheckpointLsn metaOffRedoStartLsn metaOffLogStartLsn metaOffLogSegmentSize metaOffFsmSnapshotLsn metaOffCreatedWithVersion metaOffFlags metaOffLogEndAtShutdown metaOffChecksum
  dsimp only
  rw [loadU64_storeU32_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_set!_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64 _ _ _ (by simp only [size_storeU64, size_storeU32, size_copyRange, ByteArray.size_set!, zeroPage_size]; omega)]


theorem loadU64_encodeMetaPage_lastCheckpointLsn (m : MetaPage) :
    loadU64 (encodeMetaPage m) metaOffLastCheckpointLsn = m.lastCheckpointLsn := by
  unfold encodeMetaPage metaOffMagic metaOffFormatVersion metaOffPageSize metaOffGeneration metaOffRootPageId metaOffPageCount metaOffNextTxId metaOffLastCheckpointLsn metaOffRedoStartLsn metaOffLogStartLsn metaOffLogSegmentSize metaOffFsmSnapshotLsn metaOffCreatedWithVersion metaOffFlags metaOffLogEndAtShutdown metaOffChecksum
  dsimp only
  rw [loadU64_storeU32_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_set!_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64 _ _ _ (by simp only [size_storeU64, size_storeU32, size_copyRange, ByteArray.size_set!, zeroPage_size]; omega)]


theorem loadU64_encodeMetaPage_redoStartLsn (m : MetaPage) :
    loadU64 (encodeMetaPage m) metaOffRedoStartLsn = m.redoStartLsn := by
  unfold encodeMetaPage metaOffMagic metaOffFormatVersion metaOffPageSize metaOffGeneration metaOffRootPageId metaOffPageCount metaOffNextTxId metaOffLastCheckpointLsn metaOffRedoStartLsn metaOffLogStartLsn metaOffLogSegmentSize metaOffFsmSnapshotLsn metaOffCreatedWithVersion metaOffFlags metaOffLogEndAtShutdown metaOffChecksum
  dsimp only
  rw [loadU64_storeU32_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_set!_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64 _ _ _ (by simp only [size_storeU64, size_storeU32, size_copyRange, ByteArray.size_set!, zeroPage_size]; omega)]


theorem loadU64_encodeMetaPage_logStartLsn (m : MetaPage) :
    loadU64 (encodeMetaPage m) metaOffLogStartLsn = m.logStartLsn := by
  unfold encodeMetaPage metaOffMagic metaOffFormatVersion metaOffPageSize metaOffGeneration metaOffRootPageId metaOffPageCount metaOffNextTxId metaOffLastCheckpointLsn metaOffRedoStartLsn metaOffLogStartLsn metaOffLogSegmentSize metaOffFsmSnapshotLsn metaOffCreatedWithVersion metaOffFlags metaOffLogEndAtShutdown metaOffChecksum
  dsimp only
  rw [loadU64_storeU32_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_set!_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64 _ _ _ (by simp only [size_storeU64, size_storeU32, size_copyRange, ByteArray.size_set!, zeroPage_size]; omega)]


theorem loadU64_encodeMetaPage_logSegmentSize (m : MetaPage) :
    loadU64 (encodeMetaPage m) metaOffLogSegmentSize = m.logSegmentSize := by
  unfold encodeMetaPage metaOffMagic metaOffFormatVersion metaOffPageSize metaOffGeneration metaOffRootPageId metaOffPageCount metaOffNextTxId metaOffLastCheckpointLsn metaOffRedoStartLsn metaOffLogStartLsn metaOffLogSegmentSize metaOffFsmSnapshotLsn metaOffCreatedWithVersion metaOffFlags metaOffLogEndAtShutdown metaOffChecksum
  dsimp only
  rw [loadU64_storeU32_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_set!_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64 _ _ _ (by simp only [size_storeU64, size_storeU32, size_copyRange, ByteArray.size_set!, zeroPage_size]; omega)]


theorem loadU64_encodeMetaPage_fsmSnapshotLsn (m : MetaPage) :
    loadU64 (encodeMetaPage m) metaOffFsmSnapshotLsn = m.fsmSnapshotLsn := by
  unfold encodeMetaPage metaOffMagic metaOffFormatVersion metaOffPageSize metaOffGeneration metaOffRootPageId metaOffPageCount metaOffNextTxId metaOffLastCheckpointLsn metaOffRedoStartLsn metaOffLogStartLsn metaOffLogSegmentSize metaOffFsmSnapshotLsn metaOffCreatedWithVersion metaOffFlags metaOffLogEndAtShutdown metaOffChecksum
  dsimp only
  rw [loadU64_storeU32_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_set!_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_storeU64 _ _ _ (by simp only [size_storeU64, size_storeU32, size_copyRange, ByteArray.size_set!, zeroPage_size]; omega)]


theorem loadU64_encodeMetaPage_createdWithVersion (m : MetaPage) :
    loadU64 (encodeMetaPage m) metaOffCreatedWithVersion = m.createdWithVersion := by
  unfold encodeMetaPage metaOffMagic metaOffFormatVersion metaOffPageSize metaOffGeneration metaOffRootPageId metaOffPageCount metaOffNextTxId metaOffLastCheckpointLsn metaOffRedoStartLsn metaOffLogStartLsn metaOffLogSegmentSize metaOffFsmSnapshotLsn metaOffCreatedWithVersion metaOffFlags metaOffLogEndAtShutdown metaOffChecksum
  dsimp only
  rw [loadU64_storeU32_ne _ _ _ _ (by omega),
    loadU64_storeU64_ne _ _ _ _ (by omega),
    loadU64_set!_ne _ _ _ _ (by omega),
    loadU64_storeU64 _ _ _ (by simp only [size_storeU64, size_storeU32, size_copyRange, ByteArray.size_set!, zeroPage_size]; omega)]


theorem loadU64_encodeMetaPage_logEndAtShutdown (m : MetaPage) :
    loadU64 (encodeMetaPage m) metaOffLogEndAtShutdown =
      m.logEndAtShutdown := by
  unfold encodeMetaPage metaOffMagic metaOffFormatVersion metaOffPageSize metaOffGeneration metaOffRootPageId metaOffPageCount metaOffNextTxId metaOffLastCheckpointLsn metaOffRedoStartLsn metaOffLogStartLsn metaOffLogSegmentSize metaOffFsmSnapshotLsn metaOffCreatedWithVersion metaOffFlags metaOffLogEndAtShutdown metaOffChecksum
  dsimp only
  rw [loadU64_storeU32_ne _ _ _ _ (by omega),
    loadU64_storeU64 _ _ _ (by simp only [size_storeU64, size_storeU32, size_copyRange, ByteArray.size_set!, zeroPage_size]; omega)]


theorem loadU32_encodeMetaPage_formatVersion (m : MetaPage) :
    loadU32 (encodeMetaPage m) metaOffFormatVersion = kFormatVersion := by
  unfold encodeMetaPage metaOffMagic metaOffFormatVersion metaOffPageSize metaOffGeneration metaOffRootPageId metaOffPageCount metaOffNextTxId metaOffLastCheckpointLsn metaOffRedoStartLsn metaOffLogStartLsn metaOffLogSegmentSize metaOffFsmSnapshotLsn metaOffCreatedWithVersion metaOffFlags metaOffLogEndAtShutdown metaOffChecksum
  dsimp only
  rw [loadU32_storeU32_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_set!_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU32_ne _ _ _ _ (by omega),
    loadU32_storeU32 _ _ _ (by simp only [size_storeU64, size_storeU32, size_copyRange, ByteArray.size_set!, zeroPage_size]; omega)]


theorem loadU32_encodeMetaPage_pageSize (m : MetaPage) :
    loadU32 (encodeMetaPage m) metaOffPageSize = kPageSize.toUInt32 := by
  unfold encodeMetaPage metaOffMagic metaOffFormatVersion metaOffPageSize metaOffGeneration metaOffRootPageId metaOffPageCount metaOffNextTxId metaOffLastCheckpointLsn metaOffRedoStartLsn metaOffLogStartLsn metaOffLogSegmentSize metaOffFsmSnapshotLsn metaOffCreatedWithVersion metaOffFlags metaOffLogEndAtShutdown metaOffChecksum
  dsimp only
  rw [loadU32_storeU32_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_set!_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU64_ne _ _ _ _ (by omega),
    loadU32_storeU32 _ _ _ (by simp only [size_storeU64, size_storeU32, size_copyRange, ByteArray.size_set!, zeroPage_size]; omega)]


theorem getElem!_encodeMetaPage_flags (m : MetaPage) :
    (encodeMetaPage m)[metaOffFlags]! =
      if m.cleanShutdown then flagCleanShutdown else 0 := by
  unfold encodeMetaPage metaOffMagic metaOffFormatVersion metaOffPageSize metaOffGeneration metaOffRootPageId metaOffPageCount metaOffNextTxId metaOffLastCheckpointLsn metaOffRedoStartLsn metaOffLogStartLsn metaOffLogSegmentSize metaOffFsmSnapshotLsn metaOffCreatedWithVersion metaOffFlags metaOffLogEndAtShutdown metaOffChecksum
  dsimp only
  rw [getElem!_storeU32_ne _ _ _ _ (by omega),
    getElem!_storeU64_ne _ _ _ _ (by omega),
    ByteArray.getElem!_set!_self _ _ _ (by simp only [size_storeU64, size_storeU32, size_copyRange, ByteArray.size_set!, zeroPage_size]; omega)]


theorem getElem!_encodeMetaPage_magic (m : MetaPage) (i : Nat)
    (hi : i < 8) :
    (encodeMetaPage m)[i]! = metaMagic[i]! := by
  unfold encodeMetaPage metaOffMagic metaOffFormatVersion metaOffPageSize metaOffGeneration metaOffRootPageId metaOffPageCount metaOffNextTxId metaOffLastCheckpointLsn metaOffRedoStartLsn metaOffLogStartLsn metaOffLogSegmentSize metaOffFsmSnapshotLsn metaOffCreatedWithVersion metaOffFlags metaOffLogEndAtShutdown metaOffChecksum
  dsimp only
  rw [getElem!_storeU32_ne _ _ _ _ (by omega),
    getElem!_storeU64_ne _ _ _ _ (by omega),
    ByteArray.getElem!_set!_ne _ _ _ _ (by omega),
    getElem!_storeU64_ne _ _ _ _ (by omega),
    getElem!_storeU64_ne _ _ _ _ (by omega),
    getElem!_storeU64_ne _ _ _ _ (by omega),
    getElem!_storeU64_ne _ _ _ _ (by omega),
    getElem!_storeU64_ne _ _ _ _ (by omega),
    getElem!_storeU64_ne _ _ _ _ (by omega),
    getElem!_storeU64_ne _ _ _ _ (by omega),
    getElem!_storeU64_ne _ _ _ _ (by omega),
    getElem!_storeU64_ne _ _ _ _ (by omega),
    getElem!_storeU64_ne _ _ _ _ (by omega),
    getElem!_storeU32_ne _ _ _ _ (by omega),
    getElem!_storeU32_ne _ _ _ _ (by omega),
    getElem!_copyRange metaMagic zeroPage 0 0 8
      (by rw [zeroPage_size]; omega) i,
    if_pos ⟨by omega, hi⟩]
  simp only [Nat.sub_zero, Nat.zero_add]

-- ------------------------------------------------------------------
-- The checksum check on an encoded page
-- ------------------------------------------------------------------

/-- The stored checksum of an encoded meta page equals the CRC
of its first 4084 bytes: the sealing store sits outside the
checksummed range. -/
theorem checksum_ok_of_sealed (X : ByteArray) (hX : X.size = 4096) :
    loadU32 (storeU32 X metaOffChecksum
        (Crc32c.fresh.updateRange X 0 metaOffChecksum).value)
        metaOffChecksum =
      (Crc32c.fresh.updateRange (storeU32 X metaOffChecksum
        (Crc32c.fresh.updateRange X 0 metaOffChecksum).value) 0
        metaOffChecksum).value := by
  have hoc : metaOffChecksum = 4084 := rfl
  have hupd : (Crc32c.fresh.updateRange (storeU32 X metaOffChecksum
        (Crc32c.fresh.updateRange X 0 metaOffChecksum).value) 0
        metaOffChecksum) =
      Crc32c.fresh.updateRange X 0 metaOffChecksum :=
    Crc32c.updateRange_congr _ _ _ _ _ (fun i _ =>
      getElem!_storeU32_ne _ _ _ _ (by omega))
  rw [loadU32_storeU32 _ _ _ (by omega), hupd]

theorem metaPage_checksum_ok (m : MetaPage) :
    loadU32 (encodeMetaPage m) metaOffChecksum =
      (Crc32c.fresh.updateRange (encodeMetaPage m) 0
        metaOffChecksum).value := by
  unfold encodeMetaPage
  dsimp only
  exact checksum_ok_of_sealed _ (by
    simp only [size_storeU64, size_storeU32, size_copyRange,
      ByteArray.size_set!, zeroPage_size])

-- ------------------------------------------------------------------
-- S1.5 headline: the MetaPage round trip
-- ------------------------------------------------------------------

/-- Decoding an encoded meta page returns the original record:
every validation check passes and every field reads back. -/
theorem decodeMetaPage_encodeMetaPage (m : MetaPage) :
    decodeMetaPage (encodeMetaPage m) = .ok m := by
  have hgen := loadU64_encodeMetaPage_generation m
  have hroot := loadU64_encodeMetaPage_rootPageId m
  have hcount := loadU64_encodeMetaPage_pageCount m
  have htx := loadU64_encodeMetaPage_nextTxId m
  have hlast := loadU64_encodeMetaPage_lastCheckpointLsn m
  have hredo := loadU64_encodeMetaPage_redoStartLsn m
  have hlogstart := loadU64_encodeMetaPage_logStartLsn m
  have hseg := loadU64_encodeMetaPage_logSegmentSize m
  have hfsm := loadU64_encodeMetaPage_fsmSnapshotLsn m
  have hcreated := loadU64_encodeMetaPage_createdWithVersion m
  have hlogend := loadU64_encodeMetaPage_logEndAtShutdown m
  have hver := loadU32_encodeMetaPage_formatVersion m
  have hps := loadU32_encodeMetaPage_pageSize m
  have hcrc := metaPage_checksum_ok m
  have hmagic : magicMatches (encodeMetaPage m) = true := by
    unfold magicMatches
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    rw [getElem!_encodeMetaPage_magic m i hi]
    exact beq_self_eq_true _
  have hcs : (((encodeMetaPage m)[metaOffFlags]! &&&
      flagCleanShutdown) != 0) = m.cleanShutdown := by
    rw [getElem!_encodeMetaPage_flags]
    cases hb : m.cleanShutdown <;> decide
  unfold decodeMetaPage
  dsimp only
  rw [ite_eq_right (by simp [hcrc]),
    ite_eq_right (by simp [hmagic]),
    ite_eq_right (by simp [hver]),
    ite_eq_right (by simp [hps])]
  simp only [hgen, hroot, hcount, htx, hlast, hredo, hlogstart, hseg,
    hfsm, hcreated, hcs, hlogend]

-- ------------------------------------------------------------------
-- The A/B selection law
-- ------------------------------------------------------------------

set_option maxRecDepth 10000 in
/-- Two valid copies: the higher generation wins; a tie goes to
copy B (the codec's own deterministic rule). -/
theorem selectMetaPage_encode_encode (ma mb : MetaPage) :
    selectMetaPage (encodeMetaPage ma) (encodeMetaPage mb) =
      if ma.generation > mb.generation then
        { aValid := true, bValid := true, newestCopy := .a,
          metaPage := ma }
      else
        { aValid := true, bValid := true, newestCopy := .b,
          metaPage := mb } := by
  unfold selectMetaPage
  rw [decodeMetaPage_encodeMetaPage, decodeMetaPage_encodeMetaPage]
  by_cases h : ma.generation > mb.generation <;>
    simp [h, Except.isOk, Except.toBool]

set_option maxRecDepth 10000 in
/-- One valid copy (A) and one invalid copy: A wins. -/
theorem selectMetaPage_encode_error (ma : MetaPage)
    (bad : PageImage) (e : ErrorState)
    (hb : decodeMetaPage bad = .error e) :
    selectMetaPage (encodeMetaPage ma) bad =
      { aValid := true, bValid := false, newestCopy := .a,
        metaPage := ma } := by
  unfold selectMetaPage
  rw [decodeMetaPage_encodeMetaPage, hb]
  simp [Except.isOk, Except.toBool]

/-- One valid copy (B) and one invalid copy: B wins. -/
theorem selectMetaPage_error_encode (mb : MetaPage)
    (bad : PageImage) (e : ErrorState)
    (hb : decodeMetaPage bad = .error e) :
    selectMetaPage bad (encodeMetaPage mb) =
      { aValid := false, bValid := true, newestCopy := .b,
        metaPage := mb } := by
  unfold selectMetaPage
  rw [hb, decodeMetaPage_encodeMetaPage]
  dsimp only
  rfl

-- ------------------------------------------------------------------
-- The tree-page seal/verify law (the plan's cut candidate, F-17)
-- ------------------------------------------------------------------

/-- Sealing a page does not change its checksum: `pageChecksum`
reads only bytes outside the checksum field [28, 32). -/
theorem pageChecksum_of_sealed (img S : ByteArray)
    (hS : S = storeU32 img offChecksum (pageChecksum img)) :
    pageChecksum S = pageChecksum img := by
  have hoc : offChecksum = 28 := rfl
  have h1 : ∀ (c : Crc32c), c.updateRange S 0 offChecksum =
      c.updateRange img 0 offChecksum := by
    intro c
    apply Crc32c.updateRange_congr
    intro i _
    rw [hS]
    exact getElem!_storeU32_ne img offChecksum _ (0 + i) (by omega)
  have h3 : ∀ (c : Crc32c),
      c.updateRange S (offChecksum + 4)
          (kPageSize - (offChecksum + 4)) =
        c.updateRange img (offChecksum + 4)
          (kPageSize - (offChecksum + 4)) := by
    intro c
    apply Crc32c.updateRange_congr
    intro i _
    rw [hS]
    exact getElem!_storeU32_ne img offChecksum _
      (offChecksum + 4 + i) (by omega)
  unfold pageChecksum
  dsimp only
  rw [h1, h3]

theorem pageChecksum_seal (img : ByteArray) :
    pageChecksum (storeU32 img offChecksum (pageChecksum img)) =
      pageChecksum img :=
  pageChecksum_of_sealed img _ rfl

/-- A sealed page verifies. -/
theorem verifyChecksum_sealChecksum (img : PageImage)
    (hsz : img.size = kPageSize) :
    TreePage.verifyChecksum (TreePage.sealChecksum img) = true := by
  have hoc : offChecksum = 28 := rfl
  have hk : kPageSize = 4096 := rfl
  unfold TreePage.verifyChecksum TreePage.sealChecksum
  rw [loadU32_storeU32 img offChecksum (pageChecksum img)
      (by omega),
    pageChecksum_seal img]
  exact beq_self_eq_true _

end JomoDB.Proofs
