import Proofs.Bytes
import Proofs.Crc

namespace JomoDB.Proofs

/-!
LogRecord codec tie (TODO-PROOF S1.3, plan §6.2 item 1):
`decodeLogRecord ∘ encodeLogRecord = id` on well-formed records,
plus the framing/prefix lemma — decoding a stream whose first
record is an encoding reads exactly that record, whatever bytes
follow.

The encoder builds its output by successive appends (the `putU*`
builders, single pushes, and `++`), so the whole proof is
positional: each builder is characterised as a prefix plus an
explicit chunk array, loads at chunk boundaries read the chunk
values back (the `Proofs/Bytes.lean` readback lemmas), and the
decoder's `Reader` walks are evaluated against the chunk
concatenation by induction on the entry lists.

Well-formedness (`LogRecord.WellFormed` below) is exactly what
the round trip needs, per record kind: fields the kind's body
does not encode are at their defaults (the decoder rebuilds the
record from the header triple plus its own body), counts and
lengths survive their narrowing casts, span lists satisfy the
decoder's own validity checks, a PageImage body is exactly one
page, an FsmSnapshot header is self-consistent, and the whole
encoding fits the 4-byte length field.
-/

-- ------------------------------------------------------------------
-- Byte toolkit additions (congruence, extracts, prefix loads)
-- ------------------------------------------------------------------

/-- Loads agree when the bytes they read agree. -/
theorem loadU16_congr {b₁ b₂ : ByteArray} {o₁ o₂ : Nat}
    (h : ∀ i, i < 2 → b₁[o₁ + i]! = b₂[o₂ + i]!) :
    loadU16 b₁ o₁ = loadU16 b₂ o₂ := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  simp only [Nat.add_zero] at h0
  unfold loadU16
  rw [h0, h1]

theorem loadU32_congr {b₁ b₂ : ByteArray} {o₁ o₂ : Nat}
    (h : ∀ i, i < 4 → b₁[o₁ + i]! = b₂[o₂ + i]!) :
    loadU32 b₁ o₁ = loadU32 b₂ o₂ := by
  have hhi : ∀ i, i < 2 → b₁[o₁ + 2 + i]! = b₂[o₂ + 2 + i]! := by
    intro i hi
    have h' := h (2 + i) (by omega)
    rwa [← Nat.add_assoc, ← Nat.add_assoc] at h'
  unfold loadU32
  rw [loadU16_congr (fun i hi => h i (by omega)), loadU16_congr hhi]

theorem loadU64_congr {b₁ b₂ : ByteArray} {o₁ o₂ : Nat}
    (h : ∀ i, i < 8 → b₁[o₁ + i]! = b₂[o₂ + i]!) :
    loadU64 b₁ o₁ = loadU64 b₂ o₂ := by
  have hhi : ∀ i, i < 4 → b₁[o₁ + 4 + i]! = b₂[o₂ + 4 + i]! := by
    intro i hi
    have h' := h (4 + i) (by omega)
    rwa [← Nat.add_assoc, ← Nat.add_assoc] at h'
  unfold loadU64
  rw [loadU32_congr (fun i hi => h i (by omega)), loadU32_congr hhi]

/-- Bytes of an extract are bytes of the source, shifted. -/
theorem getElem!_extract (b : ByteArray) (s e i : Nat)
    (h : i < (b.extract s e).size) : (b.extract s e)[i]! = b[s + i]! := by
  have h2 : s + i < b.size :=
    ByteArray.getElem_extract_aux (xs := b) (start := s) (stop := e) h
  rw [getElem!_pos (b.extract s e) i h, getElem!_pos b (s + i) h2]
  exact ByteArray.getElem_extract h

/-- An empty extract is empty. -/
theorem extract_eq_empty (b : ByteArray) (i : Nat) :
    b.extract i i = ByteArray.empty := by
  have hsz : (b.extract i i).size = 0 := by
    rw [ByteArray.size_extract]
    omega
  exact ByteArray.size_eq_zero_iff.mp hsz

/-- ByteArray extensionality over the total `getElem!`. -/
theorem ext_getElem! (a b : ByteArray) (hsz : a.size = b.size)
    (h : ∀ i, i < a.size → a[i]! = b[i]!) : a = b := by
  apply ByteArray.ext_getElem hsz
  intro i hi hi'
  rw [← getElem!_pos a i hi, ← getElem!_pos b i hi']
  exact h i hi

/-- Extracts agree when the underlying bytes agree on the
extracted range. -/
theorem extract_congr (b₁ b₂ : ByteArray) (s e : Nat)
    (hsz : b₁.size = b₂.size)
    (h : ∀ i, s ≤ i → i < min e b₁.size → b₁[i]! = b₂[i]!) :
    b₁.extract s e = b₂.extract s e := by
  apply ext_getElem!
  · rw [ByteArray.size_extract, ByteArray.size_extract, hsz]
  · intro i hi
    have hnum : s + i < min e b₁.size := by
      rw [ByteArray.size_extract] at hi; omega
    have hi' : i < (b₂.extract s e).size := by
      rw [ByteArray.size_extract, ← hsz]
      rw [ByteArray.size_extract] at hi; exact hi
    rw [getElem!_extract _ _ _ _ hi, getElem!_extract _ _ _ _ hi']
    exact h (s + i) (by omega) hnum

/-- A `storeU32` below the extracted range does not affect the
extract. -/
theorem extract_storeU32_range (B : ByteArray) (off : Nat) (v : UInt32)
    (s e : Nat) (h : off + 4 ≤ s) :
    (storeU32 B off v).extract s e = B.extract s e :=
  extract_congr _ _ s e (size_storeU32 B off v)
    (fun i hi _ => getElem!_storeU32_ne B off v i (by omega))

/-- The left part of an append, extracted at its own length. -/
theorem extract_append_left (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  ext1
  simp

theorem loadU32_append_left (b₁ b₂ : ByteArray) (off : Nat)
    (h : off + 4 ≤ b₁.size) :
    loadU32 (b₁ ++ b₂) off = loadU32 b₁ off :=
  loadU32_congr (fun i _ => getElem!_append_left b₁ b₂ (off + i) (by omega))

theorem loadU64_append_left (b₁ b₂ : ByteArray) (off : Nat)
    (h : off + 8 ≤ b₁.size) :
    loadU64 (b₁ ++ b₂) off = loadU64 b₁ off :=
  loadU64_congr (fun i _ => getElem!_append_left b₁ b₂ (off + i) (by omega))

theorem loadU64_append_right (b₁ b₂ : ByteArray) (i : Nat)
    (hi : i + 8 ≤ b₂.size) :
    loadU64 (b₁ ++ b₂) (b₁.size + i) = loadU64 b₂ i := by
  apply loadU64_congr (b₁ := b₁ ++ b₂) (b₂ := b₂) (o₁ := b₁.size + i) (o₂ := i)
  intro j _
  rw [getElem!_append_right _ _ _ (by omega) (by omega),
    show b₁.size + i + j - b₁.size = i + j by omega]

/-- A load strictly inside the prefix survives a `putU32` append. -/
theorem loadU32_putU32_prefix (o : ByteArray) (v : UInt32) (off : Nat)
    (h : off + 4 ≤ o.size) :
    loadU32 (putU32 o v) off = loadU32 o off :=
  loadU32_congr (fun i _ => getElem!_putU32_lt o v (off + i) (by omega))

theorem loadU64_putU64_prefix (o : ByteArray) (v : UInt64) (off : Nat)
    (h : off + 8 ≤ o.size) :
    loadU64 (putU64 o v) off = loadU64 o off :=
  loadU64_congr (fun i _ => getElem!_putU64_lt o v (off + i) (by omega))

theorem loadU64_putU32_prefix (o : ByteArray) (v : UInt32) (off : Nat)
    (h : off + 8 ≤ o.size) :
    loadU64 (putU32 o v) off = loadU64 o off :=
  loadU64_congr (fun i _ => getElem!_putU32_lt o v (off + i) (by omega))

/-- A load disjoint from a `storeU32` survives it. -/
theorem loadU64_storeU32_ne (img : ByteArray) (off off₂ : Nat) (v : UInt32)
    (h : off + 8 ≤ off₂ ∨ off₂ + 4 ≤ off) :
    loadU64 (storeU32 img off₂ v) off = loadU64 img off :=
  loadU64_congr (fun i _ => getElem!_storeU32_ne img off₂ v (off + i) (by omega))

theorem loadU32_storeU64_ne (img : ByteArray) (off off₂ : Nat) (v : UInt64)
    (h : off + 4 ≤ off₂ ∨ off₂ + 8 ≤ off) :
    loadU32 (storeU64 img off₂ v) off = loadU32 img off :=
  loadU32_congr (fun i _ => getElem!_storeU64_ne img off₂ v (off + i) (by omega))

theorem loadU64_storeU64_ne (img : ByteArray) (off off₂ : Nat) (v : UInt64)
    (h : off + 8 ≤ off₂ ∨ off₂ + 8 ≤ off) :
    loadU64 (storeU64 img off₂ v) off = loadU64 img off :=
  loadU64_congr (fun i _ => getElem!_storeU64_ne img off₂ v (off + i) (by omega))

-- ------------------------------------------------------------------
-- Chunk algebra: every encoder append is `prefix ++ chunk`
-- ------------------------------------------------------------------

/-- The bytes `putU16` appends, as a standalone array. -/
def u16Chunk (v : UInt16) : ByteArray := putU16 ByteArray.empty v
/-- The bytes `putU32` appends, as a standalone array. -/
def u32Chunk (v : UInt32) : ByteArray := putU32 ByteArray.empty v
/-- The bytes `putU64` appends, as a standalone array. -/
def u64Chunk (v : UInt64) : ByteArray := putU64 ByteArray.empty v

theorem push_append (o : ByteArray) (x : UInt8) :
    o.push x = o ++ ⟨#[x]⟩ := by
  have h : (o.push x).data = (o ++ ⟨#[x]⟩).data := by
    rw [ByteArray.data_push, ByteArray.data_append, Array.push_eq_append]
  exact ByteArray.ext h

theorem putU16_append (o : ByteArray) (v : UInt16) :
    putU16 o v = o ++ u16Chunk v := by
  apply ByteArray.ext
  simp only [putU16, u16Chunk, ByteArray.data_push, ByteArray.data_append,
    Array.push_eq_append]
  rw [show ByteArray.empty.data = (#[] : Array UInt8) from rfl,
    Array.empty_append, Array.append_assoc]

theorem putU32_append (o : ByteArray) (v : UInt32) :
    putU32 o v = o ++ u32Chunk v := by
  show putU32 o v = o ++ putU32 ByteArray.empty v
  rw [putU32_eq, putU32_eq, putU16_append, putU16_append, ByteArray.append_assoc]
  congr 1

theorem putU64_append (o : ByteArray) (v : UInt64) :
    putU64 o v = o ++ u64Chunk v := by
  show putU64 o v = o ++ putU64 ByteArray.empty v
  rw [putU64_eq, putU64_eq, putU32_append, putU32_append, ByteArray.append_assoc]
  congr 1

theorem size_u16Chunk (v : UInt16) : (u16Chunk v).size = 2 := by
  have h := size_putU16 ByteArray.empty v
  simpa [u16Chunk] using h

theorem size_u32Chunk (v : UInt32) : (u32Chunk v).size = 4 := by
  have h := size_putU32 ByteArray.empty v
  simpa [u32Chunk] using h

theorem size_u64Chunk (v : UInt64) : (u64Chunk v).size = 8 := by
  have h := size_putU64 ByteArray.empty v
  simpa [u64Chunk] using h

theorem loadU16_u16Chunk (v : UInt16) : loadU16 (u16Chunk v) 0 = v := by
  have h := loadU16_putU16 ByteArray.empty v
  simpa [u16Chunk] using h

theorem loadU32_u32Chunk (v : UInt32) : loadU32 (u32Chunk v) 0 = v := by
  have h := loadU32_putU32 ByteArray.empty v
  simpa [u32Chunk] using h

theorem loadU64_u64Chunk (v : UInt64) : loadU64 (u64Chunk v) 0 = v := by
  have h := loadU64_putU64 ByteArray.empty v
  simpa [u64Chunk] using h

/-- Concatenation of per-entry chunks, in list order. -/
def chunks {α : Type} (chunk : α → ByteArray) (L : List α) : ByteArray :=
  L.foldr (fun x acc => chunk x ++ acc) ByteArray.empty

theorem chunks_cons {α : Type} (chunk : α → ByteArray) (x : α) (L : List α) :
    chunks chunk (x :: L) = chunk x ++ chunks chunk L :=
  rfl

theorem chunks_nil {α : Type} (chunk : α → ByteArray) :
    chunks chunk ([] : List α) = ByteArray.empty :=
  rfl

/-- Any fold whose step appends a per-entry chunk is the prefix
plus the chunk concatenation — the one induction behind every
builder characterisation below. -/
theorem foldl_append_form {α : Type} (chunk : α → ByteArray)
    (step : ByteArray → α → ByteArray)
    (hstep : ∀ o x, step o x = o ++ chunk x) (L : List α) :
    ∀ o, L.foldl step o = o ++ chunks chunk L := by
  induction L with
  | nil => intro o; simp [chunks]
  | cons x L ih =>
    intro o
    rw [List.foldl_cons, ih, hstep, chunks_cons, ByteArray.append_assoc]

theorem foldl_add_sizes {α : Type} (sz : α → Nat) (L : List α) (a : Nat) :
    L.foldl (fun n x => n + sz x) a =
      a + L.foldl (fun n x => n + sz x) 0 := by
  induction L generalizing a with
  | nil => simp
  | cons x L ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (a + sz x), ih (0 + sz x)]
    omega

theorem size_chunks {α : Type} (chunk : α → ByteArray) (sz : α → Nat)
    (hsz : ∀ x, (chunk x).size = sz x) (L : List α) :
    (chunks chunk L).size = L.foldl (fun n x => n + sz x) 0 := by
  induction L with
  | nil => simp [chunks]
  | cons x L ih =>
    have hsum : (x :: L).foldl (fun n x => n + sz x) 0 =
        sz x + L.foldl (fun n x => n + sz x) 0 := by
      rw [List.foldl_cons, foldl_add_sizes]
      omega
    rw [chunks_cons, ByteArray.size_append, hsz, ih, hsum]

-- ------------------------------------------------------------------
-- The body builders, characterised as header ++ body chunk
-- ------------------------------------------------------------------

/-- One span's encoding chunk (offset, before length, after
length, before bytes, after bytes). -/
def spanChunk (s : LogSpan) : ByteArray :=
  ((u16Chunk s.offset ++ u16Chunk s.before.size.toUInt16) ++
    u16Chunk s.after.size.toUInt16 ++ s.before) ++ s.after

theorem size_spanChunk (s : LogSpan) :
    (spanChunk s).size = 6 + s.before.size + s.after.size := by
  simp [spanChunk, ByteArray.size_append, size_u16Chunk]

/-- The step `putSpans`' loop performs on one span. -/
def putSpan (o : ByteArray) (s : LogSpan) : ByteArray :=
  ((putU16 (putU16 (putU16 o s.offset) s.before.size.toUInt16)
    s.after.size.toUInt16) ++ s.before) ++ s.after

theorem putSpan_append (o : ByteArray) (s : LogSpan) :
    putSpan o s = o ++ spanChunk s := by
  unfold putSpan spanChunk
  rw [putU16_append, putU16_append, putU16_append]
  simp only [ByteArray.append_assoc, ByteArray.empty_append]

theorem putSpans_eq (out : ByteArray) (r : LogRecord) :
    putSpans out r =
      out ++ (u64Chunk r.pageId ++
        (u16Chunk r.spans.size.toUInt16 ++ chunks spanChunk r.spans.toList)) := by
  have hfold : putSpans out r = r.spans.toList.foldl putSpan
      (putU16 (putU64 out r.pageId) r.spans.size.toUInt16) := by
    unfold putSpans
    simp only [Array.forIn_pure_yield_eq_foldl, Array.foldl_toList]
    rfl
  rw [hfold, foldl_append_form spanChunk putSpan putSpan_append,
    putU64_append, putU16_append]
  simp only [ByteArray.append_assoc]

/-- One ATT entry's encoding chunk (25 bytes). -/
def attChunk (e : AttEntry) : ByteArray :=
  u64Chunk e.txId ++ (⟨#[e.status.toByte]⟩ ++
    (u64Chunk e.firstLsn ++ u64Chunk e.lastLsn))

theorem size_singleton (x : UInt8) : (⟨#[x]⟩ : ByteArray).size = 1 := rfl

theorem size_attChunk (e : AttEntry) : (attChunk e).size = 25 := by
  simp [attChunk, ByteArray.size_append, size_u64Chunk, size_singleton]

/-- The step `putEndCheckpoint`'s ATT loop performs. -/
def putAttEntry (o : ByteArray) (e : AttEntry) : ByteArray :=
  putU64 (putU64 ((putU64 o e.txId).push e.status.toByte) e.firstLsn) e.lastLsn

theorem putAttEntry_append (o : ByteArray) (e : AttEntry) :
    putAttEntry o e = o ++ attChunk e := by
  unfold putAttEntry attChunk
  rw [putU64_append, putU64_append, push_append, putU64_append]
  simp only [ByteArray.append_assoc, ByteArray.empty_append]

/-- One DPT entry's encoding chunk (16 bytes). -/
def dptChunk (e : DptEntry) : ByteArray :=
  u64Chunk e.pageId ++ u64Chunk e.recLsn

theorem size_dptChunk (e : DptEntry) : (dptChunk e).size = 16 := by
  simp [dptChunk, ByteArray.size_append, size_u64Chunk]

/-- The step `putEndCheckpoint`'s DPT loop performs. -/
def putDptEntry (o : ByteArray) (e : DptEntry) : ByteArray :=
  putU64 (putU64 o e.pageId) e.recLsn

theorem putDptEntry_append (o : ByteArray) (e : DptEntry) :
    putDptEntry o e = o ++ dptChunk e := by
  unfold putDptEntry dptChunk
  rw [putU64_append, putU64_append]
  simp only [ByteArray.append_assoc, ByteArray.empty_append]

theorem putEndCheckpoint_eq (out : ByteArray) (r : LogRecord) :
    putEndCheckpoint out r =
      out ++ (u64Chunk r.beginCheckpointLsn ++ (u64Chunk r.redoStartLsn ++
        (u64Chunk r.rootPageId ++ (u64Chunk r.pageCount ++
          (u32Chunk r.att.size.toUInt32 ++ (chunks attChunk r.att.toList ++
            (u32Chunk r.dpt.size.toUInt32 ++ chunks dptChunk r.dpt.toList))))))) := by
  have hfold : putEndCheckpoint out r =
      r.dpt.toList.foldl putDptEntry
        (putU32 (r.att.toList.foldl putAttEntry
          (putU32 (putU64 (putU64 (putU64 (putU64 out r.beginCheckpointLsn)
            r.redoStartLsn) r.rootPageId) r.pageCount) r.att.size.toUInt32))
          r.dpt.size.toUInt32) := by
    unfold putEndCheckpoint
    simp only [Array.forIn_pure_yield_eq_foldl, Array.foldl_toList]
    rfl
  rw [hfold, foldl_append_form dptChunk putDptEntry putDptEntry_append,
    foldl_append_form attChunk putAttEntry putAttEntry_append,
    putU64_append, putU64_append, putU64_append, putU64_append,
    putU32_append, putU32_append]
  simp only [ByteArray.append_assoc]

/-- One FSM entry's encoding chunk (6 bytes). -/
def fsmChunk (e : FsmSnapshotEntry) : ByteArray :=
  u16Chunk e.freeBytes ++ (u16Chunk e.garbageBytes ++ (⟨#[e.kind]⟩ ++ ⟨#[e.state]⟩))

theorem size_fsmChunk (e : FsmSnapshotEntry) : (fsmChunk e).size = 6 := by
  simp [fsmChunk, ByteArray.size_append, size_u16Chunk, size_singleton]

/-- The step `putFsmSnapshot`'s entry loop performs. -/
def putFsmEntry (o : ByteArray) (e : FsmSnapshotEntry) : ByteArray :=
  ((putU16 (putU16 o e.freeBytes) e.garbageBytes).push e.kind).push e.state

theorem putFsmEntry_append (o : ByteArray) (e : FsmSnapshotEntry) :
    putFsmEntry o e = o ++ fsmChunk e := by
  unfold putFsmEntry fsmChunk
  rw [putU16_append, putU16_append, push_append, push_append]
  simp only [ByteArray.append_assoc, ByteArray.empty_append]

theorem putFsmSnapshot_eq (out : ByteArray) (r : LogRecord) :
    putFsmSnapshot out r =
      out ++ (u32Chunk r.chunkIndex ++ (u32Chunk r.chunkCount ++
        (⟨#[if r.finalChunk then 1 else 0]⟩ ++ (u64Chunk r.fsmFirstPageId ++
          (u32Chunk r.fsmEntries.size.toUInt32 ++
            chunks fsmChunk r.fsmEntries.toList))))) := by
  have hfold : putFsmSnapshot out r =
      r.fsmEntries.toList.foldl putFsmEntry
        (putU32 (putU64 ((putU32 (putU32 out r.chunkIndex)
          r.chunkCount).push (if r.finalChunk then 1 else 0))
          r.fsmFirstPageId) r.fsmEntries.size.toUInt32) := by
    unfold putFsmSnapshot
    simp only [Array.forIn_pure_yield_eq_foldl, Array.foldl_toList]
    rfl
  rw [hfold, foldl_append_form fsmChunk putFsmEntry putFsmEntry_append,
    putU32_append, putU32_append, push_append, putU64_append, putU32_append]
  simp only [ByteArray.append_assoc]

-- ------------------------------------------------------------------
-- The encoded record: header chunk, body chunk, whole body
-- ------------------------------------------------------------------

/-- The 21-byte header (length placeholder, type byte, txId,
prevLsn) as built from empty. -/
def hdr (r : LogRecord) : ByteArray :=
  u32Chunk 0 ++ (⟨#[r.type.toByte]⟩ ++ (u64Chunk r.txId ++ u64Chunk r.prevLsn))

theorem size_hdr (r : LogRecord) : (hdr r).size = 21 := by
  simp [hdr, ByteArray.size_append, size_u32Chunk, size_singleton, size_u64Chunk]

/-- The body bytes after the header, per record kind, in the
right-nested append form the reader lemmas consume. -/
def bodyChunk (r : LogRecord) : ByteArray :=
  match r.type with
  | .update =>
    u64Chunk r.pageId ++
      (u16Chunk r.spans.size.toUInt16 ++ chunks spanChunk r.spans.toList)
  | .clr =>
    u64Chunk r.undoNextLsn ++ (u64Chunk r.pageId ++
      (u16Chunk r.spans.size.toUInt16 ++ chunks spanChunk r.spans.toList))
  | .pageImage | .pageRewrite => u64Chunk r.pageId ++ r.pageImage
  | .endCheckpoint =>
    u64Chunk r.beginCheckpointLsn ++ (u64Chunk r.redoStartLsn ++
      (u64Chunk r.rootPageId ++ (u64Chunk r.pageCount ++
        (u32Chunk r.att.size.toUInt32 ++ (chunks attChunk r.att.toList ++
          (u32Chunk r.dpt.size.toUInt32 ++ chunks dptChunk r.dpt.toList))))))
  | .fsmSnapshot =>
    u32Chunk r.chunkIndex ++ (u32Chunk r.chunkCount ++
      (⟨#[if r.finalChunk then 1 else 0]⟩ ++ (u64Chunk r.fsmFirstPageId ++
        (u32Chunk r.fsmEntries.size.toUInt32 ++
          chunks fsmChunk r.fsmEntries.toList))))
  | _ => ByteArray.empty

/-- Header plus body, in the encoder's own form: the record
before the length is stored and the CRC appended. -/
def bodyOf (r : LogRecord) : ByteArray :=
  match r.type with
  | .commit => hdr r
  | .abort => hdr r
  | .end => hdr r
  | .beginCheckpoint => hdr r
  | .update => putSpans (hdr r) r
  | .clr => putSpans (putU64 (hdr r) r.undoNextLsn) r
  | .pageImage => putU64 (hdr r) r.pageId ++ r.pageImage
  | .pageRewrite => putU64 (hdr r) r.pageId ++ r.pageImage
  | .endCheckpoint => putEndCheckpoint (hdr r) r
  | .fsmSnapshot => putFsmSnapshot (hdr r) r

/-- The encoder's body is the header plus the body chunk. -/
theorem bodyOf_eq (r : LogRecord) : bodyOf r = hdr r ++ bodyChunk r := by
  cases ht : r.type <;>
    simp [bodyOf, bodyChunk, ht, putSpans_eq, putEndCheckpoint_eq,
      putFsmSnapshot_eq, putU64_append, ByteArray.append_assoc]

theorem size_bodyOf (r : LogRecord) :
    (bodyOf r).size = 21 + (bodyChunk r).size := by
  rw [bodyOf_eq, ByteArray.size_append, size_hdr]

theorem hdr_prefix (r : LogRecord) :
    putU64 (putU64 ((putU32 ByteArray.empty 0).push r.type.toByte)
      r.txId) r.prevLsn = hdr r := by
  rw [putU32_append, push_append, putU64_append, putU64_append]
  simp only [hdr, ByteArray.append_assoc, ByteArray.empty_append]

theorem pure_id (x : ByteArray) : (pure x : Id ByteArray) = x := rfl

/-- The encoder, characterised: store the total length into the
body's first four bytes, then append the body's CRC. -/
theorem encodeLogRecord_eq (r : LogRecord) :
    encodeLogRecord r =
      putU32 (storeU32 (bodyOf r) 0 ((bodyOf r).size + 4).toUInt32)
        (crc32c (storeU32 (bodyOf r) 0 ((bodyOf r).size + 4).toUInt32)) := by
  unfold encodeLogRecord
  dsimp only [Id.run]
  rw [hdr_prefix]
  unfold bodyOf
  rw [pure_id]
  rfl

theorem size_encodeLogRecord (r : LogRecord) :
    (encodeLogRecord r).size = (bodyOf r).size + 4 := by
  rw [encodeLogRecord_eq, size_putU32, size_storeU32]

-- ------------------------------------------------------------------
-- Well-formedness: exactly what the round trip needs
-- ------------------------------------------------------------------

/-- The decoder's span-list check, in the consecutive form its
loop maintains: each span starts at or after the previous
span's before-image end, and its before image fits the page. -/
def LogRecord.SpansValidFrom : Nat → List LogSpan → Prop
  | _, [] => True
  | be, s :: rest =>
    be ≤ s.offset.toNat ∧ s.offset.toNat + s.before.size ≤ 4096 ∧
      LogRecord.SpansValidFrom (s.offset.toNat + s.before.size) rest

theorem LogRecord.spansValidFrom_cons (be : Nat) (s : LogSpan)
    (rest : List LogSpan) :
    LogRecord.SpansValidFrom be (s :: rest) =
      (be ≤ s.offset.toNat ∧ s.offset.toNat + s.before.size ≤ 4096 ∧
        LogRecord.SpansValidFrom (s.offset.toNat + s.before.size) rest) :=
  rfl

/-- Well-formed records. Field-wise: any field a record kind's
body does not encode is at the default the decoder rebuilds;
counts and lengths survive their narrowing casts; span lists
satisfy the decoder's own checks; a page-image body is exactly
one page; an FSM header is self-consistent; and the whole
encoding fits the 4-byte length field. -/
def LogRecord.WellFormed (r : LogRecord) : Prop :=
  (encodeLogRecord r).size < 4294967296 ∧
  (r.type ≠ .update ∧ r.type ≠ .clr ∧ r.type ≠ .pageImage ∧
      r.type ≠ .pageRewrite → r.pageId = 0) ∧
  (r.type ≠ .update ∧ r.type ≠ .clr → r.spans = #[]) ∧
  (r.type ≠ .clr → r.undoNextLsn = 0) ∧
  (r.type ≠ .pageImage ∧ r.type ≠ .pageRewrite → r.pageImage = zeroPage) ∧
  (r.type = .pageImage ∨ r.type = .pageRewrite → r.pageImage.size = 4096) ∧
  (r.type ≠ .endCheckpoint → r.beginCheckpointLsn = 0 ∧ r.redoStartLsn = 0 ∧
    r.rootPageId = 0 ∧ r.pageCount = 0 ∧ r.att = #[] ∧ r.dpt = #[]) ∧
  (r.type = .endCheckpoint → r.att.size < 4294967296 ∧
    r.dpt.size < 4294967296) ∧
  (r.type ≠ .fsmSnapshot → r.chunkIndex = 0 ∧ r.chunkCount = 0 ∧
    r.finalChunk = false ∧ r.fsmFirstPageId = 0 ∧ r.fsmEntries = #[]) ∧
  (r.type = .fsmSnapshot → r.chunkCount ≠ 0 ∧ r.chunkIndex < r.chunkCount ∧
    (r.finalChunk ↔ r.chunkIndex + 1 = r.chunkCount) ∧
    r.fsmEntries.size < 4294967296) ∧
  (r.type = .update ∨ r.type = .clr → r.spans.size < 65536 ∧
    (∀ s ∈ r.spans, s.before.size < 65536 ∧ s.after.size < 65536) ∧
    LogRecord.SpansValidFrom 0 r.spans.toList) ∧
  (r.type = .update → r.spans ≠ #[])

-- ------------------------------------------------------------------
-- Header facts about the encoding (no well-formedness needed,
-- except where the length field's value matters)
-- ------------------------------------------------------------------

theorem getElem!_singleton (x : UInt8) : (⟨#[x]⟩ : ByteArray)[0]! = x := rfl

theorem ofByte?_toByte (t : LogRecordType) :
    LogRecordType.ofByte? t.toByte = some t := by
  cases t <;> rfl

theorem attStatus_ofByte?_toByte (s : AttStatus) :
    AttStatus.ofByte? s.toByte = some s := by
  cases s <;> rfl

/-- The stored length field reads back. -/
theorem loadU32_encodeLogRecord_zero (r : LogRecord) :
    loadU32 (encodeLogRecord r) 0 = ((bodyOf r).size + 4).toUInt32 := by
  have hsz : (storeU32 (bodyOf r) 0 ((bodyOf r).size + 4).toUInt32).size =
      (bodyOf r).size := size_storeU32 ..
  have hB : (bodyOf r).size = 21 + (bodyChunk r).size := size_bodyOf r
  rw [encodeLogRecord_eq, loadU32_putU32_prefix _ _ 0 (by omega),
    loadU32_storeU32 _ _ _ (by omega)]

/-- The type byte reads back. -/
theorem getElem!_encodeLogRecord_type (r : LogRecord) :
    (encodeLogRecord r)[4]! = r.type.toByte := by
  have h1 : (encodeLogRecord r)[4]! =
      (storeU32 (bodyOf r) 0 ((bodyOf r).size + 4).toUInt32)[4]! := by
    rw [encodeLogRecord_eq, putU32_append]
    exact getElem!_append_left _ _ 4 (by rw [size_storeU32, size_bodyOf]; omega)
  rw [h1, getElem!_storeU32_ne _ _ _ 4 (by omega), bodyOf_eq,
    getElem!_append_left _ _ 4 (by rw [size_hdr]; omega), hdr,
    getElem!_append_right _ _ 4 (by rw [size_u32Chunk]; omega)
      (by simp [size_u32Chunk, size_singleton, ByteArray.size_append,
        size_u64Chunk]),
    show 4 - (u32Chunk 0).size = 0 by rw [size_u32Chunk],
    getElem!_append_left _ _ 0 (by rw [size_singleton]; omega),
    getElem!_singleton]

/-- The header txId reads back. -/
theorem loadU64_encodeLogRecord_txId (r : LogRecord) :
    loadU64 (encodeLogRecord r) 5 = r.txId := by
  have hsz : (storeU32 (bodyOf r) 0 ((bodyOf r).size + 4).toUInt32).size =
      (bodyOf r).size := size_storeU32 ..
  have hB : (bodyOf r).size = 21 + (bodyChunk r).size := size_bodyOf r
  rw [encodeLogRecord_eq, loadU64_putU32_prefix _ _ 5 (by omega),
    loadU64_storeU32_ne _ 5 0 _ (by omega), bodyOf_eq,
    loadU64_append_left _ _ 5 (by rw [size_hdr]; omega),
    ← loadU64_u64Chunk r.txId]
  apply loadU64_congr (b₂ := u64Chunk r.txId) (o₂ := 0)
  intro i hi
  have hs0 : (u32Chunk 0).size = 4 := size_u32Chunk 0
  have hs1 : (⟨#[r.type.toByte]⟩ : ByteArray).size = 1 := size_singleton _
  have hszr : (⟨#[r.type.toByte]⟩ ++
      (u64Chunk r.txId ++ u64Chunk r.prevLsn)).size = 17 := by
    simp [ByteArray.size_append, size_singleton, size_u64Chunk]
  have hszr2 : (u64Chunk r.txId ++ u64Chunk r.prevLsn).size = 16 := by
    simp [ByteArray.size_append, size_u64Chunk]
  rw [Nat.zero_add, hdr,
    getElem!_append_right _ _ _ (by omega) (by omega),
    show 5 + i - (u32Chunk 0).size = 1 + i by omega,
    getElem!_append_right _ _ _ (by omega) (by omega),
    show 1 + i - (⟨#[r.type.toByte]⟩ : ByteArray).size = i by omega,
    getElem!_append_left _ _ i (by rw [size_u64Chunk]; exact hi)]

/-- The header prevLsn reads back. -/
theorem loadU64_encodeLogRecord_prevLsn (r : LogRecord) :
    loadU64 (encodeLogRecord r) 13 = r.prevLsn := by
  have hsz : (storeU32 (bodyOf r) 0 ((bodyOf r).size + 4).toUInt32).size =
      (bodyOf r).size := size_storeU32 ..
  have hB : (bodyOf r).size = 21 + (bodyChunk r).size := size_bodyOf r
  rw [encodeLogRecord_eq, loadU64_putU32_prefix _ _ 13 (by omega),
    loadU64_storeU32_ne _ 13 0 _ (by omega), bodyOf_eq,
    loadU64_append_left _ _ 13 (by rw [size_hdr]; omega),
    ← loadU64_u64Chunk r.prevLsn]
  apply loadU64_congr (b₂ := u64Chunk r.prevLsn) (o₂ := 0)
  intro i hi
  have hs0 : (u32Chunk 0).size = 4 := size_u32Chunk 0
  have hs1 : (⟨#[r.type.toByte]⟩ : ByteArray).size = 1 := size_singleton _
  have hsT : (u64Chunk r.txId).size = 8 := size_u64Chunk _
  have hsP : (u64Chunk r.prevLsn).size = 8 := size_u64Chunk _
  have hszr : (⟨#[r.type.toByte]⟩ ++
      (u64Chunk r.txId ++ u64Chunk r.prevLsn)).size = 17 := by
    simp [ByteArray.size_append, size_singleton, size_u64Chunk]
  have hszr2 : (u64Chunk r.txId ++ u64Chunk r.prevLsn).size = 16 := by
    simp [ByteArray.size_append, size_u64Chunk]
  rw [Nat.zero_add, hdr,
    getElem!_append_right _ _ _ (by omega) (by omega),
    show 13 + i - (u32Chunk 0).size = 9 + i by omega,
    getElem!_append_right _ _ _ (by omega) (by omega),
    show 9 + i - (⟨#[r.type.toByte]⟩ : ByteArray).size = 8 + i by omega,
    getElem!_append_right _ _ _ (by omega) (by omega),
    show 8 + i - (u64Chunk r.txId).size = i by omega]

/-- The body slice of the encoding is exactly the body chunk. -/
theorem extract_encodeLogRecord_body (r : LogRecord) :
    (encodeLogRecord r).extract 21 (bodyOf r).size = bodyChunk r := by
  have hs : (storeU32 (bodyOf r) 0 ((bodyOf r).size + 4).toUInt32).size =
      (bodyOf r).size := size_storeU32 ..
  have hB : 21 ≤ (bodyOf r).size := by rw [size_bodyOf]; omega
  have step1 : (encodeLogRecord r).extract 21 (bodyOf r).size =
      (storeU32 (bodyOf r) 0 ((bodyOf r).size + 4).toUInt32).extract 21
        (bodyOf r).size := by
    rw [encodeLogRecord_eq, putU32_append, ByteArray.extract_append]
    have hempty : (u32Chunk (crc32c (storeU32 (bodyOf r) 0
        ((bodyOf r).size + 4).toUInt32))).extract
        (21 - (storeU32 (bodyOf r) 0 ((bodyOf r).size + 4).toUInt32).size)
        ((bodyOf r).size -
          (storeU32 (bodyOf r) 0 ((bodyOf r).size + 4).toUInt32).size) =
        ByteArray.empty :=
      ByteArray.size_eq_zero_iff.mp (by
        rw [ByteArray.size_extract, hs]; omega)
    rw [hempty, ByteArray.append_empty]
  rw [step1, extract_storeU32_range _ _ _ 21 _ (by omega), bodyOf_eq,
    ByteArray.size_append,
    show (21 : Nat) = (hdr r).size + 0 by rw [size_hdr],
    ByteArray.extract_append_size_add' (a := hdr r) (b := bodyChunk r)
      (i := 0) (j := (bodyChunk r).size) (k := (hdr r).size) rfl,
    ByteArray.extract_zero_size]

-- ------------------------------------------------------------------
-- Positional agreement and reader evaluation
-- ------------------------------------------------------------------

/-- `B` agrees with the chunk `c` at position `p`: every byte of
`c` is found in `B` at `p + j`. -/
def AgreeAt (B c : ByteArray) (p : Nat) : Prop :=
  ∀ j, j < c.size → B[p + j]! = c[j]!

theorem agreeAt_self (c : ByteArray) : AgreeAt c c 0 :=
  fun j _ => by rw [Nat.zero_add]

theorem agreeAt_append_left {a b c : ByteArray} {p : Nat}
    (h : AgreeAt a c p) (hbound : p + c.size ≤ a.size) :
    AgreeAt (a ++ b) c p :=
  fun j hj => by
    rw [getElem!_append_left _ _ _ (by omega)]
    exact h j hj

theorem agreeAt_append_right {a b c : ByteArray} {p : Nat}
    (h : AgreeAt b c p) (hbound : p + c.size ≤ b.size) :
    AgreeAt (a ++ b) c (a.size + p) :=
  fun j hj => by
    rw [getElem!_append_right _ _ _ (by omega) (by omega),
      show a.size + p + j - a.size = p + j by omega]
    exact h j hj

theorem agreeAt_head {B a b : ByteArray} {p : Nat}
    (h : AgreeAt B (a ++ b) p) : AgreeAt B a p :=
  fun j hj => by
    have hj' : j < (a ++ b).size := by
      rw [ByteArray.size_append]; omega
    have e := h j hj'
    rwa [getElem!_append_left _ _ _ (by omega)] at e

theorem agreeAt_tail {B a b : ByteArray} {p : Nat}
    (h : AgreeAt B (a ++ b) p) : AgreeAt B b (p + a.size) :=
  fun j hj => by
    have hj' : a.size + j < (a ++ b).size := by
      rw [ByteArray.size_append]; omega
    have e := h (a.size + j) hj'
    rwa [getElem!_append_right _ _ _ (by omega) (by omega),
      show a.size + j - a.size = j by omega,
      show p + (a.size + j) = p + a.size + j by omega] at e

theorem loadU16_of_agree_at {B c : ByteArray} {p q : Nat}
    (h : AgreeAt B c p) (hq : q + 2 ≤ c.size) :
    loadU16 B (p + q) = loadU16 c q :=
  loadU16_congr (fun i hi => by
    rw [show p + q + i = p + (q + i) by omega]
    exact h (q + i) (by omega))

theorem loadU32_of_agree_at {B c : ByteArray} {p q : Nat}
    (h : AgreeAt B c p) (hq : q + 4 ≤ c.size) :
    loadU32 B (p + q) = loadU32 c q :=
  loadU32_congr (fun i hi => by
    rw [show p + q + i = p + (q + i) by omega]
    exact h (q + i) (by omega))

theorem loadU64_of_agree_at {B c : ByteArray} {p q : Nat}
    (h : AgreeAt B c p) (hq : q + 8 ≤ c.size) :
    loadU64 B (p + q) = loadU64 c q :=
  loadU64_congr (fun i hi => by
    rw [show p + q + i = p + (q + i) by omega]
    exact h (q + i) (by omega))

/-- An extract of `B` over an agreed range is the extract of
the chunk. -/
theorem extract_eq_of_agree {B c : ByteArray} {p s e : Nat}
    (h : AgreeAt B c p) (he : e ≤ c.size) (hB : p + e ≤ B.size) :
    B.extract (p + s) (p + e) = c.extract s e := by
  apply ext_getElem!
  · rw [ByteArray.size_extract, ByteArray.size_extract]; omega
  · intro i hi
    have hnum : s + i < e := by
      have hi0 := hi
      rw [ByteArray.size_extract] at hi0; omega
    have hi' : i < (c.extract s e).size := by
      rw [ByteArray.size_extract]; omega
    rw [getElem!_extract _ _ _ _ hi, getElem!_extract _ _ _ _ hi',
      show p + s + i = p + (s + i) by omega]
    exact h (s + i) (by omega)

-- Reader one-steps, on a literal reader.

theorem Reader.u8_eq (B : ByteArray) (p : Nat) (h : p + 1 ≤ B.size) :
    Reader.u8 { bytes := B, pos := p } =
      some (B[p]!, { bytes := B, pos := p + 1 }) := by
  show ((if p + 1 > B.size then none
      else some (B[p]!, ({ bytes := B, pos := p + 1 } : Reader))) :
      Option (UInt8 × Reader)) = _
  rw [if_neg (by omega)]

theorem Reader.u16_eq (B : ByteArray) (p : Nat) (h : p + 2 ≤ B.size) :
    Reader.u16 { bytes := B, pos := p } =
      some (loadU16 B p, { bytes := B, pos := p + 2 }) := by
  show ((if p + 2 > B.size then none
      else some (loadU16 B p, ({ bytes := B, pos := p + 2 } : Reader))) :
      Option (UInt16 × Reader)) = _
  rw [if_neg (by omega)]

theorem Reader.u32_eq (B : ByteArray) (p : Nat) (h : p + 4 ≤ B.size) :
    Reader.u32 { bytes := B, pos := p } =
      some (loadU32 B p, { bytes := B, pos := p + 4 }) := by
  show ((if p + 4 > B.size then none
      else some (loadU32 B p, ({ bytes := B, pos := p + 4 } : Reader))) :
      Option (UInt32 × Reader)) = _
  rw [if_neg (by omega)]

theorem Reader.u64_eq (B : ByteArray) (p : Nat) (h : p + 8 ≤ B.size) :
    Reader.u64 { bytes := B, pos := p } =
      some (loadU64 B p, { bytes := B, pos := p + 8 }) := by
  show ((if p + 8 > B.size then none
      else some (loadU64 B p, ({ bytes := B, pos := p + 8 } : Reader))) :
      Option (UInt64 × Reader)) = _
  rw [if_neg (by omega)]

theorem Reader.take_eq (B : ByteArray) (p n : Nat) (h : p + n ≤ B.size) :
    Reader.take { bytes := B, pos := p } n =
      some (B.extract p (p + n), { bytes := B, pos := p + n }) := by
  show ((if p + n > B.size then none
      else some (B.extract p (p + n),
        ({ bytes := B, pos := p + n } : Reader))) :
      Option (ByteArray × Reader)) = _
  rw [if_neg (by omega)]

-- Chunk field readbacks.

theorem loadU64_attChunk_txId (e : AttEntry) :
    loadU64 (attChunk e) 0 = e.txId := by
  rw [attChunk, loadU64_append_left _ _ 0 (by rw [size_u64Chunk]; omega),
    loadU64_u64Chunk]

theorem getElem!_attChunk_status (e : AttEntry) :
    (attChunk e)[8]! = e.status.toByte := by
  rw [attChunk, getElem!_append_right _ _ 8 (by rw [size_u64Chunk]; omega)
      (by simp [ByteArray.size_append, size_singleton, size_u64Chunk]),
    show 8 - (u64Chunk e.txId).size = 0 by rw [size_u64Chunk],
    getElem!_append_left _ _ 0 (by rw [size_singleton]; omega),
    getElem!_singleton]

theorem loadU64_attChunk_first (e : AttEntry) :
    loadU64 (attChunk e) 9 = e.firstLsn := by
  rw [← loadU64_u64Chunk e.firstLsn]
  apply loadU64_congr (b₂ := u64Chunk e.firstLsn) (o₂ := 0)
  intro i hi
  have hs1 : (⟨#[e.status.toByte]⟩ : ByteArray).size = 1 := size_singleton _
  have hs0 : (u64Chunk e.txId).size = 8 := size_u64Chunk _
  have hsz : (⟨#[e.status.toByte]⟩ ++
      (u64Chunk e.firstLsn ++ u64Chunk e.lastLsn)).size = 17 := by
    simp [ByteArray.size_append, size_singleton, size_u64Chunk]
  have hsz2 : (u64Chunk e.firstLsn ++ u64Chunk e.lastLsn).size = 16 := by
    simp [ByteArray.size_append, size_u64Chunk]
  rw [Nat.zero_add, attChunk,
    getElem!_append_right _ _ _ (by omega) (by omega),
    show 9 + i - (u64Chunk e.txId).size = 1 + i by omega,
    getElem!_append_right _ _ _ (by omega) (by omega),
    show 1 + i - (⟨#[e.status.toByte]⟩ : ByteArray).size = i by omega,
    getElem!_append_left _ _ i (by rw [size_u64Chunk]; exact hi)]

theorem loadU64_attChunk_last (e : AttEntry) :
    loadU64 (attChunk e) 17 = e.lastLsn := by
  rw [← loadU64_u64Chunk e.lastLsn]
  apply loadU64_congr (b₂ := u64Chunk e.lastLsn) (o₂ := 0)
  intro i hi
  have hs1 : (⟨#[e.status.toByte]⟩ : ByteArray).size = 1 := size_singleton _
  have hs0 : (u64Chunk e.txId).size = 8 := size_u64Chunk _
  have hsF : (u64Chunk e.firstLsn).size = 8 := size_u64Chunk _
  have hsL : (u64Chunk e.lastLsn).size = 8 := size_u64Chunk _
  have hsz : (⟨#[e.status.toByte]⟩ ++
      (u64Chunk e.firstLsn ++ u64Chunk e.lastLsn)).size = 17 := by
    simp [ByteArray.size_append, size_singleton, size_u64Chunk]
  have hsz2 : (u64Chunk e.firstLsn ++ u64Chunk e.lastLsn).size = 16 := by
    simp [ByteArray.size_append, size_u64Chunk]
  rw [Nat.zero_add, attChunk,
    getElem!_append_right _ _ _ (by omega) (by omega),
    show 17 + i - (u64Chunk e.txId).size = 9 + i by omega,
    getElem!_append_right _ _ _ (by omega) (by omega),
    show 9 + i - (⟨#[e.status.toByte]⟩ : ByteArray).size = 8 + i by omega,
    getElem!_append_right _ _ _ (by omega) (by omega),
    show 8 + i - (u64Chunk e.firstLsn).size = i by omega]

theorem loadU64_dptChunk_pageId (e : DptEntry) :
    loadU64 (dptChunk e) 0 = e.pageId := by
  rw [dptChunk, loadU64_append_left _ _ 0 (by rw [size_u64Chunk]; omega),
    loadU64_u64Chunk]

theorem loadU64_dptChunk_recLsn (e : DptEntry) :
    loadU64 (dptChunk e) 8 = e.recLsn := by
  rw [← loadU64_u64Chunk e.recLsn]
  apply loadU64_congr (b₂ := u64Chunk e.recLsn) (o₂ := 0)
  intro i hi
  have hs : (u64Chunk e.pageId).size = 8 := size_u64Chunk _
  have hsR : (u64Chunk e.recLsn).size = 8 := size_u64Chunk _
  rw [Nat.zero_add, dptChunk,
    getElem!_append_right _ _ _ (by omega) (by omega),
    show 8 + i - (u64Chunk e.pageId).size = i by omega]

theorem loadU16_fsmChunk_free (e : FsmSnapshotEntry) :
    loadU16 (fsmChunk e) 0 = e.freeBytes := by
  rw [← loadU16_u16Chunk e.freeBytes]
  apply loadU16_congr (b₂ := u16Chunk e.freeBytes) (o₂ := 0)
  intro i hi
  rw [Nat.zero_add, fsmChunk,
    getElem!_append_left (u16Chunk e.freeBytes) _ i
      (by rw [size_u16Chunk]; exact hi)]

theorem loadU16_fsmChunk_garbage (e : FsmSnapshotEntry) :
    loadU16 (fsmChunk e) 2 = e.garbageBytes := by
  rw [← loadU16_u16Chunk e.garbageBytes]
  apply loadU16_congr (b₂ := u16Chunk e.garbageBytes) (o₂ := 0)
  intro i hi
  have hs : (u16Chunk e.freeBytes).size = 2 := size_u16Chunk _
  have hsz : (u16Chunk e.garbageBytes ++
      ((⟨#[e.kind]⟩ : ByteArray) ++ (⟨#[e.state]⟩ : ByteArray))).size = 4 := by
    simp [ByteArray.size_append, size_u16Chunk, size_singleton]
  rw [Nat.zero_add, fsmChunk,
    getElem!_append_right _ _ _ (by omega) (by omega),
    show 2 + i - (u16Chunk e.freeBytes).size = i by omega,
    getElem!_append_left (u16Chunk e.garbageBytes) _ i
      (by rw [size_u16Chunk]; exact hi)]

theorem getElem!_fsmChunk_kind (e : FsmSnapshotEntry) :
    (fsmChunk e)[4]! = e.kind := by
  have hs : (u16Chunk e.freeBytes).size = 2 := size_u16Chunk _
  have hs2 : (u16Chunk e.garbageBytes).size = 2 := size_u16Chunk _
  have hsz : (u16Chunk e.garbageBytes ++
      ((⟨#[e.kind]⟩ : ByteArray) ++ (⟨#[e.state]⟩ : ByteArray))).size = 4 := by
    simp [ByteArray.size_append, size_u16Chunk, size_singleton]
  have hsz2 : ((⟨#[e.kind]⟩ : ByteArray) ++ (⟨#[e.state]⟩ : ByteArray)).size = 2 := by
    simp [ByteArray.size_append, size_singleton]
  rw [fsmChunk, getElem!_append_right _ _ _ (by omega) (by omega),
    show 4 - (u16Chunk e.freeBytes).size = 2 by omega,
    getElem!_append_right _ _ _ (by omega) (by omega),
    show 2 - (u16Chunk e.garbageBytes).size = 0 by omega,
    getElem!_append_left _ _ 0 (by rw [size_singleton]; omega),
    getElem!_singleton]

theorem getElem!_fsmChunk_state (e : FsmSnapshotEntry) :
    (fsmChunk e)[5]! = e.state := by
  have hs : (u16Chunk e.freeBytes).size = 2 := size_u16Chunk _
  have hs2 : (u16Chunk e.garbageBytes).size = 2 := size_u16Chunk _
  have hs3 : (⟨#[e.kind]⟩ : ByteArray).size = 1 := size_singleton _
  have hs4 : (⟨#[e.state]⟩ : ByteArray).size = 1 := size_singleton _
  have hsz : (u16Chunk e.garbageBytes ++
      ((⟨#[e.kind]⟩ : ByteArray) ++ (⟨#[e.state]⟩ : ByteArray))).size = 4 := by
    simp [ByteArray.size_append, size_u16Chunk, size_singleton]
  have hsz2 : ((⟨#[e.kind]⟩ : ByteArray) ++ (⟨#[e.state]⟩ : ByteArray)).size = 2 := by
    simp [ByteArray.size_append, size_singleton]
  rw [fsmChunk, getElem!_append_right _ _ _ (by omega) (by omega),
    show 5 - (u16Chunk e.freeBytes).size = 3 by omega,
    getElem!_append_right _ _ _ (by omega) (by omega),
    show 3 - (u16Chunk e.garbageBytes).size = 1 by omega,
    getElem!_append_right _ _ _ (by omega) (by omega),
    show 1 - (⟨#[e.kind]⟩ : ByteArray).size = 0 by omega,
    getElem!_singleton]

theorem loadU16_spanChunk_offset (s : LogSpan) :
    loadU16 (spanChunk s) 0 = s.offset := by
  rw [← loadU16_u16Chunk s.offset]
  apply loadU16_congr (b₂ := u16Chunk s.offset) (o₂ := 0)
  intro i hi
  have hsX : (u16Chunk s.offset ++ u16Chunk s.before.size.toUInt16 ++
      u16Chunk s.after.size.toUInt16 ++ s.before).size =
      6 + s.before.size := by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
      size_u16Chunk, size_u16Chunk, size_u16Chunk]
  have hsABC : (u16Chunk s.offset ++ u16Chunk s.before.size.toUInt16 ++
      u16Chunk s.after.size.toUInt16).size = 6 := by
    rw [ByteArray.size_append, ByteArray.size_append, size_u16Chunk,
      size_u16Chunk, size_u16Chunk]
  have hsAB : (u16Chunk s.offset ++ u16Chunk s.before.size.toUInt16).size = 4 := by
    rw [ByteArray.size_append, size_u16Chunk, size_u16Chunk]
  rw [Nat.zero_add, spanChunk,
    getElem!_append_left _ _ i (by omega),
    getElem!_append_left _ _ i (by omega),
    getElem!_append_left _ _ i (by omega),
    getElem!_append_left _ _ i (by rw [size_u16Chunk]; exact hi)]

theorem loadU16_spanChunk_beforeLen (s : LogSpan) :
    loadU16 (spanChunk s) 2 = s.before.size.toUInt16 := by
  rw [← loadU16_u16Chunk s.before.size.toUInt16]
  apply loadU16_congr (b₂ := u16Chunk s.before.size.toUInt16) (o₂ := 0)
  intro i hi
  have hsX : (u16Chunk s.offset ++ u16Chunk s.before.size.toUInt16 ++
      u16Chunk s.after.size.toUInt16 ++ s.before).size =
      6 + s.before.size := by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
      size_u16Chunk, size_u16Chunk, size_u16Chunk]
  have hsABC : (u16Chunk s.offset ++ u16Chunk s.before.size.toUInt16 ++
      u16Chunk s.after.size.toUInt16).size = 6 := by
    rw [ByteArray.size_append, ByteArray.size_append, size_u16Chunk,
      size_u16Chunk, size_u16Chunk]
  have hsAB : (u16Chunk s.offset ++ u16Chunk s.before.size.toUInt16).size = 4 := by
    rw [ByteArray.size_append, size_u16Chunk, size_u16Chunk]
  have hsA : (u16Chunk s.offset).size = 2 := size_u16Chunk _
  have hsB : (u16Chunk s.before.size.toUInt16).size = 2 := size_u16Chunk _
  rw [Nat.zero_add, spanChunk,
    getElem!_append_left _ _ (2 + i) (by omega),
    getElem!_append_left _ _ (2 + i) (by omega),
    getElem!_append_left _ _ (2 + i) (by omega),
    getElem!_append_right _ _ _ (by omega) (by omega),
    show 2 + i - (u16Chunk s.offset).size = i by omega]

theorem loadU16_spanChunk_afterLen (s : LogSpan) :
    loadU16 (spanChunk s) 4 = s.after.size.toUInt16 := by
  rw [← loadU16_u16Chunk s.after.size.toUInt16]
  apply loadU16_congr (b₂ := u16Chunk s.after.size.toUInt16) (o₂ := 0)
  intro i hi
  have hsX : (u16Chunk s.offset ++ u16Chunk s.before.size.toUInt16 ++
      u16Chunk s.after.size.toUInt16 ++ s.before).size =
      6 + s.before.size := by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
      size_u16Chunk, size_u16Chunk, size_u16Chunk]
  have hsABC : (u16Chunk s.offset ++ u16Chunk s.before.size.toUInt16 ++
      u16Chunk s.after.size.toUInt16).size = 6 := by
    rw [ByteArray.size_append, ByteArray.size_append, size_u16Chunk,
      size_u16Chunk, size_u16Chunk]
  have hsAB : (u16Chunk s.offset ++ u16Chunk s.before.size.toUInt16).size = 4 := by
    rw [ByteArray.size_append, size_u16Chunk, size_u16Chunk]
  have hsC : (u16Chunk s.after.size.toUInt16).size = 2 := size_u16Chunk _
  rw [Nat.zero_add, spanChunk,
    getElem!_append_left _ _ (4 + i) (by omega),
    getElem!_append_left _ _ (4 + i) (by omega),
    getElem!_append_right _ _ _ (by omega) (by omega),
    show 4 + i - (u16Chunk s.offset ++ u16Chunk s.before.size.toUInt16).size
      = i by omega]

theorem agreeAt_spanChunk_before (s : LogSpan) :
    AgreeAt (spanChunk s) s.before 6 := by
  intro j hj
  have hsX : (u16Chunk s.offset ++ u16Chunk s.before.size.toUInt16 ++
      u16Chunk s.after.size.toUInt16 ++ s.before).size =
      6 + s.before.size := by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
      size_u16Chunk, size_u16Chunk, size_u16Chunk]
  have hsABC : (u16Chunk s.offset ++ u16Chunk s.before.size.toUInt16 ++
      u16Chunk s.after.size.toUInt16).size = 6 := by
    rw [ByteArray.size_append, ByteArray.size_append, size_u16Chunk,
      size_u16Chunk, size_u16Chunk]
  rw [spanChunk, getElem!_append_left _ _ (6 + j) (by omega),
    getElem!_append_right _ _ _ (by omega) (by omega),
    show 6 + j - (u16Chunk s.offset ++ u16Chunk s.before.size.toUInt16 ++
      u16Chunk s.after.size.toUInt16).size = j by omega]

theorem agreeAt_spanChunk_after (s : LogSpan) :
    AgreeAt (spanChunk s) s.after (6 + s.before.size) := by
  intro j hj
  have hsX : (u16Chunk s.offset ++ u16Chunk s.before.size.toUInt16 ++
      u16Chunk s.after.size.toUInt16 ++ s.before).size =
      6 + s.before.size := by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
      size_u16Chunk, size_u16Chunk, size_u16Chunk]
  rw [spanChunk, getElem!_append_right _ _ _ (by omega) (by omega),
    show 6 + s.before.size + j -
      (u16Chunk s.offset ++ u16Chunk s.before.size.toUInt16 ++
        u16Chunk s.after.size.toUInt16 ++ s.before).size = j by omega]

theorem extract_spanChunk_before (s : LogSpan) :
    (spanChunk s).extract 6 (6 + s.before.size) = s.before := by
  have h := extract_eq_of_agree (B := spanChunk s) (c := s.before)
    (p := 6) (s := 0) (e := s.before.size) (agreeAt_spanChunk_before s)
    (by omega) (by rw [size_spanChunk]; omega)
  rwa [Nat.add_zero, ByteArray.extract_zero_size] at h

theorem extract_spanChunk_after (s : LogSpan) :
    (spanChunk s).extract (6 + s.before.size)
      (6 + s.before.size + s.after.size) = s.after := by
  have h := extract_eq_of_agree (B := spanChunk s) (c := s.after)
    (p := 6 + s.before.size) (s := 0) (e := s.after.size)
    (agreeAt_spanChunk_after s) (by omega)
    (by rw [size_spanChunk]; omega)
  rwa [Nat.add_zero, ByteArray.extract_zero_size] at h

-- ------------------------------------------------------------------
-- Entry-list reader evaluations
-- ------------------------------------------------------------------

theorem bind_option {α β : Type} (a : Option α) (f : α → Option β) :
    (a >>= f) = Option.bind a f :=
  rfl

theorem push_append_toArray {α : Type} (acc : Array α) (x : α) (L : List α) :
    acc.push x ++ L.toArray = acc ++ (x :: L).toArray := by
  have e1 : (x :: L).toArray = [x].toArray ++ L.toArray := by
    show ([x] ++ L).toArray = [x].toArray ++ L.toArray
    rw [List.append_toArray]
  rw [e1, ← Array.append_assoc, ← Array.push_eq_append]

theorem toNat_toUInt16 (n : Nat) (h : n < 65536) : n.toUInt16.toNat = n :=
  UInt16.toNat_ofNat_of_lt' h

theorem toNat_toUInt32 (n : Nat) (h : n < 4294967296) :
    n.toUInt32.toNat = n :=
  UInt32.toNat_ofNat_of_lt' h

theorem size_chunks_att (L : List AttEntry) :
    (chunks attChunk L).size = 25 * L.length := by
  induction L with
  | nil => simp [chunks]
  | cons e L ih =>
    rw [chunks_cons, ByteArray.size_append, size_attChunk, ih,
      List.length_cons]
    omega

theorem size_chunks_dpt (L : List DptEntry) :
    (chunks dptChunk L).size = 16 * L.length := by
  induction L with
  | nil => simp [chunks]
  | cons e L ih =>
    rw [chunks_cons, ByteArray.size_append, size_dptChunk, ih,
      List.length_cons]
    omega

theorem size_chunks_fsm (L : List FsmSnapshotEntry) :
    (chunks fsmChunk L).size = 6 * L.length := by
  induction L with
  | nil => simp [chunks]
  | cons e L ih =>
    rw [chunks_cons, ByteArray.size_append, size_fsmChunk, ih,
      List.length_cons]
    omega

theorem readAttEntries_eval (B : ByteArray) : ∀ (p : Nat) (L : List AttEntry),
    AgreeAt B (chunks attChunk L) p →
    p + (chunks attChunk L).size ≤ B.size →
    ∀ (acc : Array AttEntry),
    readAttEntries { bytes := B, pos := p } acc L.length =
      some (acc ++ L.toArray,
        { bytes := B, pos := p + (chunks attChunk L).size }) := by
  intro p L
  induction L generalizing p with
  | nil => intro _ _ acc; simp [chunks, readAttEntries]
  | cons e L ih =>
    intro hagree hsize acc
    obtain ⟨txId, status, firstLsn, lastLsn⟩ := e
    have hszc : (chunks attChunk (⟨txId, status, firstLsn, lastLsn⟩ :: L)).size
        = 25 + (chunks attChunk L).size := by
      rw [chunks_cons, ByteArray.size_append, size_attChunk]
    rw [chunks_cons] at hagree
    have hagree_e : AgreeAt B (attChunk ⟨txId, status, firstLsn, lastLsn⟩) p :=
      agreeAt_head hagree
    have hagree_L : AgreeAt B (chunks attChunk L) (p + 25) := by
      have h := agreeAt_tail hagree
      rwa [size_attChunk] at h
    have hsize_L : p + 25 + (chunks attChunk L).size ≤ B.size := by omega
    have h1 : loadU64 B p = txId := by
      have h := loadU64_of_agree_at hagree_e (q := 0)
        (by rw [size_attChunk]; omega)
      rwa [Nat.add_zero, loadU64_attChunk_txId] at h
    have h2 : B[p + 8]! = status.toByte := by
      have h := hagree_e 8 (by rw [size_attChunk]; omega)
      rwa [getElem!_attChunk_status] at h
    have h3 : loadU64 B ((p + 8) + 1) = firstLsn := by
      have h := loadU64_of_agree_at hagree_e (q := 9)
        (by rw [size_attChunk]; omega)
      rw [loadU64_attChunk_first] at h
      show loadU64 B (p + 9) = firstLsn
      exact h
    have h4 : loadU64 B (((p + 8) + 1) + 8) = lastLsn := by
      have h := loadU64_of_agree_at hagree_e (q := 17)
        (by rw [size_attChunk]; omega)
      rw [loadU64_attChunk_last] at h
      show loadU64 B (p + 17) = lastLsn
      exact h
    have hlen : (⟨txId, status, firstLsn, lastLsn⟩ :: L).length
        = L.length + 1 := rfl
    rw [hlen, hszc]
    simp only [readAttEntries]
    rw [bind_option, Reader.u64_eq B p (by omega)]
    simp only [Option.bind_some]
    rw [h1, bind_option, Reader.u8_eq B (p + 8) (by omega)]
    simp only [Option.bind_some]
    rw [h2, bind_option, attStatus_ofByte?_toByte]
    simp only [Option.bind_some]
    rw [bind_option, Reader.u64_eq B ((p + 8) + 1) (by omega)]
    simp only [Option.bind_some]
    rw [h3, bind_option, Reader.u64_eq B (((p + 8) + 1) + 8) (by omega)]
    simp only [Option.bind_some]
    rw [h4, show (((p + 8) + 1) + 8) + 8 = p + 25 by omega,
      ih (p + 25) hagree_L hsize_L (acc.push ⟨txId, status, firstLsn, lastLsn⟩),
      push_append_toArray, Nat.add_assoc]

theorem readDptEntries_eval (B : ByteArray) : ∀ (p : Nat) (L : List DptEntry),
    AgreeAt B (chunks dptChunk L) p →
    p + (chunks dptChunk L).size ≤ B.size →
    ∀ (acc : Array DptEntry),
    readDptEntries { bytes := B, pos := p } acc L.length =
      some (acc ++ L.toArray,
        { bytes := B, pos := p + (chunks dptChunk L).size }) := by
  intro p L
  induction L generalizing p with
  | nil => intro _ _ acc; simp [chunks, readDptEntries]
  | cons e L ih =>
    intro hagree hsize acc
    obtain ⟨pageId, recLsn⟩ := e
    have hszc : (chunks dptChunk (⟨pageId, recLsn⟩ :: L)).size
        = 16 + (chunks dptChunk L).size := by
      rw [chunks_cons, ByteArray.size_append, size_dptChunk]
    rw [chunks_cons] at hagree
    have hagree_e : AgreeAt B (dptChunk ⟨pageId, recLsn⟩) p :=
      agreeAt_head hagree
    have hagree_L : AgreeAt B (chunks dptChunk L) (p + 16) := by
      have h := agreeAt_tail hagree
      rwa [size_dptChunk] at h
    have hsize_L : p + 16 + (chunks dptChunk L).size ≤ B.size := by omega
    have h1 : loadU64 B p = pageId := by
      have h := loadU64_of_agree_at hagree_e (q := 0)
        (by rw [size_dptChunk]; omega)
      rwa [Nat.add_zero, loadU64_dptChunk_pageId] at h
    have h2 : loadU64 B (p + 8) = recLsn := by
      have h := loadU64_of_agree_at hagree_e (q := 8)
        (by rw [size_dptChunk]; omega)
      rwa [loadU64_dptChunk_recLsn] at h
    have hlen : (⟨pageId, recLsn⟩ :: L).length = L.length + 1 := rfl
    rw [hlen, hszc]
    simp only [readDptEntries]
    rw [bind_option, Reader.u64_eq B p (by omega)]
    simp only [Option.bind_some]
    rw [h1, bind_option, Reader.u64_eq B (p + 8) (by omega)]
    simp only [Option.bind_some]
    rw [h2, show (p + 8) + 8 = p + 16 by omega,
      ih (p + 16) hagree_L hsize_L (acc.push ⟨pageId, recLsn⟩),
      push_append_toArray, Nat.add_assoc]

theorem readFsmEntries_eval (B : ByteArray) :
    ∀ (p : Nat) (L : List FsmSnapshotEntry),
    AgreeAt B (chunks fsmChunk L) p →
    p + (chunks fsmChunk L).size ≤ B.size →
    ∀ (acc : Array FsmSnapshotEntry),
    readFsmEntries { bytes := B, pos := p } acc L.length =
      some (acc ++ L.toArray,
        { bytes := B, pos := p + (chunks fsmChunk L).size }) := by
  intro p L
  induction L generalizing p with
  | nil => intro _ _ acc; simp [chunks, readFsmEntries]
  | cons e L ih =>
    intro hagree hsize acc
    obtain ⟨freeBytes, garbageBytes, kind, state⟩ := e
    have hszc : (chunks fsmChunk (⟨freeBytes, garbageBytes, kind, state⟩ :: L)).size
        = 6 + (chunks fsmChunk L).size := by
      rw [chunks_cons, ByteArray.size_append, size_fsmChunk]
    rw [chunks_cons] at hagree
    have hagree_e : AgreeAt B (fsmChunk ⟨freeBytes, garbageBytes, kind, state⟩) p :=
      agreeAt_head hagree
    have hagree_L : AgreeAt B (chunks fsmChunk L) (p + 6) := by
      have h := agreeAt_tail hagree
      rwa [size_fsmChunk] at h
    have hsize_L : p + 6 + (chunks fsmChunk L).size ≤ B.size := by omega
    have h1 : loadU16 B p = freeBytes := by
      have h := loadU16_of_agree_at hagree_e (q := 0)
        (by rw [size_fsmChunk]; omega)
      rwa [Nat.add_zero, loadU16_fsmChunk_free] at h
    have h2 : loadU16 B (p + 2) = garbageBytes := by
      have h := loadU16_of_agree_at hagree_e (q := 2)
        (by rw [size_fsmChunk]; omega)
      rwa [loadU16_fsmChunk_garbage] at h
    have h3 : B[(p + 2) + 2]! = kind := by
      have h := hagree_e 4 (by rw [size_fsmChunk]; omega)
      rw [getElem!_fsmChunk_kind] at h
      show B[p + 4]! = kind
      exact h
    have h4 : B[((p + 2) + 2) + 1]! = state := by
      have h := hagree_e 5 (by rw [size_fsmChunk]; omega)
      rw [getElem!_fsmChunk_state] at h
      show B[p + 5]! = state
      exact h
    have hlen : (⟨freeBytes, garbageBytes, kind, state⟩ :: L).length
        = L.length + 1 := rfl
    rw [hlen, hszc]
    simp only [readFsmEntries]
    rw [bind_option, Reader.u16_eq B p (by omega)]
    simp only [Option.bind_some]
    rw [h1, bind_option, Reader.u16_eq B (p + 2) (by omega)]
    simp only [Option.bind_some]
    rw [h2, bind_option, Reader.u8_eq B ((p + 2) + 2) (by omega)]
    simp only [Option.bind_some]
    rw [h3, bind_option, Reader.u8_eq B (((p + 2) + 2) + 1) (by omega)]
    simp only [Option.bind_some]
    rw [h4, show (((p + 2) + 2) + 1) + 1 = p + 6 by omega,
      ih (p + 6) hagree_L hsize_L
        (acc.push ⟨freeBytes, garbageBytes, kind, state⟩),
      push_append_toArray, Nat.add_assoc]

theorem agreeAt_trans {B c d : ByteArray} {p q : Nat}
    (h1 : AgreeAt B c p) (h2 : AgreeAt c d q) (hq : q + d.size ≤ c.size) :
    AgreeAt B d (p + q) :=
  fun j hj => by
    have e1 := h1 (q + j) (by omega)
    have e2 := h2 j hj
    rw [show p + (q + j) = p + q + j by omega] at e1
    exact e1.trans e2

-- ------------------------------------------------------------------
-- Span-list reader evaluation
-- ------------------------------------------------------------------

theorem readSpans_loop_eval (B : ByteArray) :
    ∀ (p be : Nat) (L : List LogSpan),
    AgreeAt B (chunks spanChunk L) p →
    p + (chunks spanChunk L).size ≤ B.size →
    LogRecord.SpansValidFrom be L →
    (∀ s ∈ L, s.before.size < 65536 ∧ s.after.size < 65536) →
    ∀ (acc : Array LogSpan),
    readSpans.loop { bytes := B, pos := p } be acc L.length =
      some (acc ++ L.toArray,
        { bytes := B, pos := p + (chunks spanChunk L).size }) := by
  intro p be L
  induction L generalizing p be with
  | nil => intro _ _ _ _ acc; simp [chunks, readSpans.loop]
  | cons s L ih =>
    intro hagree hsize hvalid hbounds acc
    obtain ⟨offset, before, after⟩ := s
    rw [LogRecord.spansValidFrom_cons] at hvalid
    obtain ⟨hv1, hv2, hv3⟩ := hvalid
    have hv1' : be ≤ offset.toNat := hv1
    have hv2' : offset.toNat + before.size ≤ 4096 := hv2
    have hszc : (chunks spanChunk (⟨offset, before, after⟩ :: L)).size
        = (6 + before.size + after.size) + (chunks spanChunk L).size := by
      rw [chunks_cons, ByteArray.size_append, size_spanChunk]
    rw [chunks_cons] at hagree
    have hagree_e : AgreeAt B (spanChunk ⟨offset, before, after⟩) p :=
      agreeAt_head hagree
    have hagree_L : AgreeAt B (chunks spanChunk L)
        (p + (6 + before.size + after.size)) := by
      have h := agreeAt_tail hagree
      rwa [size_spanChunk] at h
    have hsize_L : p + (6 + before.size + after.size) +
        (chunks spanChunk L).size ≤ B.size := by omega
    have hb_e : before.size < 65536 ∧ after.size < 65536 :=
      hbounds ⟨offset, before, after⟩ (by simp)
    have hb_L : ∀ s ∈ L, s.before.size < 65536 ∧ s.after.size < 65536 :=
      fun s hs => hbounds s (by simp [hs])
    have h1 : loadU16 B p = offset := by
      have h := loadU16_of_agree_at hagree_e (q := 0)
        (by rw [size_spanChunk]; omega)
      rwa [Nat.add_zero, loadU16_spanChunk_offset] at h
    have h2 : loadU16 B (p + 2) = before.size.toUInt16 := by
      have h := loadU16_of_agree_at hagree_e (q := 2)
        (by rw [size_spanChunk]; omega)
      rwa [loadU16_spanChunk_beforeLen] at h
    have h3 : loadU16 B ((p + 2) + 2) = after.size.toUInt16 := by
      have h := loadU16_of_agree_at hagree_e (q := 4)
        (by rw [size_spanChunk]; omega)
      rw [loadU16_spanChunk_afterLen] at h
      show loadU16 B (p + 4) = after.size.toUInt16
      exact h
    have h4 : B.extract (((p + 2) + 2) + 2)
        ((((p + 2) + 2) + 2) + before.size) = before := by
      have hagree_b : AgreeAt B before (p + 6) :=
        agreeAt_trans hagree_e (agreeAt_spanChunk_before ⟨offset, before, after⟩)
          (by rw [size_spanChunk]
              show 6 + before.size ≤ 6 + before.size + after.size
              omega)
      have h := extract_eq_of_agree hagree_b (s := 0) (e := before.size)
        (by omega) (by omega)
      rw [ByteArray.extract_zero_size,
        show (p + 6) + 0 = ((p + 2) + 2) + 2 by omega,
        show (p + 6) + before.size = (((p + 2) + 2) + 2) + before.size
          by omega] at h
      exact h
    have h5 : B.extract ((((p + 2) + 2) + 2) + before.size)
        (((((p + 2) + 2) + 2) + before.size) + after.size) = after := by
      have hagree_a : AgreeAt B after (p + (6 + before.size)) :=
        agreeAt_trans hagree_e (agreeAt_spanChunk_after ⟨offset, before, after⟩)
          (by rw [size_spanChunk]
              show (6 + before.size) + after.size ≤
                6 + before.size + after.size
              omega)
      have h := extract_eq_of_agree hagree_a (s := 0) (e := after.size)
        (by omega) (by omega)
      rw [ByteArray.extract_zero_size,
        show (p + (6 + before.size)) + 0 =
          (((p + 2) + 2) + 2) + before.size by omega,
        show (p + (6 + before.size)) + after.size =
          ((((p + 2) + 2) + 2) + before.size) + after.size by omega] at h
      exact h
    have hlen : (⟨offset, before, after⟩ :: L).length = L.length + 1 := rfl
    rw [hlen, hszc]
    simp only [readSpans.loop]
    rw [bind_option, Reader.u16_eq B p (by omega)]
    simp only [Option.bind_some]
    rw [h1, bind_option, Reader.u16_eq B (p + 2) (by omega)]
    simp only [Option.bind_some]
    rw [h2, bind_option, Reader.u16_eq B ((p + 2) + 2) (by omega)]
    simp only [Option.bind_some]
    rw [h3, toNat_toUInt16 _ hb_e.1, toNat_toUInt16 _ hb_e.2,
      if_neg (show ¬ offset.toNat < be by omega),
      if_neg (show ¬ offset.toNat + before.size > kPageSize by
        have hk : kPageSize = 4096 := rfl
        omega),
      bind_option,
      Reader.take_eq B (((p + 2) + 2) + 2) before.size (by omega)]
    simp only [Option.bind_some]
    rw [h4, bind_option,
      Reader.take_eq B ((((p + 2) + 2) + 2) + before.size) after.size
        (by omega)]
    simp only [Option.bind_some]
    rw [h5,
      show ((((p + 2) + 2) + 2) + before.size) + after.size =
        p + (6 + before.size + after.size) by omega,
      ih (p + (6 + before.size + after.size)) (offset.toNat + before.size)
        hagree_L hsize_L hv3 hb_L (acc.push ⟨offset, before, after⟩),
      push_append_toArray, Nat.add_assoc]

theorem readSpans_eval (B : ByteArray) (p : Nat) (pid : PageId)
    (L : List LogSpan)
    (hagree : AgreeAt B
      (u64Chunk pid ++ (u16Chunk L.length.toUInt16 ++ chunks spanChunk L)) p)
    (hsize : p + (u64Chunk pid ++
      (u16Chunk L.length.toUInt16 ++ chunks spanChunk L)).size ≤ B.size)
    (hvalid : LogRecord.SpansValidFrom 0 L)
    (hbounds : ∀ s ∈ L, s.before.size < 65536 ∧ s.after.size < 65536)
    (hlen : L.length < 65536) :
    readSpans { bytes := B, pos := p } =
      some (pid, L.toArray,
        { bytes := B, pos := p + 10 + (chunks spanChunk L).size }) := by
  have hsz : (u64Chunk pid ++
      (u16Chunk L.length.toUInt16 ++ chunks spanChunk L)).size
      = 10 + (chunks spanChunk L).size := by
    rw [ByteArray.size_append, ByteArray.size_append, size_u64Chunk,
      size_u16Chunk]
    omega
  have hagree_pid : AgreeAt B (u64Chunk pid) p := agreeAt_head hagree
  have hagree_rest : AgreeAt B
      (u16Chunk L.length.toUInt16 ++ chunks spanChunk L) (p + 8) := by
    have h := agreeAt_tail hagree
    rwa [size_u64Chunk] at h
  have hagree_cnt : AgreeAt B (u16Chunk L.length.toUInt16) (p + 8) :=
    agreeAt_head hagree_rest
  have hagree_spans : AgreeAt B (chunks spanChunk L) (p + 8 + 2) := by
    have h := agreeAt_tail hagree_rest
    rwa [size_u16Chunk] at h
  have hsize_spans : p + 8 + 2 + (chunks spanChunk L).size ≤ B.size := by omega
  have h1 : loadU64 B p = pid := by
    have h := loadU64_of_agree_at hagree_pid (q := 0)
      (by rw [size_u64Chunk]; omega)
    rwa [Nat.add_zero, loadU64_u64Chunk] at h
  have h2 : loadU16 B (p + 8) = L.length.toUInt16 := by
    have h := loadU16_of_agree_at hagree_cnt (q := 0)
      (by rw [size_u16Chunk]; omega)
    rwa [Nat.add_zero, loadU16_u16Chunk] at h
  unfold readSpans
  rw [bind_option, Reader.u64_eq B p (by omega)]
  simp only [Option.bind_some]
  rw [h1, bind_option, Reader.u16_eq B (p + 8) (by omega)]
  simp only [Option.bind_some]
  rw [h2, toNat_toUInt16 _ hlen,
    readSpans_loop_eval B (p + 8 + 2) 0 L hagree_spans hsize_spans hvalid
      hbounds #[],
    show (p + 8 + 2) + (chunks spanChunk L).size =
      p + 10 + (chunks spanChunk L).size by omega]
  simp

-- ------------------------------------------------------------------
-- Record assembly: the decoder's base record and extensionality
-- ------------------------------------------------------------------

/-- The base record `decodeRecord?` builds from the header: type,
transaction id and previous LSN from the stream, every body field
at its default. -/
def hdrBase (r : LogRecord) : LogRecord :=
  { type := r.type, txId := r.txId, prevLsn := r.prevLsn }

theorem logRecord_ext {a b : LogRecord}
    (h1 : a.type = b.type) (h2 : a.txId = b.txId)
    (h3 : a.prevLsn = b.prevLsn) (h4 : a.pageId = b.pageId)
    (h5 : a.spans = b.spans) (h6 : a.undoNextLsn = b.undoNextLsn)
    (h7 : a.pageImage = b.pageImage)
    (h8 : a.beginCheckpointLsn = b.beginCheckpointLsn)
    (h9 : a.redoStartLsn = b.redoStartLsn)
    (h10 : a.rootPageId = b.rootPageId) (h11 : a.pageCount = b.pageCount)
    (h12 : a.att = b.att) (h13 : a.dpt = b.dpt)
    (h14 : a.chunkIndex = b.chunkIndex) (h15 : a.chunkCount = b.chunkCount)
    (h16 : a.finalChunk = b.finalChunk)
    (h17 : a.fsmFirstPageId = b.fsmFirstPageId)
    (h18 : a.fsmEntries = b.fsmEntries) : a = b := by
  cases a; cases b
  simp only [LogRecord.mk.injEq]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18⟩

/-- Discharge the field goals of `logRecord_ext` for a record
rebuilt from `hdrBase r` with some fields overwritten by their
decoded values: overwritten and header fields close by `rfl`;
every other field is at its well-formedness default. The
arguments are the well-formedness components for pageId, spans,
undoNextLsn, pageImage, the end-checkpoint fields and the FSM
fields, and the record-type equation. -/
macro "close_record_fields" a:ident b:ident c:ident d:ident e:ident
    f:ident g:ident : tactic => `(tactic|
  all_goals
    first
      | rfl
      | exact (Eq.symm $g)
      | exact ($a ⟨(fun hh => absurd (Eq.trans ($g).symm hh) (by decide)),
          (fun hh => absurd (Eq.trans ($g).symm hh) (by decide)),
          (fun hh => absurd (Eq.trans ($g).symm hh) (by decide)),
          (fun hh => absurd (Eq.trans ($g).symm hh) (by decide))⟩).symm
      | exact ($b ⟨(fun hh => absurd (Eq.trans ($g).symm hh) (by decide)),
          (fun hh => absurd (Eq.trans ($g).symm hh) (by decide))⟩).symm
      | exact ($c (fun hh => absurd (Eq.trans ($g).symm hh) (by decide))).symm
      | exact ($d ⟨(fun hh => absurd (Eq.trans ($g).symm hh) (by decide)),
          (fun hh => absurd (Eq.trans ($g).symm hh) (by decide))⟩).symm
      | exact (($e (fun hh => absurd (Eq.trans ($g).symm hh)
          (by decide))).1).symm
      | exact (($e (fun hh => absurd (Eq.trans ($g).symm hh)
          (by decide))).2.1).symm
      | exact (($e (fun hh => absurd (Eq.trans ($g).symm hh)
          (by decide))).2.2.1).symm
      | exact (($e (fun hh => absurd (Eq.trans ($g).symm hh)
          (by decide))).2.2.2.1).symm
      | exact (($e (fun hh => absurd (Eq.trans ($g).symm hh)
          (by decide))).2.2.2.2.1).symm
      | exact (($e (fun hh => absurd (Eq.trans ($g).symm hh)
          (by decide))).2.2.2.2.2).symm
      | exact (($f (fun hh => absurd (Eq.trans ($g).symm hh)
          (by decide))).1).symm
      | exact (($f (fun hh => absurd (Eq.trans ($g).symm hh)
          (by decide))).2.1).symm
      | exact (($f (fun hh => absurd (Eq.trans ($g).symm hh)
          (by decide))).2.2.1).symm
      | exact (($f (fun hh => absurd (Eq.trans ($g).symm hh)
          (by decide))).2.2.2.1).symm
      | exact (($f (fun hh => absurd (Eq.trans ($g).symm hh)
          (by decide))).2.2.2.2).symm)

-- ------------------------------------------------------------------
-- Body evaluation, per record kind
-- ------------------------------------------------------------------

theorem decodeBody_endCheckpoint (r : LogRecord) (hr : LogRecord.WellFormed r)
    (ht : r.type = .endCheckpoint) :
    decodeBody .endCheckpoint (hdrBase r) { bytes := bodyChunk r, pos := 0 } =
      some (r, { bytes := bodyChunk r, pos := (bodyChunk r).size }) := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ := hr
  have hchunk : bodyChunk r =
      u64Chunk r.beginCheckpointLsn ++ (u64Chunk r.redoStartLsn ++
        (u64Chunk r.rootPageId ++ (u64Chunk r.pageCount ++
          (u32Chunk r.att.size.toUInt32 ++ (chunks attChunk r.att.toList ++
            (u32Chunk r.dpt.size.toUInt32 ++
              chunks dptChunk r.dpt.toList)))))) := by
    simp [bodyChunk, ht]
  have hlenAtt : r.att.toList.length = r.att.size := Array.length_toList
  have hlenDpt : r.dpt.toList.length = r.dpt.size := Array.length_toList
  have hszAtt : (chunks attChunk r.att.toList).size = 25 * r.att.size :=
    size_chunks_att _
  have hszDpt : (chunks dptChunk r.dpt.toList).size = 16 * r.dpt.size :=
    size_chunks_dpt _
  have hsize : (bodyChunk r).size =
      40 + 25 * r.att.size + 16 * r.dpt.size := by
    rw [hchunk]
    simp only [ByteArray.size_append, size_u64Chunk, size_u32Chunk,
      size_chunks_att, size_chunks_dpt]
    omega
  have hagree0 : AgreeAt (bodyChunk r) (u64Chunk r.beginCheckpointLsn ++
      (u64Chunk r.redoStartLsn ++ (u64Chunk r.rootPageId ++
        (u64Chunk r.pageCount ++ (u32Chunk r.att.size.toUInt32 ++
          (chunks attChunk r.att.toList ++ (u32Chunk r.dpt.size.toUInt32 ++
            chunks dptChunk r.dpt.toList))))))) 0 := by
    rw [hchunk]; exact agreeAt_self _
  have hagree1 : AgreeAt (bodyChunk r) (u64Chunk r.redoStartLsn ++
      (u64Chunk r.rootPageId ++ (u64Chunk r.pageCount ++
        (u32Chunk r.att.size.toUInt32 ++ (chunks attChunk r.att.toList ++
          (u32Chunk r.dpt.size.toUInt32 ++
            chunks dptChunk r.dpt.toList)))))) 8 := by
    have h := agreeAt_tail hagree0
    rwa [size_u64Chunk] at h
  have hagree2 : AgreeAt (bodyChunk r) (u64Chunk r.rootPageId ++
      (u64Chunk r.pageCount ++ (u32Chunk r.att.size.toUInt32 ++
        (chunks attChunk r.att.toList ++ (u32Chunk r.dpt.size.toUInt32 ++
          chunks dptChunk r.dpt.toList))))) 16 := by
    have h := agreeAt_tail hagree1
    rwa [size_u64Chunk] at h
  have hagree3 : AgreeAt (bodyChunk r) (u64Chunk r.pageCount ++
      (u32Chunk r.att.size.toUInt32 ++ (chunks attChunk r.att.toList ++
        (u32Chunk r.dpt.size.toUInt32 ++
          chunks dptChunk r.dpt.toList)))) 24 := by
    have h := agreeAt_tail hagree2
    rwa [size_u64Chunk] at h
  have hagree4 : AgreeAt (bodyChunk r) (u32Chunk r.att.size.toUInt32 ++
      (chunks attChunk r.att.toList ++ (u32Chunk r.dpt.size.toUInt32 ++
        chunks dptChunk r.dpt.toList))) 32 := by
    have h := agreeAt_tail hagree3
    rwa [size_u64Chunk] at h
  have hagree5 : AgreeAt (bodyChunk r) (chunks attChunk r.att.toList ++
      (u32Chunk r.dpt.size.toUInt32 ++ chunks dptChunk r.dpt.toList)) 36 := by
    have h := agreeAt_tail hagree4
    rwa [size_u32Chunk] at h
  have hagree6 : AgreeAt (bodyChunk r) (u32Chunk r.dpt.size.toUInt32 ++
      chunks dptChunk r.dpt.toList)
      (36 + (chunks attChunk r.att.toList).size) := agreeAt_tail hagree5
  have hagreeAtt : AgreeAt (bodyChunk r) (chunks attChunk r.att.toList) 36 :=
    agreeAt_head hagree5
  have hagreeDpt : AgreeAt (bodyChunk r) (chunks dptChunk r.dpt.toList)
      ((36 + (chunks attChunk r.att.toList).size) + 4) := by
    have h := agreeAt_tail hagree6
    rwa [size_u32Chunk] at h
  have h_bcl : loadU64 (bodyChunk r) 0 = r.beginCheckpointLsn := by
    have h := loadU64_of_agree_at (agreeAt_head hagree0) (q := 0)
      (by rw [size_u64Chunk]; omega)
    rwa [Nat.add_zero, loadU64_u64Chunk] at h
  have h_rsl : loadU64 (bodyChunk r) (0 + 8) = r.redoStartLsn := by
    have h := loadU64_of_agree_at (agreeAt_head hagree1) (q := 0)
      (by rw [size_u64Chunk]; omega)
    rwa [Nat.add_zero, loadU64_u64Chunk] at h
  have h_root : loadU64 (bodyChunk r) ((0 + 8) + 8) = r.rootPageId := by
    have h := loadU64_of_agree_at (agreeAt_head hagree2) (q := 0)
      (by rw [size_u64Chunk]; omega)
    rwa [Nat.add_zero, loadU64_u64Chunk] at h
  have h_pc : loadU64 (bodyChunk r) (((0 + 8) + 8) + 8) = r.pageCount := by
    have h := loadU64_of_agree_at (agreeAt_head hagree3) (q := 0)
      (by rw [size_u64Chunk]; omega)
    rwa [Nat.add_zero, loadU64_u64Chunk] at h
  have h_attC : loadU32 (bodyChunk r) ((((0 + 8) + 8) + 8) + 8) =
      r.att.size.toUInt32 := by
    have h := loadU32_of_agree_at (agreeAt_head hagree4) (q := 0)
      (by rw [size_u32Chunk]; omega)
    rwa [Nat.add_zero, loadU32_u32Chunk] at h
  have h_dptC : loadU32 (bodyChunk r)
      (((((0 + 8) + 8) + 8) + 8) + 4 + (chunks attChunk r.att.toList).size) =
      r.dpt.size.toUInt32 := by
    have h := loadU32_of_agree_at (agreeAt_head hagree6) (q := 0)
      (by rw [size_u32Chunk]; omega)
    rwa [Nat.add_zero, loadU32_u32Chunk] at h
  have hif1 : ¬ (r.att.size > Reader.remaining
      { bytes := bodyChunk r, pos := ((((0 + 8) + 8) + 8) + 8) + 4 } / 25) := by
    show ¬ (r.att.size >
      ((bodyChunk r).size - (((((0 + 8) + 8) + 8) + 8) + 4)) / 25)
    omega
  have hif2 : ¬ (r.dpt.size > Reader.remaining
      { bytes := bodyChunk r,
        pos := (((((0 + 8) + 8) + 8) + 8) + 4 +
          (chunks attChunk r.att.toList).size) + 4 } / 16) := by
    show ¬ (r.dpt.size > ((bodyChunk r).size -
      ((((((0 + 8) + 8) + 8) + 8) + 4 +
        (chunks attChunk r.att.toList).size) + 4)) / 16)
    omega
  have hsizeAtt : ((((0 + 8) + 8) + 8) + 8) + 4 +
      (chunks attChunk r.att.toList).size ≤ (bodyChunk r).size := by omega
  have hsizeDpt : (((((0 + 8) + 8) + 8) + 8) + 4 +
        (chunks attChunk r.att.toList).size) + 4 +
      (chunks dptChunk r.dpt.toList).size ≤ (bodyChunk r).size := by omega
  have hsizeFin : (bodyChunk r).size =
      (((((0 + 8) + 8) + 8) + 8) + 4 +
          (chunks attChunk r.att.toList).size) + 4 +
        (chunks dptChunk r.dpt.toList).size := by
    rw [hchunk]
    simp only [ByteArray.size_append, size_u64Chunk, size_u32Chunk,
      size_chunks_att, size_chunks_dpt]
    omega
  simp only [decodeBody]
  unfold decodeEndCheckpoint
  rw [bind_option, Reader.u64_eq _ 0 (by omega)]
  simp only [Option.bind_some]
  rw [h_bcl, bind_option, Reader.u64_eq _ (0 + 8) (by omega)]
  simp only [Option.bind_some]
  rw [h_rsl, bind_option, Reader.u64_eq _ ((0 + 8) + 8) (by omega)]
  simp only [Option.bind_some]
  rw [h_root, bind_option, Reader.u64_eq _ (((0 + 8) + 8) + 8) (by omega)]
  simp only [Option.bind_some]
  rw [h_pc, bind_option,
    Reader.u32_eq _ ((((0 + 8) + 8) + 8) + 8) (by omega)]
  simp only [Option.bind_some]
  rw [h_attC, toNat_toUInt32 _ (w8 ht).1, if_neg hif1, ← hlenAtt,
    readAttEntries_eval _ _ _ hagreeAtt hsizeAtt #[]]
  simp only [bind_option, Option.bind_some]
  rw [Reader.u32_eq _ (((((0 + 8) + 8) + 8) + 8) + 4 +
      (chunks attChunk r.att.toList).size) (by omega)]
  simp only [Option.bind_some]
  rw [h_dptC, toNat_toUInt32 _ (w8 ht).2, if_neg hif2, ← hlenDpt,
    readDptEntries_eval _ _ _ hagreeDpt hsizeDpt #[]]
  simp only [bind_option, Option.bind_some]
  have happAtt : #[] ++ r.att.toList.toArray = r.att := by simp
  have happDpt : #[] ++ r.dpt.toList.toArray = r.dpt := by simp
  rw [happAtt, happDpt, hsizeFin]
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq]
  refine ⟨?_, by first | exact trivial | rfl⟩
  apply logRecord_ext
  close_record_fields w2 w3 w4 w5 w7 w9 ht

theorem decodeBody_fsmSnapshot (r : LogRecord) (hr : LogRecord.WellFormed r)
    (ht : r.type = .fsmSnapshot) :
    decodeBody .fsmSnapshot (hdrBase r) { bytes := bodyChunk r, pos := 0 } =
      some (r, { bytes := bodyChunk r, pos := (bodyChunk r).size }) := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ := hr
  have hchunk : bodyChunk r =
      u32Chunk r.chunkIndex ++ (u32Chunk r.chunkCount ++
        (⟨#[if r.finalChunk then 1 else 0]⟩ ++ (u64Chunk r.fsmFirstPageId ++
          (u32Chunk r.fsmEntries.size.toUInt32 ++
            chunks fsmChunk r.fsmEntries.toList)))) := by
    simp [bodyChunk, ht]
  have hlenFsm : r.fsmEntries.toList.length = r.fsmEntries.size :=
    Array.length_toList
  have hszFsm : (chunks fsmChunk r.fsmEntries.toList).size =
      6 * r.fsmEntries.size := size_chunks_fsm _
  have hsize : (bodyChunk r).size = 21 + 6 * r.fsmEntries.size := by
    rw [hchunk]
    simp only [ByteArray.size_append, size_u32Chunk, size_u64Chunk,
      size_singleton, size_chunks_fsm]
    omega
  have hagree0 : AgreeAt (bodyChunk r) (u32Chunk r.chunkIndex ++
      (u32Chunk r.chunkCount ++ (⟨#[if r.finalChunk then 1 else 0]⟩ ++
        (u64Chunk r.fsmFirstPageId ++ (u32Chunk r.fsmEntries.size.toUInt32 ++
          chunks fsmChunk r.fsmEntries.toList))))) 0 := by
    rw [hchunk]; exact agreeAt_self _
  have hagree1 : AgreeAt (bodyChunk r) (u32Chunk r.chunkCount ++
      (⟨#[if r.finalChunk then 1 else 0]⟩ ++ (u64Chunk r.fsmFirstPageId ++
        (u32Chunk r.fsmEntries.size.toUInt32 ++
          chunks fsmChunk r.fsmEntries.toList)))) 4 := by
    have h := agreeAt_tail hagree0
    rwa [size_u32Chunk] at h
  have hagreeR1 : AgreeAt (bodyChunk r)
      (⟨#[if r.finalChunk then 1 else 0]⟩ ++ (u64Chunk r.fsmFirstPageId ++
        (u32Chunk r.fsmEntries.size.toUInt32 ++
          chunks fsmChunk r.fsmEntries.toList))) 8 := by
    have h := agreeAt_tail hagree1
    rwa [size_u32Chunk] at h
  have hagreeFlag : AgreeAt (bodyChunk r)
      ⟨#[if r.finalChunk then 1 else 0]⟩ 8 := agreeAt_head hagreeR1
  have hagree2 : AgreeAt (bodyChunk r) (u64Chunk r.fsmFirstPageId ++
      (u32Chunk r.fsmEntries.size.toUInt32 ++
        chunks fsmChunk r.fsmEntries.toList)) 9 := by
    have h := agreeAt_tail hagreeR1
    rwa [size_singleton] at h
  have hagree3 : AgreeAt (bodyChunk r) (u32Chunk r.fsmEntries.size.toUInt32 ++
      chunks fsmChunk r.fsmEntries.toList)
      ((((0 + 4) + 4) + 1) + 8) := by
    have h := agreeAt_tail hagree2
    rwa [size_u64Chunk] at h
  have hagreeEntries : AgreeAt (bodyChunk r)
      (chunks fsmChunk r.fsmEntries.toList)
      (((((0 + 4) + 4) + 1) + 8) + 4) := by
    have h := agreeAt_tail hagree3
    rwa [size_u32Chunk] at h
  have h_ci : loadU32 (bodyChunk r) 0 = r.chunkIndex := by
    have h := loadU32_of_agree_at (agreeAt_head hagree0) (q := 0)
      (by rw [size_u32Chunk]; omega)
    rwa [Nat.add_zero, loadU32_u32Chunk] at h
  have h_cc : loadU32 (bodyChunk r) (0 + 4) = r.chunkCount := by
    have h := loadU32_of_agree_at (agreeAt_head hagree1) (q := 0)
      (by rw [size_u32Chunk]; omega)
    rwa [Nat.add_zero, loadU32_u32Chunk] at h
  have h_flag : (bodyChunk r)[(0 + 4) + 4]! =
      (if r.finalChunk then 1 else 0) := by
    have h := hagreeFlag 0 (by simp [size_singleton])
    rw [Nat.add_zero, getElem!_singleton] at h
    exact h
  have h_ffpid : loadU64 (bodyChunk r) (((0 + 4) + 4) + 1) =
      r.fsmFirstPageId := by
    have h := loadU64_of_agree_at (agreeAt_head hagree2) (q := 0)
      (by rw [size_u64Chunk]; omega)
    rwa [Nat.add_zero, loadU64_u64Chunk] at h
  have h_ec : loadU32 (bodyChunk r) ((((0 + 4) + 4) + 1) + 8) =
      r.fsmEntries.size.toUInt32 := by
    have h := loadU32_of_agree_at (agreeAt_head hagree3) (q := 0)
      (by rw [size_u32Chunk]; omega)
    rwa [Nat.add_zero, loadU32_u32Chunk] at h
  have hflag1 : ¬ ((if r.finalChunk then 1 else 0 : UInt8) > 1) := by
    cases hfc : r.finalChunk <;> simp [hfc]
  have hfc_eq : ((if r.finalChunk then 1 else 0 : UInt8) == 1) =
      r.finalChunk := by
    cases hfc : r.finalChunk <;> decide
  have hscB : (r.chunkCount == 0 || decide (r.chunkIndex ≥ r.chunkCount) ||
      ((if r.finalChunk then 1 else 0 : UInt8) == 1) !=
        (r.chunkIndex + 1 == r.chunkCount)) = false := by
    obtain ⟨hcc, hci, hfin, -⟩ := w10 ht
    have e1 : (r.chunkCount == 0) = false := by simp [hcc]
    have e2 : decide (r.chunkIndex ≥ r.chunkCount) = false := by
      rw [decide_eq_false_iff_not]
      intro h
      have h' : r.chunkCount.toNat ≤ r.chunkIndex.toNat := h
      have hci' : r.chunkIndex.toNat < r.chunkCount.toNat := hci
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hci' h')
    have hR : (r.chunkIndex + 1 == r.chunkCount) = r.finalChunk := by
      rw [Bool.eq_iff_iff]
      constructor
      · intro h
        rw [beq_iff_eq] at h
        exact hfin.mpr h
      · intro h
        rw [beq_iff_eq]
        exact hfin.mp h
    have e3 : (((if r.finalChunk then 1 else 0 : UInt8) == 1) !=
        (r.chunkIndex + 1 == r.chunkCount)) = false := by
      rw [hfc_eq, hR]
      cases h : r.finalChunk <;> rfl
    rw [e1, e2, e3]
    rfl
  have hsc : ¬ ((r.chunkCount == 0 || decide (r.chunkIndex ≥ r.chunkCount) ||
      ((if r.finalChunk then 1 else 0 : UInt8) == 1) !=
        (r.chunkIndex + 1 == r.chunkCount)) = true) := by
    rw [hscB]
    exact Bool.false_ne_true
  have hif3 : ¬ (r.fsmEntries.size > Reader.remaining
      { bytes := bodyChunk r, pos := ((((0 + 4) + 4) + 1) + 8) + 4 } / 6) := by
    show ¬ (r.fsmEntries.size >
      ((bodyChunk r).size - (((((0 + 4) + 4) + 1) + 8) + 4)) / 6)
    omega
  have hsizeEntries : ((((0 + 4) + 4) + 1) + 8) + 4 +
      (chunks fsmChunk r.fsmEntries.toList).size ≤ (bodyChunk r).size := by
    omega
  have hsizeFin : (bodyChunk r).size =
      ((((0 + 4) + 4) + 1) + 8) + 4 +
        (chunks fsmChunk r.fsmEntries.toList).size := by
    rw [hchunk]
    simp only [ByteArray.size_append, size_u32Chunk, size_u64Chunk,
      size_singleton, size_chunks_fsm]
    omega
  simp only [decodeBody]
  unfold decodeFsmSnapshot
  rw [bind_option, Reader.u32_eq _ 0 (by omega)]
  simp only [Option.bind_some]
  rw [h_ci, bind_option, Reader.u32_eq _ (0 + 4) (by omega)]
  simp only [Option.bind_some]
  rw [h_cc, bind_option, Reader.u8_eq _ ((0 + 4) + 4) (by omega)]
  simp only [Option.bind_some]
  rw [h_flag, if_neg hflag1, bind_option,
    Reader.u64_eq _ (((0 + 4) + 4) + 1) (by omega)]
  simp only [Option.bind_some]
  rw [h_ffpid, bind_option,
    Reader.u32_eq _ ((((0 + 4) + 4) + 1) + 8) (by omega)]
  simp only [Option.bind_some]
  rw [h_ec, toNat_toUInt32 _ (w10 ht).2.2.2, if_neg hsc, if_neg hif3,
    ← hlenFsm,
    readFsmEntries_eval _ _ _ hagreeEntries hsizeEntries #[]]
  simp only [bind_option, Option.bind_some]
  have happFsm : #[] ++ r.fsmEntries.toList.toArray = r.fsmEntries := by simp
  rw [happFsm, hfc_eq, hsizeFin]
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq]
  refine ⟨?_, by first | exact trivial | rfl⟩
  apply logRecord_ext
  close_record_fields w2 w3 w4 w5 w7 w9 ht

set_option maxHeartbeats 1600000 in
theorem decodeBody_eval (r : LogRecord) (hr : LogRecord.WellFormed r) :
    decodeBody r.type (hdrBase r) { bytes := bodyChunk r, pos := 0 } =
      some (r, { bytes := bodyChunk r, pos := (bodyChunk r).size }) := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ := hr
  cases ht : r.type with
  | commit =>
    have hchunk : bodyChunk r = ByteArray.empty := by simp [bodyChunk, ht]
    simp only [decodeBody]
    rw [hchunk]
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, by first | exact trivial | rfl⟩
    apply logRecord_ext
    close_record_fields w2 w3 w4 w5 w7 w9 ht
  | abort =>
    have hchunk : bodyChunk r = ByteArray.empty := by simp [bodyChunk, ht]
    simp only [decodeBody]
    rw [hchunk]
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, by first | exact trivial | rfl⟩
    apply logRecord_ext
    close_record_fields w2 w3 w4 w5 w7 w9 ht
  | «end» =>
    have hchunk : bodyChunk r = ByteArray.empty := by simp [bodyChunk, ht]
    simp only [decodeBody]
    rw [hchunk]
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, by first | exact trivial | rfl⟩
    apply logRecord_ext
    close_record_fields w2 w3 w4 w5 w7 w9 ht
  | beginCheckpoint =>
    have hchunk : bodyChunk r = ByteArray.empty := by simp [bodyChunk, ht]
    simp only [decodeBody]
    rw [hchunk]
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, by first | exact trivial | rfl⟩
    apply logRecord_ext
    close_record_fields w2 w3 w4 w5 w7 w9 ht
  | update =>
    have hchunk : bodyChunk r =
        u64Chunk r.pageId ++
          (u16Chunk r.spans.size.toUInt16 ++
            chunks spanChunk r.spans.toList) := by
      simp [bodyChunk, ht]
    have hw11 := w11 (Or.inl ht)
    have hagree : AgreeAt (bodyChunk r)
        (u64Chunk r.pageId ++
          (u16Chunk r.spans.size.toUInt16 ++
            chunks spanChunk r.spans.toList)) 0 := by
      rw [hchunk]; exact agreeAt_self _
    have hsizeB : 0 + (u64Chunk r.pageId ++
        (u16Chunk r.spans.size.toUInt16 ++
          chunks spanChunk r.spans.toList)).size ≤ (bodyChunk r).size := by
      rw [hchunk]; omega
    have hsp : readSpans { bytes := bodyChunk r, pos := 0 } =
        some (r.pageId, r.spans.toList.toArray,
          { bytes := bodyChunk r,
            pos := 0 + 10 + (chunks spanChunk r.spans.toList).size }) :=
      readSpans_eval _ _ _ _ hagree hsizeB hw11.2.2
        (fun s hs => hw11.2.1 s (Array.mem_def.mpr hs)) hw11.1
    have hsize : (bodyChunk r).size =
        0 + 10 + (chunks spanChunk r.spans.toList).size := by
      rw [hchunk]
      simp only [ByteArray.size_append, size_u64Chunk, size_u16Chunk]
      omega
    have hne : (r.spans.toList.toArray).isEmpty = false := by
      have hpos : r.spans.size ≠ 0 := by
        rw [Ne, Array.size_eq_zero_iff]
        exact w12 ht
      simp [Array.isEmpty, hpos]
    simp only [decodeBody]
    rw [hsp]
    simp only [bind_option, Option.bind_some]
    rw [if_neg (by simp [hne]), hsize]
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, by first | exact trivial | rfl⟩
    apply logRecord_ext
    close_record_fields w2 w3 w4 w5 w7 w9 ht
  | clr =>
    have hchunk : bodyChunk r =
        u64Chunk r.undoNextLsn ++ (u64Chunk r.pageId ++
          (u16Chunk r.spans.size.toUInt16 ++
            chunks spanChunk r.spans.toList)) := by
      simp [bodyChunk, ht]
    have hw11 := w11 (Or.inr ht)
    have hagree0 : AgreeAt (bodyChunk r)
        (u64Chunk r.undoNextLsn ++ (u64Chunk r.pageId ++
          (u16Chunk r.spans.size.toUInt16 ++
            chunks spanChunk r.spans.toList))) 0 := by
      rw [hchunk]; exact agreeAt_self _
    have h_unl : loadU64 (bodyChunk r) 0 = r.undoNextLsn := by
      have h := loadU64_of_agree_at (agreeAt_head hagree0) (q := 0)
        (by rw [size_u64Chunk]; omega)
      rwa [Nat.add_zero, loadU64_u64Chunk] at h
    have hagree8 : AgreeAt (bodyChunk r)
        (u64Chunk r.pageId ++
          (u16Chunk r.spans.size.toUInt16 ++
            chunks spanChunk r.spans.toList)) 8 := by
      have h := agreeAt_tail hagree0
      rwa [size_u64Chunk] at h
    have hsize : (bodyChunk r).size =
        8 + 10 + (chunks spanChunk r.spans.toList).size := by
      rw [hchunk]
      simp only [ByteArray.size_append, size_u64Chunk, size_u16Chunk]
      omega
    have hsizeB8 : 8 + (u64Chunk r.pageId ++
        (u16Chunk r.spans.size.toUInt16 ++
          chunks spanChunk r.spans.toList)).size ≤ (bodyChunk r).size := by
      rw [hchunk]
      simp only [ByteArray.size_append, size_u64Chunk, size_u16Chunk]
      omega
    have hsp : readSpans { bytes := bodyChunk r, pos := 8 } =
        some (r.pageId, r.spans.toList.toArray,
          { bytes := bodyChunk r,
            pos := 8 + 10 + (chunks spanChunk r.spans.toList).size }) :=
      readSpans_eval _ _ _ _ hagree8 hsizeB8 hw11.2.2
        (fun s hs => hw11.2.1 s (Array.mem_def.mpr hs)) hw11.1
    simp only [decodeBody]
    rw [bind_option, Reader.u64_eq _ 0 (by omega)]
    simp only [Option.bind_some]
    rw [h_unl]
    simp only [Nat.zero_add]
    rw [hsp]
    simp only [bind_option, Option.bind_some]
    rw [hsize]
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, by first | exact trivial | rfl⟩
    apply logRecord_ext
    close_record_fields w2 w3 w4 w5 w7 w9 ht
  | pageImage =>
    have hchunk : bodyChunk r = u64Chunk r.pageId ++ r.pageImage := by
      simp [bodyChunk, ht]
    have himg : r.pageImage.size = 4096 := w6 (Or.inl ht)
    have hkp : kPageSize = 4096 := rfl
    have hagree0 : AgreeAt (bodyChunk r)
        (u64Chunk r.pageId ++ r.pageImage) 0 := by
      rw [hchunk]; exact agreeAt_self _
    have h_pid : loadU64 (bodyChunk r) 0 = r.pageId := by
      have h := loadU64_of_agree_at (agreeAt_head hagree0) (q := 0)
        (by rw [size_u64Chunk]; omega)
      rwa [Nat.add_zero, loadU64_u64Chunk] at h
    have hagree8 : AgreeAt (bodyChunk r) r.pageImage 8 := by
      have h := agreeAt_tail hagree0
      rwa [size_u64Chunk] at h
    have hsize : (bodyChunk r).size = 8 + kPageSize := by
      rw [hchunk, ByteArray.size_append, size_u64Chunk, himg, hkp]
    have htake : (bodyChunk r).extract 8 (8 + kPageSize) = r.pageImage := by
      have h := extract_eq_of_agree hagree8 (s := 0) (e := kPageSize)
        (by omega) (by omega)
      have h2 : r.pageImage.extract 0 kPageSize = r.pageImage := by
        rw [hkp, ← himg]
        exact ByteArray.extract_zero_size
      rwa [show (8 : Nat) + 0 = 8 by omega, h2] at h
    simp only [decodeBody]
    rw [bind_option, Reader.u64_eq _ 0 (by omega)]
    simp only [Option.bind_some]
    rw [h_pid]
    simp only [Nat.zero_add]
    rw [bind_option, Reader.take_eq _ 8 kPageSize (by omega)]
    simp only [Option.bind_some]
    rw [htake, hsize]
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, by first | exact trivial | rfl⟩
    apply logRecord_ext
    close_record_fields w2 w3 w4 w5 w7 w9 ht
  | pageRewrite =>
    have hchunk : bodyChunk r = u64Chunk r.pageId ++ r.pageImage := by
      simp [bodyChunk, ht]
    have himg : r.pageImage.size = 4096 := w6 (Or.inr ht)
    have hkp : kPageSize = 4096 := rfl
    have hagree0 : AgreeAt (bodyChunk r)
        (u64Chunk r.pageId ++ r.pageImage) 0 := by
      rw [hchunk]; exact agreeAt_self _
    have h_pid : loadU64 (bodyChunk r) 0 = r.pageId := by
      have h := loadU64_of_agree_at (agreeAt_head hagree0) (q := 0)
        (by rw [size_u64Chunk]; omega)
      rwa [Nat.add_zero, loadU64_u64Chunk] at h
    have hagree8 : AgreeAt (bodyChunk r) r.pageImage 8 := by
      have h := agreeAt_tail hagree0
      rwa [size_u64Chunk] at h
    have hsize : (bodyChunk r).size = 8 + kPageSize := by
      rw [hchunk, ByteArray.size_append, size_u64Chunk, himg, hkp]
    have htake : (bodyChunk r).extract 8 (8 + kPageSize) = r.pageImage := by
      have h := extract_eq_of_agree hagree8 (s := 0) (e := kPageSize)
        (by omega) (by omega)
      have h2 : r.pageImage.extract 0 kPageSize = r.pageImage := by
        rw [hkp, ← himg]
        exact ByteArray.extract_zero_size
      rwa [show (8 : Nat) + 0 = 8 by omega, h2] at h
    simp only [decodeBody]
    rw [bind_option, Reader.u64_eq _ 0 (by omega)]
    simp only [Option.bind_some]
    rw [h_pid]
    simp only [Nat.zero_add]
    rw [bind_option, Reader.take_eq _ 8 kPageSize (by omega)]
    simp only [Option.bind_some]
    rw [htake, hsize]
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, by first | exact trivial | rfl⟩
    apply logRecord_ext
    close_record_fields w2 w3 w4 w5 w7 w9 ht
  | endCheckpoint =>
    exact decodeBody_endCheckpoint r
      ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ ht
  | fsmSnapshot =>
    exact decodeBody_fsmSnapshot r
      ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ ht

-- ------------------------------------------------------------------
-- Framing: decoding a stream reads exactly one record
-- ------------------------------------------------------------------

/-- The CRC check passes on a genuine encoding: the stored CRC is
the CRC of everything before it. Stated about the exact terms the
decoder computes, with the body length in place of the total. -/
theorem crc_check_of_encode (r : LogRecord) :
    ¬ ((crc32c ((encodeLogRecord r).extract 0 (bodyOf r).size) !=
      loadU32 (encodeLogRecord r) (bodyOf r).size) = true) := by
  have hsz2 : (storeU32 (bodyOf r) 0 ((bodyOf r).size + 4).toUInt32).size =
      (bodyOf r).size := size_storeU32 _ _ _
  rw [show (bodyOf r).size =
    (storeU32 (bodyOf r) 0 ((bodyOf r).size + 4).toUInt32).size from hsz2.symm,
    encodeLogRecord_eq, putU32_append,
    show (storeU32 (bodyOf r) 0 ((bodyOf r).size + 4).toUInt32 ++
        u32Chunk (crc32c (storeU32 (bodyOf r) 0
          ((bodyOf r).size + 4).toUInt32))).extract 0
        (storeU32 (bodyOf r) 0 ((bodyOf r).size + 4).toUInt32).size =
      storeU32 (bodyOf r) 0 ((bodyOf r).size + 4).toUInt32 from
      ByteArray.extract_append_size_left.trans ByteArray.extract_zero_size,
    loadU32_append_right _ _ (by rw [size_u32Chunk]; omega),
    loadU32_u32Chunk]
  simp

/-- Framing / prefix lemma: a well-formed record at the head of a
stream decodes to itself, reports its own encoded length, and
leaves the rest of the stream untouched. -/
theorem decodeRecord?_framing (r : LogRecord) (hr : LogRecord.WellFormed r)
    (suffix : ByteArray) :
    decodeRecord? (encodeLogRecord r ++ suffix) =
      some { record := r, totalLength := (encodeLogRecord r).size.toUInt32 } := by
  have hsz : (encodeLogRecord r).size = (bodyOf r).size + 4 :=
    size_encodeLogRecord r
  have hsb : (bodyOf r).size = 21 + (bodyChunk r).size := size_bodyOf r
  have hstream : (encodeLogRecord r ++ suffix).size =
      (encodeLogRecord r).size + suffix.size := ByteArray.size_append
  have hw1 : (encodeLogRecord r).size < 4294967296 := hr.1
  have htot : (loadU32 (encodeLogRecord r ++ suffix) 0).toNat =
      (encodeLogRecord r).size := by
    rw [loadU32_append_left _ _ _ (by omega), loadU32_encodeLogRecord_zero,
      toNat_toUInt32 _ (by omega), hsz]
  have hwhole : (encodeLogRecord r ++ suffix).extract 0
      (encodeLogRecord r).size = encodeLogRecord r :=
    extract_append_left _ _
  have hsub4 : (encodeLogRecord r).size - 4 = (bodyOf r).size := by omega
  unfold decodeRecord?
  simp only [htot, hwhole, hsub4,
    getElem!_encodeLogRecord_type, ofByte?_toByte,
    loadU64_encodeLogRecord_txId, loadU64_encodeLogRecord_prevLsn,
    show kLogRecordHeaderSize = 21 from rfl, extract_encodeLogRecord_body]
  rw [ite_eq_right (by
        have hmin : kLogRecordMinSize = 25 := rfl
        omega),
    ite_eq_right (by
        have e1 : decide ((encodeLogRecord r).size < kLogRecordMinSize) =
            false := by
          rw [decide_eq_false_iff_not]
          have hmin : kLogRecordMinSize = 25 := rfl
          omega
        have e2 : decide ((encodeLogRecord r).size >
            (encodeLogRecord r ++ suffix).size) = false := by
          rw [decide_eq_false_iff_not]
          omega
        rw [e1, e2]
        decide),
    ite_eq_right (crc_check_of_encode r)]
  simp only [bind_option, Option.bind_some]
  rw [show ({ type := r.type, txId := r.txId, prevLsn := r.prevLsn } :
      LogRecord) = hdrBase r from rfl, decodeBody_eval r hr]
  simp only [bind_option, Option.bind_some]
  rw [ite_eq_left (by simp [Reader.done])]
  rfl

/-- Round trip: a well-formed record decodes from its own
encoding to itself. -/
theorem decodeLogRecord_roundtrip (r : LogRecord)
    (hr : LogRecord.WellFormed r) :
    decodeLogRecord (encodeLogRecord r) =
      .ok { record := r, totalLength := (encodeLogRecord r).size.toUInt32 } := by
  have h := decodeRecord?_framing r hr ByteArray.empty
  rw [ByteArray.append_empty] at h
  unfold decodeLogRecord
  rw [h]

end JomoDB.Proofs
