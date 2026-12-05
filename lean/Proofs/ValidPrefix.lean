/-
  The segmented `validPrefix` over the segment byte model
  (PROOF-PLAN.md §4.1, §6.2 item 1; TODO-PROOF S1.4, F-12).

  `P2Statement.validPrefix` (S0.7) is stated over the durable
  model's abstract record lists: at that abstraction every
  durable record is intact by construction, so the prefix is
  the whole retained stream. This module is the byte-level
  refinement: the log is a list of segment byte arrays, the
  stream is what `LogReader.readAt` would return (segment
  files zero-filled to their segment range, truncated at the
  last segment's file size), and the valid prefix is computed
  by a pure step function, `scanStep`, that mirrors
  `LogReader.Scanner.next` (lean `JomoDB/LogManager.lean`;
  C++ `src/wal/log_manager.cpp`) branch for branch, iterating
  the implementation's own decoder `JomoDB.decodeRecord?`.

  The scanner stops under five conditions, all reproduced
  here (the C++ comments name them): segment-end padding,
  verified zero padding, torn tail, CRC/decode failure, and
  stream end. The torn tail has two scanner sites — a bad
  length field, and a zero length field whose claimed padding
  contains a nonzero byte (a hole) — so `StopCondition` has
  six constructors for the five named conditions.

  What is proved: the computed prefix is a *record prefix* —
  its records decode from the stream bytes at their LSNs via
  the shipped decoder, each record lies inside one segment,
  LSNs strictly increase, consecutive records are separated
  only by scanner-skipped padding (whole segment tails that
  are short remainders or verified-zero), and the scan is
  maximal: it stops at a position satisfying one of the five
  stop conditions, from which `scanStep` emits nothing.

  Connection to `P2Statement`: substituting this byte-level
  prefix for the abstract one in Theorem P2-det — i.e.
  showing that when the durable model's segments are the
  encodings of its record lists, the two prefixes agree — is
  Stage 4 work (S4.1/S4.6), where the writer model lives.
  It is recorded here so the gap is named, not hidden.
-/

import JomoDB.LogRecord
import Proofs.Bytes

namespace ValidPrefix

open JomoDB

-- ------------------------------------------------------------------
-- The segment byte model
-- ------------------------------------------------------------------

/-- A segmented WAL as bytes: the segment size and the segment
files' contents, oldest first (the reader's contiguous run of
segment indices, renumbered from 0 — LSNs in this module are
offsets into the retained stream). -/
structure SegLog where
  segSize : Nat
  segments : List ByteArray

/-- The stream size the reader computes: every segment but the
last contributes a full segment range; the last segment's file
size fixes the stream end (C++ `LogReader::open`). -/
def streamSizeOf (z : Nat) : List ByteArray → Nat
  | [] => 0
  | [seg] => seg.size
  | _ :: rest => z + streamSizeOf z rest

/-- A segment's bytes zero-filled to its segment range — what
`readAt` returns for the unwritten part of a segment range. -/
def padTo (z : Nat) (seg : ByteArray) : ByteArray :=
  seg ++ ⟨Array.replicate (z - seg.size) 0⟩

/-- The logical stream before truncation: each segment
zero-filled to its range, concatenated. -/
def streamOf (z : Nat) : List ByteArray → ByteArray
  | [] => ByteArray.empty
  | seg :: rest => padTo z seg ++ streamOf z rest

/-- The retained stream of a segmented log. -/
def SegLog.stream (L : SegLog) : ByteArray :=
  (streamOf L.segSize L.segments).extract 0 (streamSizeOf L.segSize L.segments)

/-- The byte the reader returns at a stream position: the
owning segment's byte, or zero past the segment file's size
(zero-fill), or zero past the last segment. -/
def SegLog.byteAt (L : SegLog) (pos : Nat) : UInt8 :=
  match L.segments[pos / L.segSize]? with
  | some seg => if pos % L.segSize < seg.size then seg[pos % L.segSize]! else 0
  | none => 0

theorem replicate_size (n : Nat) :
    (⟨Array.replicate n (0 : UInt8)⟩ : ByteArray).size = n :=
  Array.size_replicate

theorem replicate_getElem! (n i : Nat) :
    (⟨Array.replicate n (0 : UInt8)⟩ : ByteArray)[i]! = 0 := by
  by_cases hi : i < n
  · have h1 : i < (⟨Array.replicate n (0 : UInt8)⟩ : ByteArray).size := by
      have hs : (⟨Array.replicate n (0 : UInt8)⟩ : ByteArray).size = n :=
        replicate_size n
      omega
    rw [getElem!_pos _ i h1, ByteArray.getElem_eq_getElem_data]
    simp
  · have h1 : ¬ i < (⟨Array.replicate n (0 : UInt8)⟩ : ByteArray).size := by
      have hs : (⟨Array.replicate n (0 : UInt8)⟩ : ByteArray).size = n :=
        replicate_size n
      omega
    rw [getElem!_neg _ i h1]
    rfl

theorem padTo_size (z : Nat) (seg : ByteArray) (h : seg.size ≤ z) :
    (padTo z seg).size = z := by
  have h2 : (⟨Array.replicate (z - seg.size) (0 : UInt8)⟩ : ByteArray).size
      = z - seg.size := replicate_size _
  simp only [padTo, ByteArray.size_append, h2]
  omega

theorem streamOf_size (z : Nat) (segs : List ByteArray)
    (h : ∀ seg ∈ segs, seg.size ≤ z) :
    (streamOf z segs).size = segs.length * z := by
  induction segs with
  | nil => simp [streamOf]
  | cons seg rest ih =>
    simp only [streamOf, ByteArray.size_append,
      padTo_size z seg (h seg (by simp)),
      ih (fun seg' h' => h seg' (by simp [h'])), List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

theorem streamSizeOf_le (z : Nat) (segs : List ByteArray)
    (h : ∀ seg ∈ segs, seg.size ≤ z) :
    streamSizeOf z segs ≤ segs.length * z := by
  induction segs with
  | nil => simp [streamSizeOf]
  | cons seg rest ih =>
    cases rest with
    | nil => simp [streamSizeOf, h seg (by simp)]
    | cons seg' rest' =>
      have h' : ∀ seg'' ∈ seg' :: rest', seg''.size ≤ z :=
        fun seg'' h'' => h seg'' (by simp [h''])
      have hle := ih h'
      simp only [streamSizeOf, List.length_cons] at hle ⊢
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- The byte of the padded stream at `pos`: the owning
segment's byte, zero-filled past the file's size. -/
theorem streamOf_getElem! (z : Nat) (segs : List ByteArray)
    (hz : 0 < z) (h : ∀ seg ∈ segs, seg.size ≤ z)
    (pos : Nat) (hpos : pos < segs.length * z) :
    (streamOf z segs)[pos]! =
      match segs[pos / z]? with
      | some seg => if pos % z < seg.size then seg[pos % z]! else 0
      | none => 0 := by
  induction segs generalizing pos with
  | nil => simp at hpos
  | cons seg rest ih =>
    have hseg : seg.size ≤ z := h seg (by simp)
    have hrest : ∀ seg' ∈ rest, seg'.size ≤ z :=
      fun seg' h' => h seg' (by simp [h'])
    by_cases hlt : pos < z
    · have hdiv : pos / z = 0 := Nat.div_eq_of_lt hlt
      have hmod : pos % z = pos := Nat.mod_eq_of_lt hlt
      have hpad : (padTo z seg).size = z := padTo_size z seg hseg
      rw [streamOf, JomoDB.Proofs.getElem!_append_left _ _ _ (by rw [hpad]; exact hlt),
        hdiv, hmod]
      show (padTo z seg)[pos]! = if pos < seg.size then seg[pos]! else 0
      by_cases hps : pos < seg.size
      · rw [if_pos hps,
          show padTo z seg = seg ++ ⟨Array.replicate (z - seg.size) 0⟩ from rfl,
          JomoDB.Proofs.getElem!_append_left _ _ _ hps]
      · rw [if_neg hps,
          show padTo z seg = seg ++ ⟨Array.replicate (z - seg.size) 0⟩ from rfl,
          JomoDB.Proofs.getElem!_append_right _ _ _ (by omega : seg.size ≤ pos)
            (by rw [replicate_size]; omega)]
        exact replicate_getElem! _ _
    · have hge : z ≤ pos := by omega
      have hdiv : pos / z = (pos - z) / z + 1 := by
        calc pos / z = (pos - z + z) / z := by rw [Nat.sub_add_cancel hge]
        _ = (pos - z) / z + 1 := by
          have h1 : (pos - z) + z = (pos - z) + z * 1 := by rw [Nat.mul_one]
          rw [h1, Nat.add_mul_div_left _ _ hz]
      have hmod : pos % z = (pos - z) % z := by
        calc pos % z = (pos - z + z) % z := by rw [Nat.sub_add_cancel hge]
        _ = (pos - z) % z := Nat.add_mod_right _ _
      have hpad : (padTo z seg).size = z := padTo_size z seg hseg
      have hlen : (pos - z) < rest.length * z := by
        have htot : (seg :: rest).length * z = z + rest.length * z := by
          rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
        omega
      rw [streamOf,
        JomoDB.Proofs.getElem!_append_right _ _ _
          (by rw [hpad]; omega : (padTo z seg).size ≤ pos)
          (by rw [hpad, streamOf_size z rest hrest]; exact hlen),
        hpad, ih hrest (pos - z) hlen, hdiv, hmod]
      simp only [List.getElem?_cons_succ]

/-- The retained stream's size is the reader's stream size. -/
theorem SegLog.stream_size (L : SegLog)
    (h : ∀ seg ∈ L.segments, seg.size ≤ L.segSize) :
    L.stream.size = streamSizeOf L.segSize L.segments := by
  unfold SegLog.stream
  rw [ByteArray.size_extract]
  have h1 := streamOf_size L.segSize L.segments h
  have h2 := streamSizeOf_le L.segSize L.segments h
  omega

/-- Bytes of a prefix extract are the underlying bytes. -/
theorem getElem!_extract_prefix (s : ByteArray) (n pos : Nat)
    (h1 : pos < n) (h2 : pos < s.size) :
    (s.extract 0 n)[pos]! = s[pos]! := by
  have hsp : pos < (s.extract 0 n).size := by
    rw [ByteArray.size_extract]; omega
  rw [getElem!_pos (s.extract 0 n) pos hsp, getElem!_pos s pos h2]
  simpa only [Nat.zero_add] using ByteArray.getElem_extract hsp

/-- The retained stream's bytes are the reader's bytes. -/
theorem SegLog.stream_getElem! (L : SegLog) (hz : 0 < L.segSize)
    (h : ∀ seg ∈ L.segments, seg.size ≤ L.segSize)
    (pos : Nat) (hpos : pos < streamSizeOf L.segSize L.segments) :
    L.stream[pos]! = L.byteAt pos := by
  have hlt : pos < (streamOf L.segSize L.segments).size := by
    rw [streamOf_size L.segSize L.segments h]
    have hle := streamSizeOf_le L.segSize L.segments h
    omega
  have key : L.stream[pos]! = (streamOf L.segSize L.segments)[pos]! := by
    show ((streamOf L.segSize L.segments).extract 0
        (streamSizeOf L.segSize L.segments))[pos]! =
      (streamOf L.segSize L.segments)[pos]!
    exact getElem!_extract_prefix _ _ _ hpos hlt
  rw [key]
  exact streamOf_getElem! L.segSize L.segments hz h pos (by
    rw [← streamOf_size L.segSize L.segments h]; exact hlt)



/-! ## The scanner step

`scanStep` is the pure counterpart of one `Scanner.next` call in
`JomoDB/LogManager.lean` (lines 1077–1126), which mirrors the C++
scanner.  `z` is the segment size; positions are stream offsets. -/

/-- End (exclusive) of the segment containing `pos`. -/
def segEnd (z pos : Nat) : Nat := (pos / z + 1) * z

/-- The scanner never reads past the end of the current segment. -/
def windowEnd (s : ByteArray) (z pos : Nat) : Nat :=
  min s.size (segEnd z pos)

/-- Are the `n` bytes of `s` starting at `a` all zero?  Structural
recursion on the range length (the implementation's verification
loop over a claimed padding region). -/
def zerosFrom (s : ByteArray) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, a => (s[a]! == 0) && zerosFrom s n (a + 1)

theorem zerosFrom_eq_true_iff (s : ByteArray) :
    ∀ n a, zerosFrom s n a = true ↔ ∀ i, i < n → s[a + i]! = 0 := by
  intro n
  induction n with
  | zero => intro a; simp [zerosFrom]
  | succ n ih =>
    intro a
    simp only [zerosFrom, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨h0, hrest⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i =>
        rw [show a + (i + 1) = (a + 1) + i by omega]
        exact hrest i (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
      rw [show (a + 1) + i = a + (i + 1) by omega]
      exact h (i + 1) (by omega)

/-- One scanner step at `pos`: stop (the valid prefix ends here),
skip a padding region, or emit one whole record. -/
inductive ScanOutcome where
  | stop : ScanOutcome
  | skipTo : Nat → ScanOutcome
  | emit : DecodedRecord → Nat → ScanOutcome
  deriving Inhabited

/-- The pure scanner step.  Branch-for-branch the implementation:
end of stream; a short remainder at a segment end (padding, or the
end of the stream); a zero length field (verified zero padding, or
a torn tail when a nonzero byte appears); an out-of-range length
field (torn tail); a decode failure; or one whole record. -/
def scanStep (s : ByteArray) (z pos : Nat) : ScanOutcome :=
  if hpos : s.size ≤ pos then .stop
  else
    let wend := windowEnd s z pos
    if wend - pos < kLogRecordMinSize then
      if s.size ≤ segEnd z pos then .stop else .skipTo (segEnd z pos)
    else
      let total := (loadU32 s pos).toNat
      if total = 0 then
        if zerosFrom s (wend - pos) pos then
          if s.size ≤ segEnd z pos then .stop else .skipTo (segEnd z pos)
        else .stop
      else if total < kLogRecordMinSize ∨ wend < pos + total then .stop
      else
        match decodeRecord? (s.extract pos (pos + total)) with
        | none => .stop
        | some d => .emit d (pos + total)

/-- The five stop conditions of the plan (F-12), as a predicate on
the stop position: the scan can only stop where one of them holds.
`streamEnd` also covers a scan that stops inside the short
remainder at the very end of the stream (`segmentEndPadding` is
that case when a further segment follows — the scan skips it
instead of stopping). -/
inductive StopCondition (s : ByteArray) (z : Nat) : Nat → Prop where
  | streamEnd (pos : Nat) (h : s.size ≤ pos) : StopCondition s z pos
  | segmentEndPadding (pos : Nat) (h1 : pos < s.size)
      (h2 : windowEnd s z pos - pos < kLogRecordMinSize)
      (h3 : s.size ≤ segEnd z pos) : StopCondition s z pos
  | verifiedZeroPadding (pos : Nat) (h1 : pos < s.size)
      (h2 : ¬ windowEnd s z pos - pos < kLogRecordMinSize)
      (h3 : (loadU32 s pos).toNat = 0)
      (h4 : zerosFrom s (windowEnd s z pos - pos) pos = true)
      (h5 : s.size ≤ segEnd z pos) : StopCondition s z pos
  | tornTailHole (pos : Nat) (h1 : pos < s.size)
      (h2 : ¬ windowEnd s z pos - pos < kLogRecordMinSize)
      (h3 : (loadU32 s pos).toNat = 0)
      (h4 : zerosFrom s (windowEnd s z pos - pos) pos = false) :
      StopCondition s z pos
  | tornTailLength (pos : Nat) (h1 : pos < s.size)
      (h2 : ¬ windowEnd s z pos - pos < kLogRecordMinSize)
      (h3 : (loadU32 s pos).toNat ≠ 0)
      (h4 : (loadU32 s pos).toNat < kLogRecordMinSize ∨
        windowEnd s z pos < pos + (loadU32 s pos).toNat) :
      StopCondition s z pos
  | decodeFailure (pos : Nat) (h1 : pos < s.size)
      (h2 : ¬ windowEnd s z pos - pos < kLogRecordMinSize)
      (h3 : (loadU32 s pos).toNat ≠ 0)
      (h4 : ¬ ((loadU32 s pos).toNat < kLogRecordMinSize ∨
        windowEnd s z pos < pos + (loadU32 s pos).toNat))
      (h5 : decodeRecord? (s.extract pos (pos + (loadU32 s pos).toNat))
        = none) : StopCondition s z pos

/-- Every stop of the pure scanner is explained by one of the five
stop conditions. -/
theorem scanStep_stop_condition (s : ByteArray) (z pos : Nat)
    (h : scanStep s z pos = .stop) : StopCondition s z pos := by
  unfold scanStep at h
  by_cases hpos : s.size ≤ pos
  · rw [dif_pos hpos] at h
    exact .streamEnd pos hpos
  · rw [dif_neg hpos] at h
    have hpos' : pos < s.size := by omega
    by_cases hrem : windowEnd s z pos - pos < kLogRecordMinSize
    · rw [if_pos hrem] at h
      by_cases hend : s.size ≤ segEnd z pos
      · rw [if_pos hend] at h
        exact .segmentEndPadding pos hpos' hrem hend
      · rw [if_neg hend] at h
        cases h
    · rw [if_neg hrem] at h
      by_cases htot : (loadU32 s pos).toNat = 0
      · rw [if_pos htot] at h
        by_cases hz : zerosFrom s (windowEnd s z pos - pos) pos = true
        · rw [if_pos hz] at h
          by_cases hend : s.size ≤ segEnd z pos
          · rw [if_pos hend] at h
            exact .verifiedZeroPadding pos hpos' hrem htot hz hend
          · rw [if_neg hend] at h
            cases h
        · have hz' : zerosFrom s (windowEnd s z pos - pos) pos = false := by
            cases hzz : zerosFrom s (windowEnd s z pos - pos) pos <;> simp_all
          rw [if_neg (by simp [hz'] : ¬ zerosFrom s (windowEnd s z pos - pos) pos = true)] at h
          exact .tornTailHole pos hpos' hrem htot hz'
      · rw [if_neg htot] at h
        by_cases hbad : (loadU32 s pos).toNat < kLogRecordMinSize ∨
            windowEnd s z pos < pos + (loadU32 s pos).toNat
        · rw [if_pos hbad] at h
          exact .tornTailLength pos hpos' hrem htot hbad
        · rw [if_neg hbad] at h
          cases hdec : decodeRecord? (s.extract pos (pos + (loadU32 s pos).toNat)) with
          | none =>
            rw [hdec] at h
            exact .decodeFailure pos hpos' hrem htot hbad hdec
          | some d => rw [hdec] at h; cases h

/-- The shipped decoder, on success, records exactly the total
length its header announced, and that length fits the span.  (The
case analysis mirrors the decoder's own checks.) -/
theorem decodeRecord?_totalLength (e : ByteArray) (d : DecodedRecord)
    (h : decodeRecord? e = some d) :
    d.totalLength.toNat = (loadU32 e 0).toNat ∧
      (loadU32 e 0).toNat ≤ e.size := by
  unfold decodeRecord? at h
  split at h
  · simp at h
  · dsimp only at h
    split at h
    · simp at h
    · rename_i hrange
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hrange
      try dsimp only at h
      split at h
      · simp at h
      · obtain ⟨ty, -, h2⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨x, -, hif⟩ := Option.bind_eq_some_iff.mp h2
        by_cases hd : x.snd.done = true
        · rw [if_pos hd] at hif
          have hsome : some { record := x.fst, totalLength := (loadU32 e 0).toNat.toUInt32 } = some d := hif
          rw [Option.some.injEq] at hsome
          constructor
          · rw [← hsome]
            simp
          · omega
        · rw [if_neg hd] at hif
          cases hif

/-- Bytes of an extract inside the extracted range are the
underlying bytes. -/
theorem getElem!_extract_of_lt (s : ByteArray) (a b j : Nat)
    (h1 : a + j < b) (h2 : a + j < s.size) :
    (s.extract a b)[j]! = s[a + j]! := by
  have hsp : j < (s.extract a b).size := by
    rw [ByteArray.size_extract]; omega
  rw [getElem!_pos (s.extract a b) j hsp, getElem!_pos s (a + j) h2]
  exact ByteArray.getElem_extract hsp

/-- `loadU32` on an extract reads the same four bytes as on the
underlying array, when they lie inside the extract. -/
theorem loadU32_extract (s : ByteArray) (a b i : Nat)
    (h1 : a + i + 4 ≤ b) (h2 : a + i + 4 ≤ s.size) :
    loadU32 (s.extract a b) i = loadU32 s (a + i) := by
  have e1 : a + (i + 1) = (a + i) + 1 := by omega
  have e2 : a + (i + 2) = (a + i) + 2 := by omega
  have e3 : a + (i + 3) = (a + i) + 2 + 1 := by omega
  unfold loadU32 loadU16
  rw [getElem!_extract_of_lt s a b i (by omega) (by omega),
    getElem!_extract_of_lt s a b (i + 1) (by omega) (by omega),
    getElem!_extract_of_lt s a b (i + 2) (by omega) (by omega),
    getElem!_extract_of_lt s a b (i + 3) (by omega) (by omega),
    e1, e2, e3]

/-- What an emit step guarantees: the record is exactly the shipped
decoder's output on the record's bytes, the record lies inside the
current segment (hence inside one segment), and the scan position
strictly advances by the record's total length. -/
theorem scanStep_emit_spec (s : ByteArray) (z pos : Nat)
    (d : DecodedRecord) (next : Nat)
    (h : scanStep s z pos = .emit d next) :
    ∃ total, (loadU32 s pos).toNat = total ∧ kLogRecordMinSize ≤ total ∧
      decodeRecord? (s.extract pos (pos + total)) = some d ∧
      next = pos + total ∧ pos < next ∧ next ≤ segEnd z pos ∧
      next ≤ s.size ∧ d.totalLength.toNat = total := by
  unfold scanStep at h
  by_cases hpos : s.size ≤ pos
  · rw [dif_pos hpos] at h; cases h
  · rw [dif_neg hpos] at h
    have hpos' : pos < s.size := by omega
    by_cases hrem : windowEnd s z pos - pos < kLogRecordMinSize
    · rw [if_pos hrem] at h
      by_cases hend : s.size ≤ segEnd z pos
      · rw [if_pos hend] at h; cases h
      · rw [if_neg hend] at h; cases h
    · rw [if_neg hrem] at h
      by_cases htot : (loadU32 s pos).toNat = 0
      · rw [if_pos htot] at h
        by_cases hz : zerosFrom s (windowEnd s z pos - pos) pos = true
        · rw [if_pos hz] at h
          by_cases hend : s.size ≤ segEnd z pos
          · rw [if_pos hend] at h; cases h
          · rw [if_neg hend] at h; cases h
        · have hzf : zerosFrom s (windowEnd s z pos - pos) pos = false := by
            cases hzz : zerosFrom s (windowEnd s z pos - pos) pos <;> simp_all
          rw [if_neg (by simp [hzf])] at h
          cases h
      · rw [if_neg htot] at h
        by_cases hbad : (loadU32 s pos).toNat < kLogRecordMinSize ∨
            windowEnd s z pos < pos + (loadU32 s pos).toNat
        · rw [if_pos hbad] at h; cases h
        · rw [if_neg hbad] at h
          cases hdec : decodeRecord? (s.extract pos (pos + (loadU32 s pos).toNat)) with
          | none => rw [hdec] at h; cases h
          | some d' =>
            rw [hdec] at h
            cases h
            have hnb := hbad
            rw [not_or] at hnb
            have hK : kLogRecordMinSize = 25 := by decide
            have hwe : ¬ windowEnd s z pos < pos + (loadU32 s pos).toNat := hnb.2
            unfold windowEnd at hwe
            refine ⟨(loadU32 s pos).toNat, rfl, ?_, hdec, rfl, ?_, ?_, ?_, ?_⟩
            · omega
            · omega
            · omega
            · omega
            · have htl := (decodeRecord?_totalLength _ _ hdec).1
              have hle : pos + (loadU32 s pos).toNat ≤ s.size := by omega
              have h32 : loadU32 (s.extract pos (pos + (loadU32 s pos).toNat)) 0
                  = loadU32 s pos :=
                loadU32_extract s pos (pos + (loadU32 s pos).toNat) 0
                  (by omega) (by omega)
              rw [h32] at htl
              exact htl

/-- A skip step jumps exactly to the segment end, which is ahead
of the scan position and not past the end of the stream. -/
theorem scanStep_skipTo_spec (s : ByteArray) (z pos next : Nat)
    (hz : 0 < z) (h : scanStep s z pos = .skipTo next) :
    next = segEnd z pos ∧ pos < next ∧ next ≤ s.size := by
  unfold scanStep at h
  by_cases hpos : s.size ≤ pos
  · rw [dif_pos hpos] at h; cases h
  · rw [dif_neg hpos] at h
    have hpos' : pos < s.size := by omega
    have hseg : pos < segEnd z pos := by
      unfold segEnd
      have h1 : pos < (pos / z + 1) * z := by
        have h3 : (pos / z + 1) * z = pos / z * z + z := by
          rw [Nat.add_mul, Nat.one_mul]
        have h4 : pos / z * z + pos % z = pos := by
          rw [Nat.mul_comm (pos / z) z]; exact Nat.div_add_mod pos z
        have h5 : pos % z < z := Nat.mod_lt pos hz
        omega
      exact h1
    by_cases hrem : windowEnd s z pos - pos < kLogRecordMinSize
    · rw [if_pos hrem] at h
      by_cases hend : s.size ≤ segEnd z pos
      · rw [if_pos hend] at h; cases h
      · rw [if_neg hend] at h
        cases h
        exact ⟨rfl, hseg, by omega⟩
    · rw [if_neg hrem] at h
      by_cases htot : (loadU32 s pos).toNat = 0
      · rw [if_pos htot] at h
        by_cases hzz : zerosFrom s (windowEnd s z pos - pos) pos = true
        · rw [if_pos hzz] at h
          by_cases hend : s.size ≤ segEnd z pos
          · rw [if_pos hend] at h; cases h
          · rw [if_neg hend] at h
            cases h
            exact ⟨rfl, hseg, by omega⟩
        · have hzf : zerosFrom s (windowEnd s z pos - pos) pos = false := by
            cases hzc : zerosFrom s (windowEnd s z pos - pos) pos <;> simp_all
          rw [if_neg (by simp [hzf])] at h
          cases h
      · rw [if_neg htot] at h
        by_cases hbad : (loadU32 s pos).toNat < kLogRecordMinSize ∨
            windowEnd s z pos < pos + (loadU32 s pos).toNat
        · rw [if_pos hbad] at h; cases h
        · rw [if_neg hbad] at h
          cases hdec : decodeRecord? (s.extract pos (pos + (loadU32 s pos).toNat)) with
          | none => rw [hdec] at h; cases h
          | some d => rw [hdec] at h; cases h

/-! ## The scan as a whole: reachability, tiling, maximality -/

/-- The runs of the pure scanner: from a start position, a list of
emitted records (at their LSNs) and a stop position. -/
inductive Reaches (s : ByteArray) (z : Nat) :
    Nat → List (Nat × DecodedRecord) → Nat → Prop where
  | stop {pos : Nat} (h : scanStep s z pos = .stop) :
      Reaches s z pos [] pos
  | skip {pos next : Nat} {rs : List (Nat × DecodedRecord)}
      {stopPos : Nat} (h : scanStep s z pos = .skipTo next)
      (ih : Reaches s z next rs stopPos) : Reaches s z pos rs stopPos
  | emit {pos next : Nat} {d : DecodedRecord}
      {rs : List (Nat × DecodedRecord)} {stopPos : Nat}
      (h : scanStep s z pos = .emit d next)
      (ih : Reaches s z next rs stopPos) :
      Reaches s z pos ((pos, d) :: rs) stopPos

/-- The scanner as a fuel-bounded function.  Fuel `s.size + 1`
always suffices from any in-stream position: every non-stop step
strictly advances the position without passing the stream end. -/
def scanFrom (s : ByteArray) (z : Nat) :
    Nat → Nat → List (Nat × DecodedRecord) × Nat
  | 0, pos => ([], pos)
  | fuel + 1, pos =>
    match scanStep s z pos with
    | .stop => ([], pos)
    | .skipTo next => scanFrom s z fuel next
    | .emit d next =>
      let r := scanFrom s z fuel next
      ((pos, d) :: r.1, r.2)

/-- Completeness: with enough fuel the functional scan terminates
in a stop, and its result is a genuine scanner run. -/
theorem scanFrom_completeness (s : ByteArray) (z : Nat) (hz : 0 < z) :
    ∀ (fuel pos : Nat), s.size < pos + fuel →
      ∃ rs stopPos, Reaches s z pos rs stopPos ∧
        scanFrom s z fuel pos = (rs, stopPos) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos hpos
    have hstop : scanStep s z pos = .stop := by
      unfold scanStep
      rw [dif_pos (by omega : s.size ≤ pos)]
    exact ⟨[], pos, .stop hstop, rfl⟩
  | succ fuel ih =>
    intro pos hpos
    cases hstep : scanStep s z pos with
    | stop =>
      exact ⟨[], pos, .stop hstep, by unfold scanFrom; rw [hstep]⟩
    | skipTo next =>
      have hs := scanStep_skipTo_spec s z pos next hz hstep
      obtain ⟨rs, stopPos, hr, hscan⟩ := ih next (by omega)
      refine ⟨rs, stopPos, .skip hstep hr, ?_⟩
      unfold scanFrom
      rw [hstep]
      exact hscan
    | emit d next =>
      have hs := scanStep_emit_spec s z pos d next hstep
      obtain ⟨total, -, -, -, hnext, hlt, -, -, -⟩ := hs
      obtain ⟨rs, stopPos, hr, hscan⟩ := ih next (by omega)
      refine ⟨(pos, d) :: rs, stopPos, .emit hstep hr, ?_⟩
      unfold scanFrom
      rw [hstep]
      show ((pos, d) :: (scanFrom s z fuel next).1,
        (scanFrom s z fuel next).2) = ((pos, d) :: rs, stopPos)
      rw [hscan]

/-- A skipped region: it ends exactly at a segment boundary, it
advances, it stays inside the stream, and it is skipped for one of
the two padding reasons — a short remainder at a segment end, or a
verified zero padding region. -/
def PadGap (s : ByteArray) (z a b : Nat) : Prop :=
  b = segEnd z a ∧ a < b ∧ b ≤ s.size ∧
    (windowEnd s z a - a < kLogRecordMinSize ∨
      ((loadU32 s a).toNat = 0 ∧
        zerosFrom s (windowEnd s z a - a) a = true))

/-- Every skip of the pure scanner is a padding gap. -/
theorem scanStep_skipTo_padGap (s : ByteArray) (z pos next : Nat)
    (hz : 0 < z) (h : scanStep s z pos = .skipTo next) :
    PadGap s z pos next := by
  have hspec := scanStep_skipTo_spec s z pos next hz h
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, ?_⟩
  unfold scanStep at h
  by_cases hpos : s.size ≤ pos
  · rw [dif_pos hpos] at h; cases h
  · rw [dif_neg hpos] at h
    by_cases hrem : windowEnd s z pos - pos < kLogRecordMinSize
    · rw [if_pos hrem] at h
      by_cases hend : s.size ≤ segEnd z pos
      · rw [if_pos hend] at h; cases h
      · rw [if_neg hend] at h
        exact Or.inl hrem
    · rw [if_neg hrem] at h
      by_cases htot : (loadU32 s pos).toNat = 0
      · rw [if_pos htot] at h
        by_cases hzz : zerosFrom s (windowEnd s z pos - pos) pos = true
        · rw [if_pos hzz] at h
          by_cases hend : s.size ≤ segEnd z pos
          · rw [if_pos hend] at h; cases h
          · rw [if_neg hend] at h
            exact Or.inr ⟨htot, hzz⟩
        · have hzf : zerosFrom s (windowEnd s z pos - pos) pos = false := by
            cases hzc : zerosFrom s (windowEnd s z pos - pos) pos <;> simp_all
          rw [if_neg (by simp [hzf])] at h
          cases h
      · rw [if_neg htot] at h
        by_cases hbad : (loadU32 s pos).toNat < kLogRecordMinSize ∨
            windowEnd s z pos < pos + (loadU32 s pos).toNat
        · rw [if_pos hbad] at h; cases h
        · rw [if_neg hbad] at h
          cases hdec : decodeRecord? (s.extract pos (pos + (loadU32 s pos).toNat)) with
          | none => rw [hdec] at h; cases h
          | some d => rw [hdec] at h; cases h

/-- The tiling of a scanned prefix: the interval from the start to
the stop position is partitioned into whole record spans (each
decoding at its LSN through the shipped decoder, lying inside one
segment) and padding gaps. -/
inductive Tiling (s : ByteArray) (z : Nat) :
    List (Nat × DecodedRecord) → Nat → Nat → Prop where
  | stop (a : Nat) : Tiling s z [] a a
  | emit {rs : List (Nat × DecodedRecord)} {a b : Nat}
      (d : DecodedRecord)
      (hdec : decodeRecord? (s.extract a (a + d.totalLength.toNat))
        = some d)
      (hlen : (loadU32 s a).toNat = d.totalLength.toNat)
      (hmin : kLogRecordMinSize ≤ d.totalLength.toNat)
      (hseg : a + d.totalLength.toNat ≤ segEnd z a)
      (ih : Tiling s z rs (a + d.totalLength.toNat) b) :
      Tiling s z ((a, d) :: rs) a b
  | gap {rs : List (Nat × DecodedRecord)} {a b : Nat}
      (h : PadGap s z a (segEnd z a))
      (ih : Tiling s z rs (segEnd z a) b) : Tiling s z rs a b

/-- The record-prefix theorem: every scanner run tiles its prefix
and stops only at a position satisfying one of the five stop
conditions (maximality). -/
theorem reaches_tiling (s : ByteArray) (z : Nat) (hz : 0 < z)
    {start : Nat} {rs : List (Nat × DecodedRecord)} {stopPos : Nat}
    (h : Reaches s z start rs stopPos) :
    Tiling s z rs start stopPos ∧ StopCondition s z stopPos := by
  induction h with
  | stop hstep =>
    exact ⟨.stop _, scanStep_stop_condition s z _ hstep⟩
  | skip hstep _ ih =>
    have hspec := scanStep_skipTo_spec s z _ _ hz hstep
    have hg := scanStep_skipTo_padGap s z _ _ hz hstep
    obtain ⟨ht, hsc⟩ := ih
    rw [hspec.1] at hg ht
    exact ⟨.gap hg ht, hsc⟩
  | emit hstep _ ih =>
    obtain ⟨total, htot, hmin, hdec, hnext, -, hseg, -, hlen⟩ :=
      scanStep_emit_spec s z _ _ _ hstep
    obtain ⟨ht, hsc⟩ := ih
    subst hnext
    rw [← hlen] at ht hdec hmin hseg
    exact ⟨.emit _ hdec (htot.trans hlen.symm) hmin hseg ht, hsc⟩

/-- What a tiling says about its records: they lie inside the
tiled interval, decode at their LSNs through the shipped decoder,
and have at least the minimum record length. -/
theorem tiling_records (s : ByteArray) (z : Nat)
    {rs : List (Nat × DecodedRecord)} {a b : Nat}
    (h : Tiling s z rs a b) :
    a ≤ b ∧ ∀ p ∈ rs, a ≤ p.1 ∧ p.1 + p.2.totalLength.toNat ≤ b ∧
      decodeRecord? (s.extract p.1 (p.1 + p.2.totalLength.toNat))
        = some p.2 ∧
      kLogRecordMinSize ≤ p.2.totalLength.toNat := by
  induction h with
  | stop a => exact ⟨Nat.le_refl a, by simp⟩
  | emit d hdec hlen hmin hseg _ ih =>
    obtain ⟨hab, hrec⟩ := ih
    refine ⟨by omega, ?_⟩
    intro p hp
    cases hp with
    | head =>
      exact ⟨Nat.le_refl _, by omega, hdec, hmin⟩
    | tail _ hp' =>
      have hq := hrec p hp'
      exact ⟨by omega, hq.2.1, hq.2.2.1, hq.2.2.2⟩
  | gap hg _ ih =>
    obtain ⟨-, hlt, -, -⟩ := hg
    obtain ⟨hab, hrec⟩ := ih
    refine ⟨by omega, ?_⟩
    intro p hp
    have hq := hrec p hp
    exact ⟨by omega, hq.2.1, hq.2.2.1, hq.2.2.2⟩

/-- The LSNs of a tiling are strictly increasing. -/
theorem tiling_pairwise (s : ByteArray) (z : Nat)
    {rs : List (Nat × DecodedRecord)} {a b : Nat}
    (h : Tiling s z rs a b) :
    (rs.map Prod.fst).Pairwise (· < ·) := by
  induction h with
  | stop a => simp
  | emit d hdec hlen hmin hseg ihT ih =>
    have hrec := (tiling_records s z ihT).2
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    have hq2 := hrec q hq
    have hK : kLogRecordMinSize = 25 := by decide
    omega
  | gap _ _ ih => exact ih

/-- The segmented valid prefix, assembled: from the start of the
retained stream, the functional scan reaches a stop; the emitted
records tile the prefix and decode at their LSNs; the stop is
explained by one of the five stop conditions.  The stream's bytes
are the segments' bytes by `SegLog.stream_getElem!`. -/
theorem segLog_validPrefix (L : SegLog) (hz : 0 < L.segSize)
    (h : ∀ seg ∈ L.segments, seg.size ≤ L.segSize) :
    ∃ rs stopPos, Reaches L.stream L.segSize 0 rs stopPos ∧
      Tiling L.stream L.segSize rs 0 stopPos ∧
      StopCondition L.stream L.segSize stopPos := by
  obtain ⟨rs, stopPos, hr, -⟩ :=
    scanFrom_completeness L.stream L.segSize hz (L.stream.size + 1) 0
      (by omega)
  exact ⟨rs, stopPos, hr, reaches_tiling L.stream L.segSize hz hr⟩

end ValidPrefix
