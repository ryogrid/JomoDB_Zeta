/-
  RedoCompose — the redo composition law (PROOF-PLAN.md
  §6.2 item 5, first half; TODO-PROOF.md S4.4a).

  §6.2.5 splits redo = repeat history into two halves. This
  module is the first: the **composition law** — the
  per-record physiological effects of a log prefix (span
  splices via the tied `spliceSpans`, full-page-image
  installs, CLR effects) compose to the *semantic* write
  effect of the prefix. The second half (S4.4b) is the
  gated application to the durable pages: it starts the
  fold from the pages the disk actually holds and must
  argue, via the DPT/recLSN discipline and the FPI side of
  the writer protocol, that the fold's starting image for
  each page is the chain's starting image below. Nothing
  here assumes that; the law is stated for a fold started
  at an image that agrees with the chain's first image
  off the stamp field (its own stamp is arbitrary, as a
  previous recovery would leave it).

  ## The two sides

  - **Physiological (the fold).** `redoEffect` is one
    record's ungated redo effect on one page image,
    mirroring `Recovery.applyForward`'s effect with the
    pageLSN gate removed (the gate is S4.4b's concern):
    an Update/CLR record splices its spans forward via the
    implementation's own `spliceSpans` (the S1.6 tie) and
    stamps the result with the record's LSN; a
    PageImage/PageRewrite record installs its carried
    image, stamped with the record's LSN; every other
    record is the identity. `redoFold` threads a page store
    through a prefix given as (LSN, record) pairs — the
    scanner's output shape.
  - **Semantic (the chain).** `StepMatch` ties one record
    to the page transition the writer produced it from,
    with no splice machinery involved: an Update/CLR
    record's spans are the producer's `diffPageSpans` of
    the transition's before/after images (the page-change
    sink's encoding, design `03` §2.3); a PageImage record
    carries the page's current image and changes nothing;
    a PageRewrite record carries the transition's
    after-image. `MatchesFrom p b R b'` chains these steps
    for page `p` through the interleaved prefix `R`, from
    the starting image `b` to the final image `b'` — the
    semantic write effect of the prefix on `p`.

  ## Why the conclusion is off-stamp agreement + the stamp

  The naive form — "the fold's final image *equals* the
  chain's final image" — is **false as stated**, and the
  counterexample is a prefix whose last record touching a
  page is a PageImage record. The writer writes that
  record without changing the page, so the chain's image
  keeps its old stamp; recovery's install stamps the page
  with the PageImage record's own LSN (`installPageImage`
  sets `setPageLsn record.pageImage lsn`). The recovered
  page therefore differs from the execution's page in the
  stamp field alone. The strongest true form, proved
  here, is: the fold's final image agrees with the
  chain's final image at every byte outside the page-LSN
  stamp field (`AgreeOffStamp`), and the fold image's
  stamp is the LSN of the last record in the prefix that
  touches the page (or the fold image is unchanged if no
  record touches it). Page content — everything the
  visibility reading of S4.6 will consume — lives outside
  the stamp field, so this is the form the composition
  needs. (This is a formulation finding, recorded per the
  falsification protocol: the equality form fails only in
  the stamp field, only via a trailing FPI install.)

  ## The load-bearing step

  One span record's step is where the law can fail: the
  fold's current image is only known to agree with the
  chain's before-image *off the stamp field* (a preceding
  FPI install restamped it), while `SpliceTie.splice_law`
  requires the source image to match the spans'
  before-ranges exactly (`SpanOK`). The splice's output,
  however, never depends on the source's bytes inside the
  covered ranges — only on their sizes (the cursor
  arithmetic) and on the source's bytes in the gaps — so
  the law is re-proved here in the weakened form
  `splice_weak_law`: ordered spans whose after-ranges
  match the target off the stamp field, over a source
  agreeing with the target off the covered ranges and the
  stamp field, assemble to the target off the stamp field.
  The per-record step then goes through `diffSpansOK`
  below (the diff's spans are ordered, `SpanOK`-correct,
  and complete for the stamp-normalised after-image —
  SpliceTie's assembly facts for `diff_forward`,
  reassembled as one package), transferred to the
  weakened hypotheses by `weakSpanOK_of_spanOK`.

  ## Proof-engineering note

  SpliceTie states its byte facts over `ByteArray`, this
  module over `PageImage`; a `getElem!` equation carried
  across that boundary by `exact` or by a type ascription
  makes this toolchain's defeq check loop (the two
  elaborations pick different `GetElem?` instances), while
  `rw` transport and un-ascribed projections are fine.
  The proofs below are written accordingly (notably
  `redoEffect_span`, which takes `diffSpansOK`'s
  components by projection and rewrites with the coverage
  equation instead of ascribing it).
-/

import JomoDB.LogRecord
import Proofs.SpliceTie
import Proofs.WellFormed
import Proofs.P2Statement

namespace RedoCompose

open JomoDB SpliceTie

/-! ### The stamp field and off-stamp agreement -/

/-- A byte position lies off the page-LSN stamp field: the
stamp occupies bytes `[offPageLsn, +8)` of a page
image, and every other byte is content. This is exactly
the side condition of `Proofs.getElem!_storeU64_ne`. -/
def OffStamp (i : Nat) : Prop :=
  i < offPageLsn ∨ offPageLsn + 8 ≤ i

/-- Two byte arrays agree at every off-stamp position
below the first array's size. For page-sized images this
is "same content, possibly different stamp". -/
def AgreeOffStamp (x y : ByteArray) : Prop :=
  ∀ j, j < x.size → OffStamp j → x[j]! = y[j]!

theorem agreeOffStamp_refl (x : ByteArray) : AgreeOffStamp x x :=
  fun _ _ _ => rfl

/-- `setPageLsn` preserves the size (it is `storeU64` at
the stamp offset). -/
theorem size_setPageLsn (img : PageImage) (v : Lsn) :
    (TreePage.setPageLsn img v).size = img.size :=
  Proofs.size_storeU64 img _ v

/-- The stamp of a restamped page is the new stamp. -/
theorem pageLsnOf_setPageLsn (img : PageImage) (v : Lsn)
    (h : img.size = kPageSize) :
    TreePage.pageLsnOf (TreePage.setPageLsn img v) = v :=
  Proofs.loadU64_storeU64 img offPageLsn v (by
    have h1 : offPageLsn = 8 := rfl
    have h2 : kPageSize = 4096 := rfl
    omega)

/-- Restamping does not touch off-stamp bytes. (Proved by
rewriting with the byte lemma itself: checking the lemma
against a `setPageLsn`-headed goal by defeq is
pathologically slow in this toolchain, while `rw`'s
syntactic matching is not.) -/
theorem getElem!_setPageLsn_of_offStamp (img : PageImage)
    (v : Lsn) (j : Nat) (h : OffStamp j) :
    (TreePage.setPageLsn img v)[j]! = img[j]! := by
  have e : TreePage.setPageLsn img v
      = storeU64 img offPageLsn v := rfl
  rw [e, Proofs.getElem!_storeU64_ne img offPageLsn v j h]

/-- Off-stamp agreement is preserved by restamping the
left side. -/
theorem agreeOffStamp_setPageLsn (x y : ByteArray) (v : Lsn)
    (h : AgreeOffStamp x y) :
    AgreeOffStamp (TreePage.setPageLsn x v) y := by
  intro j hj hOff
  rw [size_setPageLsn] at hj
  rw [getElem!_setPageLsn_of_offStamp x v j hOff]
  exact h j hj hOff

/-! ### Bytes of an append -/

/-- A `ByteArray` byte is its data array's byte. -/
theorem getElem!_data (a : ByteArray) (j : Nat) :
    a[j]! = a.data[j]! := by
  by_cases hj : j < a.size
  · rw [getElem!_pos a j hj, ByteArray.getElem_eq_getElem_data,
      getElem!_pos a.data j hj]
  · rw [getElem!_neg a j hj, getElem!_neg a.data j hj]

/-- Byte `j` of an append: from the left part inside its
range, from the right part past it. -/
theorem getElem!_append (x y : ByteArray) (j : Nat) :
    (x ++ y)[j]! = if j < x.size then x[j]! else y[j - x.size]! := by
  rw [getElem!_data, getElem!_data, getElem!_data,
    ByteArray.data_append]
  by_cases hj : j < x.size
  · rw [if_pos hj]
    by_cases hj2 : j < (x.data ++ y.data).size
    · rw [getElem!_pos (x.data ++ y.data) j hj2,
        getElem!_pos x.data j hj]
      exact Array.getElem_append_left hj
    · exfalso
      apply hj2
      rw [Array.size_append]
      have hsx : x.data.size = x.size := rfl
      omega
  · rw [if_neg hj]
    by_cases hj2 : j < (x.data ++ y.data).size
    · have hy : j - x.size < y.size := by
        rw [Array.size_append] at hj2
        have hsx : x.data.size = x.size := rfl
        have hsy : y.data.size = y.size := rfl
        omega
      rw [getElem!_pos (x.data ++ y.data) j hj2,
        getElem!_pos y.data (j - x.size) hy]
      exact Array.getElem_append_right (Nat.le_of_not_lt hj)
    · have hy : ¬ j - x.size < y.size := by
        rw [Array.size_append] at hj2
        have hsx : x.data.size = x.size := rfl
        have hsy : y.data.size = y.size := rfl
        omega
      rw [getElem!_neg (x.data ++ y.data) j hj2,
        getElem!_neg y.data (j - x.size) hy]

/-! ### The weakened splice law

`SpanOK` (SpliceTie) asks the source image to match each
span's before-range byte for byte. Redo cannot promise
that: after an FPI install the fold's image carries the
installing record's stamp, not the chain image's, and a
coalesced span can cover the stamp field. What the splice
actually needs is only the spans' sizes and after-bytes,
plus agreement in the gaps — the weakened predicate and
law below. -/

/-- A span is weakly correct for target `T`: equal-length
overwrite, in-page, and its after-range holds `T`'s bytes
at every off-stamp position it covers. (No condition on
the before-range's bytes, and none on the source image.) -/
def WeakSpanOK (T : PageImage) (span : LogSpan) : Prop :=
  span.before.size = span.after.size ∧
  span.offset.toNat + span.before.size ≤ kPageSize ∧
  ∀ j, j < span.after.size → OffStamp (span.offset.toNat + j) →
    span.after[j]! = T[span.offset.toNat + j]!

/-- Ordered weakly-correct spans always splice (the
checked fold succeeds): the fold's failure conditions
are the ordering and the in-page bound, both given. -/
theorem spliceFrom_success' (img T : PageImage) :
    ∀ (spans : List LogSpan) (out : ByteArray) (cursor : Nat),
    SpansOrdered true spans cursor →
    (∀ span ∈ spans, WeakSpanOK T span) →
    ∃ out' cursor',
      spliceFrom img true spans out cursor
        = some (out', cursor') := by
  intro spans
  induction spans with
  | nil =>
    intro out cursor _ _
    exact ⟨out, cursor, rfl⟩
  | cons span rest ih =>
    intro out cursor hord hok
    cases hord with
    | cons h1 h2 =>
      have hokspan := hok span (by simp)
      have hfit := hokspan.2.1
      have hcheck : ¬ (span.offset.toNat < cursor ∨
          span.offset.toNat + span.before.size >
              kPageSize) := by
        omega
      have hfrom : spliceFrom img true (span :: rest) out cursor =
          spliceFrom img true rest
            ((out ++ img.extract cursor span.offset.toNat) ++
              span.after)
            (span.offset.toNat + span.before.size) := by
        simp only [spliceFrom, hcheck, ↓reduceIte]
      rw [hfrom]
      exact ih _ _ h2 (fun s hs => hok s (by simp [hs]))

/-- The assembly characterisation in weakened form: the
total assembly over ordered weakly-correct spans, started
from an output agreeing with `T` below the cursor, agrees
with `T` everywhere off the stamp field and is one page.
The coverage hypothesis is the gaps' share: positions at
or past the cursor covered by no span already hold `T`'s
bytes in the source. -/
theorem spliceBytesFrom_agree (img T : PageImage)
    (himg : img.size = kPageSize) :
    ∀ (spans : List LogSpan) (out : ByteArray) (cursor : Nat),
    out.size = cursor →
    (∀ j, j < cursor → OffStamp j → out[j]! = T[j]!) →
    cursor ≤ kPageSize →
    SpansOrdered true spans cursor →
    (∀ span ∈ spans, WeakSpanOK T span) →
    (∀ i, cursor ≤ i → i < kPageSize → OffStamp i →
      (∀ span ∈ spans, ¬ (span.offset.toNat ≤ i ∧
        i < span.offset.toNat + span.after.size)) →
      img[i]! = T[i]!) →
    AgreeOffStamp (spliceBytesFrom img true spans out cursor) T ∧
    (spliceBytesFrom img true spans out cursor).size
      = kPageSize := by
  intro spans
  induction spans with
  | nil =>
    intro out cursor houtsize houtbytes hcursor _ _ hcov
    have hnil : spliceBytesFrom img true [] out cursor
        = out ++ img.extract cursor img.size := rfl
    rw [hnil]
    have htail : (img.extract cursor img.size).size
        = img.size - cursor := by
      rw [ByteArray.size_extract, Nat.min_self]
    have hsize : (out ++ img.extract cursor img.size).size
        = kPageSize := by
      rw [ByteArray.size_append, htail, houtsize, himg]
      omega
    refine ⟨?_, hsize⟩
    intro j hj hOff
    rw [hsize] at hj
    by_cases hjc : j < cursor
    · rw [getElem!_append, if_pos (by rw [houtsize]; exact hjc)]
      exact houtbytes j hjc hOff
    · rw [getElem!_append, if_neg (by rw [houtsize]; exact hjc)]
      have e1 : (img.extract cursor img.size)[j - out.size]!
          = img[j]! := by
        have h := extract_getElem! img cursor img.size
          (j - out.size) (by omega) (by omega)
        rwa [show cursor + (j - out.size) = j by omega] at h
      rw [e1]
      exact hcov j (Nat.le_of_not_lt hjc) hj hOff
        (fun s hs => (List.not_mem_nil hs).elim)
  | cons span rest ih =>
    intro out cursor houtsize houtbytes hcursor hord hok hcov
    cases hord with
    | cons h1 h2 =>
      have hokspan := hok span (by simp)
      obtain ⟨hsz, hfit, hbytes⟩ := hokspan
      have hgap : (img.extract cursor span.offset.toNat).size
          = span.offset.toNat - cursor := by
        rw [ByteArray.size_extract,
          Nat.min_eq_left (by omega : span.offset.toNat ≤ img.size)]
      have hout'size : ((out ++ img.extract cursor span.offset.toNat) ++
            span.after).size
          = span.offset.toNat + span.before.size := by
        rw [ByteArray.size_append, ByteArray.size_append, hgap,
          houtsize]
        omega
      have hmidsize : (out ++ img.extract cursor span.offset.toNat).size
          = span.offset.toNat := by
        rw [ByteArray.size_append, hgap, houtsize]
        omega
      have hout'bytes : ∀ j, j < span.offset.toNat + span.before.size →
          OffStamp j →
          ((out ++ img.extract cursor span.offset.toNat) ++
            span.after)[j]! = T[j]! := by
        intro j hj hOff
        by_cases hjoff : j < span.offset.toNat
        · rw [getElem!_append,
            if_pos (by rw [hmidsize]; exact hjoff)]
          by_cases hjc : j < cursor
          · rw [getElem!_append,
              if_pos (by rw [houtsize]; exact hjc)]
            exact houtbytes j hjc hOff
          · rw [getElem!_append,
              if_neg (by rw [houtsize]; exact hjc)]
            have e1 : (img.extract cursor span.offset.toNat)[j - out.size]!
                = img[j]! := by
              have h := extract_getElem! img cursor span.offset.toNat
                (j - out.size) (by omega) (by omega)
              rwa [show cursor + (j - out.size) = j by omega] at h
            rw [e1]
            apply hcov j (Nat.le_of_not_lt hjc) (by omega) hOff
            intro s hs hrange
            cases hs with
            | head => omega
            | tail _ hmem =>
              have hle := spansOrdered_le true h2 s hmem
              omega
        · rw [getElem!_append,
            if_neg (by rw [hmidsize]; exact hjoff), hmidsize]
          have e2 : span.offset.toNat + (j - span.offset.toNat) = j := by
            omega
          have h := hbytes (j - span.offset.toNat) (by omega)
            (e2.symm ▸ hOff)
          rwa [e2] at h
      have hbytes' : spliceBytesFrom img true (span :: rest)
            out cursor =
          spliceBytesFrom img true rest
            ((out ++ img.extract cursor span.offset.toNat) ++
              span.after)
            (span.offset.toNat + span.before.size) := rfl
      rw [hbytes']
      apply ih _ _ hout'size hout'bytes (by omega) h2
        (fun s hs => hok s (by simp [hs]))
      intro i hi1 hi2 hOff hnin
      apply hcov i (by omega) hi2 hOff
      intro s hs hrange
      cases hs with
      | head =>
        have := hrange.2
        omega
      | tail _ hmem => exact hnin s hmem hrange

/-- The weakened splice law: ordered spans, weakly correct
for `T`, over a source agreeing with `T` at every
off-stamp position no span covers, splice successfully
to an image agreeing with `T` off the stamp field. -/
theorem splice_weak_law (img T : PageImage)
    (spansArr : Array LogSpan)
    (himg : img.size = kPageSize)
    (hord : SpansOrdered true spansArr.toList 0)
    (hok : ∀ span ∈ spansArr.toList, WeakSpanOK T span)
    (hcov : ∀ i, i < kPageSize → OffStamp i →
      (∀ span ∈ spansArr.toList, ¬ (span.offset.toNat ≤ i ∧
        i < span.offset.toNat + span.after.size)) →
      img[i]! = T[i]!) :
    ∃ A, spliceSpans img spansArr true = .ok A ∧
      AgreeOffStamp A T ∧ A.size = kPageSize := by
  obtain ⟨out', cursor', hfrom⟩ := spliceFrom_success' img T
    spansArr.toList ByteArray.empty 0 hord hok
  have hagree := spliceBytesFrom_agree img T himg
    spansArr.toList ByteArray.empty 0
    (by
      have he : ByteArray.empty.size = 0 := rfl
      exact he)
    (fun j hj => (Nat.not_lt_zero j hj).elim)
    (Nat.zero_le _)
    hord hok
    (fun i _ hi hOff hnin => hcov i hi hOff hnin)
  have hAsm : spliceBytesFrom img true spansArr.toList
        ByteArray.empty 0
      = out' ++ img.extract cursor' img.size :=
    spliceBytesFrom_of_spliceFrom img true spansArr.toList
      ByteArray.empty 0 out' cursor' hfrom
  rw [hAsm] at hagree
  have hmodel : spliceModel img spansArr.toList true
      = some (out' ++ img.extract cursor' img.size) := by
    unfold spliceModel
    rw [hfrom]
    dsimp only
    rw [if_pos hagree.2]
  refine ⟨out' ++ img.extract cursor' img.size, ?_,
    hagree.1, hagree.2⟩
  rw [spliceSpans_eq_model, hmodel]

/-! ### The diff's spans, transferred to the weakened law -/

/-- The producer's diff spans satisfy SpliceTie's
`DiffSpansOK` for the stamp-normalised after-image: the
assembly SpliceTie proved for `diff_forward`, reassembled
here as a standalone fact (the fallback case and the
outer-scan case of `diffPageSpans_eq`). -/
theorem diffSpansOK (b a : PageImage)
    (hb : b.size = kPageSize) (ha : a.size = kPageSize) :
    DiffSpansOK b (TreePage.setPageLsn a (TreePage.pageLsnOf b))
      kPageSize (diffPageSpans b a) := by
  have hnafter : (TreePage.setPageLsn a (TreePage.pageLsnOf b)).size
      = kPageSize := by
    show (storeU64 a _ _).size = kPageSize
    rw [Proofs.size_storeU64, ha]
  rw [diffPageSpans_eq]
  generalize hgen : (TreePage.setPageLsn a
    (TreePage.pageLsnOf b)) = nafter
  rw [hgen] at hnafter
  by_cases henc : (outerSpec (fun i => innerSpec b nafter
      (kPageSize - (i + 1)) (i + 1) i) b nafter kPageSize #[] 0).toList.foldl
      (fun acc span => acc + 6 + span.before.size + span.after.size) 0
      > 6 + 2 * kPageSize
  · rw [if_pos henc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact SpansOrdered.cons (Nat.zero_le _) (SpansOrdered.nil _)
    · intro s hs
      have hseq : s = ({ offset := 0, before := b, after := nafter } :
          LogSpan) := by simpa using hs
      subst hseq
      have e1 : ({ offset := 0, before := b, after := nafter } :
          LogSpan).offset.toNat = 0 := rfl
      show (0 : Nat) + b.size ≤ kPageSize
      omega
    · intro s hs
      have hseq : s = ({ offset := 0, before := b, after := nafter } :
          LogSpan) := by simpa using hs
      subst hseq
      exact fallback_spanOK b nafter hb hnafter
    · intro p hp hnin
      exfalso
      apply hnin ({ offset := 0, before := b, after := nafter } :
        LogSpan) (by simp)
      constructor
      · exact Nat.zero_le _
      · show p < ({ offset := 0, before := b, after := nafter } :
            LogSpan).offset.toNat + b.size
        have e1 : ({ offset := 0, before := b, after := nafter } :
            LogSpan).offset.toNat = 0 := rfl
        rw [e1, hb]
        exact hp
  · rw [if_neg henc]
    have hInit : DiffSpansOK b nafter 0 #[] :=
      ⟨SpansOrdered.nil 0,
        fun s hs => (List.not_mem_nil hs).elim,
        fun s hs => (List.not_mem_nil hs).elim,
        fun p hp => (Nat.not_lt_zero p hp).elim⟩
    have hok := outerSpec_ok b nafter hb hnafter
      kPageSize #[] 0 (Nat.le_refl _) (Nat.zero_le _) hInit
    exact hok

/-- A `SpanOK`-correct span (for the stamp-normalised
target) is weakly correct for the unnormalised target:
the only `SpanOK` component the weakened law drops is
the before-range byte equality, and the after-range
component transfers across the stamp field, which the
normalisation and the target agree off. -/
theorem weakSpanOK_of_spanOK (b a : PageImage)
    (ha : a.size = kPageSize) (span : LogSpan)
    (h : SpanOK b (TreePage.setPageLsn a (TreePage.pageLsnOf b))
      true span) :
    WeakSpanOK a span := by
  obtain ⟨h1, hfit, _hrep, hrepl⟩ := h
  have h1' : span.before.size = span.after.size := h1
  have hfit' : span.offset.toNat + span.before.size
      ≤ kPageSize := hfit
  have hrepl' : span.after
      = (TreePage.setPageLsn a (TreePage.pageLsnOf b)).extract
        span.offset.toNat
        (span.offset.toNat + span.after.size) := hrepl
  have hnafter : (TreePage.setPageLsn a (TreePage.pageLsnOf b)).size
      = kPageSize := by
    rw [size_setPageLsn]
    exact ha
  refine ⟨h1', hfit', ?_⟩
  intro j hj hOff
  rw [hrepl', extract_getElem! _ _ _ _ (by omega) (by omega),
    getElem!_setPageLsn_of_offStamp a (TreePage.pageLsnOf b)
      (span.offset.toNat + j) hOff]

/-! ### The redo fold and the semantic step relation -/

/-- The record kinds whose redo touches a page image at
all: span updates and CLRs (physiological span splices)
and the two full-page-image records. Mirrors the
implementation's `touchesPage`. -/
def touchesPage (r : LogRecord) : Bool :=
  decide (r.type = .update ∨ r.type = .clr ∨
    r.type = .pageImage ∨ r.type = .pageRewrite)

theorem touchesPage_eq_true {r : LogRecord} :
    touchesPage r = true ↔
      r.type = .update ∨ r.type = .clr ∨
      r.type = .pageImage ∨ r.type = .pageRewrite := by
  unfold touchesPage
  rw [decide_eq_true_eq]

/-- One record's ungated redo effect on one page image:
span records splice the record's spans forward (the tied
`spliceSpans`) and restamp; full-page-image records
install the carried image and restamp; every other kind
leaves the image unchanged. Failure of the splice is
`none`, as in the implementation (a prefix whose splice
fails does not arise from an encoder-produced log; the
fold then fails as a whole). This is `applyForward`
without the pageLSN gate; the gate is S4.4b's concern. -/
def redoEffect (ℓ : Lsn) (r : LogRecord) (img : PageImage) :
    Option PageImage :=
  if r.type = .update ∨ r.type = .clr then
    match spliceSpans img r.spans true with
    | .ok s => some (TreePage.setPageLsn s ℓ)
    | .error _ => none
  else if r.type = .pageImage ∨ r.type = .pageRewrite then
    some (TreePage.setPageLsn r.pageImage ℓ)
  else
    some img

theorem redoEffect_eq_span (ℓ : Lsn) (r : LogRecord)
    (F : PageImage) (ht : r.type = .update ∨ r.type = .clr) :
    redoEffect ℓ r F = match spliceSpans F r.spans true with
      | .ok s => some (TreePage.setPageLsn s ℓ)
      | .error _ => none := by
  unfold redoEffect
  rw [if_pos ht]

theorem redoEffect_eq_fpi (ℓ : Lsn) (r : LogRecord)
    (F : PageImage)
    (hns : ¬ (r.type = .update ∨ r.type = .clr))
    (ht : r.type = .pageImage ∨ r.type = .pageRewrite) :
    redoEffect ℓ r F = some (TreePage.setPageLsn r.pageImage ℓ) := by
  unfold redoEffect
  rw [if_neg hns, if_pos ht]

theorem redoEffect_eq_id (ℓ : Lsn) (r : LogRecord)
    (F : PageImage)
    (hns : ¬ (r.type = .update ∨ r.type = .clr))
    (hnf : ¬ (r.type = .pageImage ∨ r.type = .pageRewrite)) :
    redoEffect ℓ r F = some F := by
  unfold redoEffect
  rw [if_neg hns, if_neg hnf]

/-- A page store: the fold's state. Pages never touched
and never loaded are `none`; the composition law only
speaks about pages in the tracked set, which are always
present. -/
abbrev PageStore := PageId → Option PageImage

/-- One fold step: apply the record's effect at its own
page, leaving every other page unchanged. -/
def redoStep (r : LogRecord) (ℓ : Lsn) (σ : PageStore) :
    Option PageStore :=
  match σ r.pageId with
  | none => none
  | some img₀ =>
    match redoEffect ℓ r img₀ with
    | some img => some (fun q => if q = r.pageId then some img else σ q)
    | none => none

/-- The redo fold over a prefix, in list order. -/
def redoFold : List (Lsn × LogRecord) → PageStore → Option PageStore
  | [], σ => some σ
  | (ℓ, r) :: R, σ => redoStep r ℓ σ >>= redoFold R

theorem redoFold_cons (ℓ : Lsn) (r : LogRecord)
    (R : List (Lsn × LogRecord)) (σ : PageStore) :
    redoFold ((ℓ, r) :: R) σ
      = (redoStep r ℓ σ >>= redoFold R) := rfl

/-- What a successful step does to the store. -/
theorem redoStep_eq {r : LogRecord} {ℓ : Lsn}
    {σ σ₁ : PageStore} {img₀ img : PageImage}
    (hσ : σ r.pageId = some img₀)
    (heff : redoEffect ℓ r img₀ = some img)
    (h : redoStep r ℓ σ = some σ₁) :
    σ₁ = fun q => if q = r.pageId then some img else σ q := by
  have h2 : redoStep r ℓ σ
      = some (fun q => if q = r.pageId then some img else σ q) := by
    unfold redoStep
    simp only [hσ, heff]
  have h3 : (fun q => if q = r.pageId then some img else σ q)
      = σ₁ := Option.some.inj (h2.symm.trans h)
  exact h3.symm

/-- The semantic write effect of one record on one page,
stated against the chain images `b` (before) and `b'`
(after): a span record's spans are exactly the producer
diff from `b` to `b'`; a page-image record carries `b`
itself and leaves the chain at `b` (it re-bases the page;
later records' diffs build on it); a page-rewrite
carries `b'`; every other kind leaves the chain
unchanged. -/
def StepMatch (r : LogRecord) (b b' : PageImage) : Prop :=
  if r.type = .update ∨ r.type = .clr then
    r.spans = diffPageSpans b b'
  else if r.type = .pageImage then
    r.pageImage = b ∧ b' = b
  else if r.type = .pageRewrite then
    r.pageImage = b'
  else b' = b

theorem StepMatch.update {r : LogRecord} {b b' : PageImage}
    (h : StepMatch r b b')
    (ht : r.type = .update ∨ r.type = .clr) :
    r.spans = diffPageSpans b b' := by
  unfold StepMatch at h
  rw [if_pos ht] at h
  exact h

theorem StepMatch.pageImage {r : LogRecord} {b b' : PageImage}
    (h : StepMatch r b b') (ht : r.type = .pageImage) :
    r.pageImage = b ∧ b' = b := by
  unfold StepMatch at h
  rw [if_neg (by rintro (h1 | h1) <;> rw [h1] at ht <;> simp at ht),
    if_pos ht] at h
  exact h

theorem StepMatch.pageRewrite {r : LogRecord} {b b' : PageImage}
    (h : StepMatch r b b') (ht : r.type = .pageRewrite) :
    r.pageImage = b' := by
  unfold StepMatch at h
  rw [if_neg (by rintro (h1 | h1) <;> rw [h1] at ht <;> simp at ht),
    if_neg (by intro h1; rw [h1] at ht; simp at ht),
    if_pos ht] at h
  exact h

theorem StepMatch.other {r : LogRecord} {b b' : PageImage}
    (h : StepMatch r b b')
    (hns : ¬ (r.type = .update ∨ r.type = .clr))
    (hnf : ¬ (r.type = .pageImage ∨ r.type = .pageRewrite)) :
    b' = b := by
  have hnpi : r.type ≠ .pageImage :=
    fun he => hnf (Or.inl he)
  have hnpr : r.type ≠ .pageRewrite :=
    fun he => hnf (Or.inr he)
  unfold StepMatch at h
  rw [if_neg hns, if_neg hnpi, if_neg hnpr] at h
  exact h

/-- A record touches page `p` when it is a touching kind
addressed at `p`. -/
abbrev Touching (r : LogRecord) (p : PageId) : Prop :=
  touchesPage r = true ∧ r.pageId = p

/-- The semantic write effect of a whole prefix on one
page, as a chain of per-record steps from the page's
initial semantic image to its final one. Records not
touching the page are skipped; touching records step by
`StepMatch`, through page-sized intermediate images. -/
inductive MatchesFrom (p : PageId) :
    PageImage → List (Lsn × LogRecord) → PageImage → Prop where
  | nil {b : PageImage} : MatchesFrom p b [] b
  | skip {b b' : PageImage} {ℓ : Lsn} {r : LogRecord}
      {R : List (Lsn × LogRecord)}
      (hskip : ¬ Touching r p) (h : MatchesFrom p b R b') :
      MatchesFrom p b ((ℓ, r) :: R) b'
  | touch {b bmid b' : PageImage} {ℓ : Lsn} {r : LogRecord}
      {R : List (Lsn × LogRecord)}
      (ht : Touching r p) (hm : StepMatch r b bmid)
      (hsz : bmid.size = kPageSize)
      (h : MatchesFrom p bmid R b') :
      MatchesFrom p b ((ℓ, r) :: R) b'

theorem MatchesFrom.cons_cases {p : PageId} {b b' : PageImage}
    {ℓ : Lsn} {r : LogRecord} {R : List (Lsn × LogRecord)}
    (h : MatchesFrom p b ((ℓ, r) :: R) b') :
    (¬ Touching r p ∧ MatchesFrom p b R b') ∨
    (∃ bmid, Touching r p ∧ StepMatch r b bmid ∧
      bmid.size = kPageSize ∧ MatchesFrom p bmid R b') := by
  cases h with
  | skip hs hm => exact Or.inl ⟨hs, hm⟩
  | touch ht hm hsz hm' => exact Or.inr ⟨_, ht, hm, hsz, hm'⟩

/-- The LSN of the last record in the prefix that touches
page `p`, if any: the stamp the fold leaves on the page. -/
def lastTouchLsn (p : PageId) :
    List (Lsn × LogRecord) → Option Lsn
  | [] => none
  | (ℓ, r) :: R =>
    match lastTouchLsn p R with
    | some ℓ' => some ℓ'
    | none => if Touching r p then some ℓ else none

theorem lastTouchLsn_cons_some {p : PageId} {ℓ : Lsn}
    {r : LogRecord} {R : List (Lsn × LogRecord)} {ℓ' : Lsn}
    (h : lastTouchLsn p R = some ℓ') :
    lastTouchLsn p ((ℓ, r) :: R) = some ℓ' := by
  unfold lastTouchLsn
  rw [h]

theorem lastTouchLsn_cons_none_touch {p : PageId} {ℓ : Lsn}
    {r : LogRecord} {R : List (Lsn × LogRecord)}
    (h : lastTouchLsn p R = none) (ht : Touching r p) :
    lastTouchLsn p ((ℓ, r) :: R) = some ℓ := by
  unfold lastTouchLsn
  rw [h, if_pos ht]

theorem lastTouchLsn_cons_none_skip {p : PageId} {ℓ : Lsn}
    {r : LogRecord} {R : List (Lsn × LogRecord)}
    (h : lastTouchLsn p R = none) (ht : ¬ Touching r p) :
    lastTouchLsn p ((ℓ, r) :: R) = none := by
  unfold lastTouchLsn
  rw [h, if_neg ht]

/-! ### Per-record step lemmas -/

/-- The span step: if the fold's current image for a page
agrees off-stamp with the semantic before-image and the
record's spans are the producer diff to the semantic
after-image, the record's redo effect produces an image
agreeing off-stamp with the after-image, page-sized,
stamped with the record's LSN. The chain image the fold
starts from may carry any stamp (its off-stamp bytes are
what the splice reads), which is exactly the weakening
`AgreeOffStamp` records. -/
theorem redoEffect_span (F b a : PageImage) (ℓ : Lsn)
    (r : LogRecord)
    (hF : F.size = kPageSize) (hb : b.size = kPageSize)
    (ha : a.size = kPageSize)
    (hAgree : AgreeOffStamp F b)
    (htype : r.type = .update ∨ r.type = .clr)
    (hspans : r.spans = diffPageSpans b a) :
    ∃ A, redoEffect ℓ r F = some A ∧ AgreeOffStamp A a ∧
      A.size = kPageSize ∧ TreePage.pageLsnOf A = ℓ := by
  have hD := diffSpansOK b a hb ha
  have hord := hD.1
  have hspansOK := hD.2.2.1
  have hcovD := hD.2.2.2
  have hord' : SpansOrdered true r.spans.toList 0 := by
    rw [hspans]; exact hord
  have hok' : ∀ span ∈ r.spans.toList, WeakSpanOK a span := by
    intro span hspan
    rw [hspans] at hspan
    exact weakSpanOK_of_spanOK b a ha span (hspansOK span hspan)
  have hcov' : ∀ i, i < kPageSize → OffStamp i →
      (∀ s ∈ r.spans.toList, ¬ (s.offset.toNat ≤ i ∧
        i < s.offset.toNat + s.after.size)) → F[i]! = a[i]! := by
    intro i hi hOff hnin
    have e1 : F[i]! = b[i]! := hAgree i (by rw [hF]; exact hi) hOff
    have hnot : ∀ s ∈ (diffPageSpans b a).toList,
        ¬ (s.offset.toNat ≤ i ∧
          i < s.offset.toNat + s.before.size) := by
      intro s hs hrange
      apply hnin s (by rw [hspans]; exact hs)
      have h1' : s.before.size = s.after.size := (hspansOK s hs).1
      exact ⟨hrange.1, by omega⟩
    have e2 := (hcovD i hi hnot).symm
    have e3 := getElem!_setPageLsn_of_offStamp a
      (TreePage.pageLsnOf b) i hOff
    rw [e1, e2, e3]
  obtain ⟨A₀, hA₀, hAgree₀, hA₀size⟩ :=
    splice_weak_law F a r.spans hF hord' hok' hcov'
  refine ⟨TreePage.setPageLsn A₀ ℓ, ?_, ?_, ?_, ?_⟩
  · rw [redoEffect_eq_span ℓ r F htype, hA₀]
  · exact agreeOffStamp_setPageLsn A₀ a ℓ hAgree₀
  · rw [size_setPageLsn]; exact hA₀size
  · exact pageLsnOf_setPageLsn A₀ ℓ hA₀size

/-- The full-page-image step: installing the carried
image (a page-image record re-bases the page at its
before-image; a page-rewrite installs its after-image)
and restamping agrees off-stamp with the semantic
after-image, by the definition of `StepMatch` for these
kinds. -/
theorem redoEffect_fpi (F b b' : PageImage) (ℓ : Lsn)
    (r : LogRecord)
    (hb : b.size = kPageSize) (hb' : b'.size = kPageSize)
    (htype : r.type = .pageImage ∨ r.type = .pageRewrite)
    (hmatch : StepMatch r b b') :
    ∃ A, redoEffect ℓ r F = some A ∧ AgreeOffStamp A b' ∧
      A.size = kPageSize ∧ TreePage.pageLsnOf A = ℓ := by
  have hns : ¬ (r.type = .update ∨ r.type = .clr) := by
    rcases htype with ht | ht <;>
      rintro (h | h) <;> rw [h] at ht <;> simp at ht
  rcases htype with ht | ht
  · obtain ⟨himg, hb'b⟩ := StepMatch.pageImage hmatch ht
    refine ⟨TreePage.setPageLsn r.pageImage ℓ, ?_, ?_, ?_, ?_⟩
    · exact redoEffect_eq_fpi ℓ r F hns (Or.inl ht)
    · rw [himg, hb'b]
      exact agreeOffStamp_setPageLsn b b ℓ (agreeOffStamp_refl b)
    · rw [size_setPageLsn, himg]; exact hb
    · apply pageLsnOf_setPageLsn
      rw [himg]; exact hb
  · have himg : r.pageImage = b' := StepMatch.pageRewrite hmatch ht
    refine ⟨TreePage.setPageLsn r.pageImage ℓ, ?_, ?_, ?_, ?_⟩
    · exact redoEffect_eq_fpi ℓ r F hns (Or.inr ht)
    · rw [himg]
      exact agreeOffStamp_setPageLsn b' b' ℓ (agreeOffStamp_refl b')
    · rw [size_setPageLsn, himg]; exact hb'
    · apply pageLsnOf_setPageLsn
      rw [himg]; exact hb'

/-- If a step succeeds and the record's effect on its
page's current image is `some A`, the stepped store
holds `some A` at the record's page. -/
theorem redoStep_at_page {r : LogRecord} {ℓ : Lsn}
    {σ σ₁ : PageStore} {img₀ A : PageImage}
    (hstep : redoStep r ℓ σ = some σ₁)
    (hσ : σ r.pageId = some img₀)
    (heff : redoEffect ℓ r img₀ = some A) :
    σ₁ r.pageId = some A := by
  have hfun := redoStep_eq hσ heff hstep
  rw [hfun]
  show (if r.pageId = r.pageId then some A else σ r.pageId)
    = some A
  rw [if_pos rfl]

/-- A step at a record that does not touch page `p`
leaves `p`'s entry unchanged: at other pages by the
step's definition, and at the record's own page because
a non-touching kind's effect is the identity (the
presence hypothesis of the main theorem is what makes
the own-page case arise only for touching records of
later positions; here the record itself does not touch
`p`, so if `p` is its page its kind is non-touching). -/
theorem redoStep_eq_of_not_touching {r : LogRecord} {ℓ : Lsn}
    {σ σ₁ : PageStore} {p : PageId}
    (h : redoStep r ℓ σ = some σ₁) (hnt : ¬ Touching r p) :
    σ₁ p = σ p := by
  by_cases hσ : ∃ img₀, σ r.pageId = some img₀
  · obtain ⟨img₀, himg₀⟩ := hσ
    by_cases heff : ∃ img, redoEffect ℓ r img₀ = some img
    · obtain ⟨img, himg⟩ := heff
      have hσ₁ := redoStep_eq himg₀ himg h
      by_cases hp : p = r.pageId
      · subst hp
        have htf : touchesPage r = false := by
          cases hb : touchesPage r with
          | false => rfl
          | true => exact absurd ⟨hb, rfl⟩ hnt
        have hnd : ¬ (r.type = .update ∨ r.type = .clr ∨
            r.type = .pageImage ∨ r.type = .pageRewrite) := by
          intro hd
          have htrue : touchesPage r = true :=
            touchesPage_eq_true.mpr hd
          rw [htf] at htrue
          exact Bool.noConfusion htrue
        have hid : redoEffect ℓ r img₀ = some img₀ :=
          redoEffect_eq_id ℓ r img₀
            (fun hc => hnd (hc.elim (fun h => Or.inl h)
              (fun h => Or.inr (Or.inl h))))
            (fun hc => hnd (hc.elim
              (fun h => Or.inr (Or.inr (Or.inl h)))
              (fun h => Or.inr (Or.inr (Or.inr h)))))
        rw [hid] at himg
        have himg' : img = img₀ := (Option.some.inj himg).symm
        rw [hσ₁]
        show (if r.pageId = r.pageId then some img
          else σ r.pageId) = σ r.pageId
        rw [if_pos rfl, himg']
        exact himg₀.symm
      · rw [hσ₁]
        show (if p = r.pageId then some img else σ p) = σ p
        rw [if_neg hp]
    · have hnone : redoEffect ℓ r img₀ = none := by
        cases he : redoEffect ℓ r img₀ with
        | none => rfl
        | some img => exact absurd ⟨img, he⟩ heff
      have h2 : redoStep r ℓ σ = none := by
        unfold redoStep
        simp only [himg₀, hnone]
      rw [h2] at h
      cases h
  · have hnone : σ r.pageId = none := by
      cases he : σ r.pageId with
      | none => rfl
      | some img₀ => exact absurd ⟨img₀, he⟩ hσ
    have h2 : redoStep r ℓ σ = none := by
      unfold redoStep
      simp only [hnone]
    rw [h2] at h
    cases h

/-- One fold step at a touching record, against the
record's semantic step: the stepped store holds, at the
page, an image agreeing off-stamp with the semantic
after-image, page-sized, stamped with the record's
LSN. -/
theorem redoStep_touch {r : LogRecord} {ℓ : Lsn}
    {σ σ₁ : PageStore} {p : PageId} {img₀ b bmid : PageImage}
    (hstep : redoStep r ℓ σ = some σ₁)
    (hσp : σ p = some img₀)
    (himg₀ : img₀.size = kPageSize)
    (hAg : AgreeOffStamp img₀ b)
    (hb : b.size = kPageSize) (hbmid : bmid.size = kPageSize)
    (ht : Touching r p) (hsm : StepMatch r b bmid) :
    ∃ A, σ₁ p = some A ∧ AgreeOffStamp A bmid ∧
      A.size = kPageSize ∧ TreePage.pageLsnOf A = ℓ := by
  have hσp' : σ r.pageId = some img₀ := by
    rw [ht.2]; exact hσp
  by_cases hspan : r.type = .update ∨ r.type = .clr
  · obtain ⟨A, hAeff, hAAg, hAsz, hAstamp⟩ :=
      redoEffect_span img₀ b bmid ℓ r himg₀ hb hbmid hAg hspan
        (StepMatch.update hsm hspan)
    refine ⟨A, ?_, hAAg, hAsz, hAstamp⟩
    have h1 := redoStep_at_page hstep hσp' hAeff
    rwa [ht.2] at h1
  · by_cases hfpi : r.type = .pageImage ∨ r.type = .pageRewrite
    · obtain ⟨A, hAeff, hAAg, hAsz, hAstamp⟩ :=
        redoEffect_fpi img₀ b bmid ℓ r hb hbmid hfpi hsm
      refine ⟨A, ?_, hAAg, hAsz, hAstamp⟩
      have h1 := redoStep_at_page hstep hσp' hAeff
      rwa [ht.2] at h1
    · exfalso
      have htf : touchesPage r = true := ht.1
      rw [touchesPage_eq_true] at htf
      rcases htf with h | h | h | h
      · exact hspan (Or.inl h)
      · exact hspan (Or.inr h)
      · exact hfpi (Or.inl h)
      · exact hfpi (Or.inr h)

/-! ### The composition law -/

/-- **The redo composition law (S4.4a, §6.2.5).** Fix a
page `p`, an initial store `σ` holding a page-sized
image `img₀` at `p`, and a semantic chain for `p` over
the prefix `R`: a page-sized image `b` agreeing with
`img₀` off the stamp field, stepped record by record
(`MatchesFrom`) to a final semantic image `z`. If the
redo fold over `R` succeeds from `σ`, then at `p` it
produces an image `img'` that

- agrees with `z` at every off-stamp byte — the fold of
  the per-record physiological effects is the semantic
  write effect of the prefix, up to the stamp field;
- is page-sized;
- carries, in its stamp field, the LSN of the last
  record of `R` touching `p` — or is `img₀` unchanged
  when no record touches `p`.

The statement is per page; the fold is shared, so it
holds for every page simultaneously with the same
`σ'`. The stamp-field qualification is necessary, not a
weakening for convenience: a trailing page-image record
leaves the execution image carrying its older stamp
while the fold installs the carried image restamped
with the record's LSN, so exact equality of the final
images is false in general (see the module header). -/
theorem redoFold_composition :
    ∀ (R : List (Lsn × LogRecord)) (σ σ' : PageStore)
      (p : PageId) (img₀ b z : PageImage),
      σ p = some img₀ → img₀.size = kPageSize →
      AgreeOffStamp img₀ b → b.size = kPageSize →
      MatchesFrom p b R z →
      redoFold R σ = some σ' →
      ∃ img', σ' p = some img' ∧ AgreeOffStamp img' z ∧
        (match lastTouchLsn p R with
         | some ℓ => TreePage.pageLsnOf img' = ℓ
         | none => img' = img₀) ∧
        img'.size = kPageSize := by
  intro R
  induction R with
  | nil =>
    intro σ σ' p img₀ b z hσp himg₀ hAg hb hm hfold
    cases hm
    have hσ' : σ' = σ :=
      (Option.some.inj (show some σ = some σ' from hfold)).symm
    exact ⟨img₀, by rw [hσ']; exact hσp, hAg, rfl, himg₀⟩
  | cons lr R ih =>
    obtain ⟨ℓ, r⟩ := lr
    intro σ σ' p img₀ b z hσp himg₀ hAg hb hm hfold
    rw [redoFold_cons] at hfold
    cases hstepE : redoStep r ℓ σ with
    | none =>
      rw [hstepE] at hfold
      cases hfold
    | some σ₁ =>
      rw [hstepE] at hfold
      have hfold' : redoFold R σ₁ = some σ' := hfold
      rcases MatchesFrom.cons_cases hm with ⟨hskip, hm'⟩ |
        ⟨bmid, ht, hsm, hszm, hm'⟩
      · have hσ₁p : σ₁ p = σ p :=
          redoStep_eq_of_not_touching hstepE hskip
        obtain ⟨img', hσ'p, hAg', hstamp, hsz⟩ :=
          ih σ₁ σ' p img₀ b z (by rw [hσ₁p]; exact hσp)
            himg₀ hAg hb hm' hfold'
        refine ⟨img', hσ'p, hAg', ?_, hsz⟩
        cases hL : lastTouchLsn p R with
        | some ℓ' =>
          rw [lastTouchLsn_cons_some hL]
          rwa [hL] at hstamp
        | none =>
          rw [lastTouchLsn_cons_none_skip hL hskip]
          rwa [hL] at hstamp
      · obtain ⟨A, hσ₁pA, hAAg, hAsz, hAstamp⟩ :=
          redoStep_touch hstepE hσp himg₀ hAg hb hszm ht hsm
        obtain ⟨img', hσ'p, hAg', hstamp, hsz⟩ :=
          ih σ₁ σ' p A bmid z hσ₁pA hAsz hAAg hszm hm' hfold'
        refine ⟨img', hσ'p, hAg', ?_, hsz⟩
        cases hL : lastTouchLsn p R with
        | some ℓ' =>
          rw [lastTouchLsn_cons_some hL]
          rwa [hL] at hstamp
        | none =>
          rw [lastTouchLsn_cons_none_touch hL ht]
          have hstamp' : img' = A := by
            rw [hL] at hstamp
            exact hstamp
          rw [hstamp']
          exact hAstamp

end RedoCompose
