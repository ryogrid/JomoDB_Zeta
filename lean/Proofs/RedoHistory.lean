/-
  RedoHistory — redo = repeat history (PROOF-PLAN.md
  §6.2 item 5, second half; TODO-PROOF.md S4.4b).

  §6.2.5's second half: the **gated** application of the
  valid prefix to the durable pages yields the pages the
  execution produced at the prefix end. The gated pass is
  the implementation's redo driver (`Recovery.lean`):
  scan the prefix, and for each record apply it to its
  page only when the record's LSN exceeds the page's
  current stamp — `applyForward`'s pageLSN test for span
  records, `installPageImage`'s identical test for the
  full-page-image records — with the scan for each page
  starting at the page's DPT recLSN (the driver's
  per-page `item.lsn < recLsn` skip, on top of the scan
  from `redoStartLsn`).

  ## The two sides, and which equality holds

  - **Execution side.** The pages the execution produced
    at the prefix end are the writer's own physiological
    page images: the *ungated* fold of S4.4a
    (`RedoCompose.redoFold`) started from the semantic
    chain's initial image `b`. By S4.4a that fold agrees
    with the chain's final image `z` off the stamp field
    and is stamped with the last touching record's LSN.
  - **Recovery side.** The gated fold defined here
    (`gatedFold`), started from the durable store. The
    durable page `d` of a tracked page `p` is tied to the
    chain by the **durable-cut package**: the prefix
    splits as `R₁ ++ R₂` with chain `b → b₁ → z`, `d`
    agrees with the cut image `b₁` off the stamp field,
    every touching record of `R₁` has LSN `≤ pageLsnOf d`
    (already reflected in `d` — the gate must skip it),
    every touching record of `R₂` has LSN
    `> pageLsnOf d` (not yet reflected — the gate must
    admit it), and `d`'s stamp is exactly the last
    touching LSN of `R₁` (or `b`'s stamp when `R₁`
    touches nothing). This package is the write-back
    discipline of the writer protocol (a write-back
    captures the in-memory page, whose stamp is the last
    applied record's LSN); discharging it from the
    writer-side invariants is S4.1/S4.6 territory — here
    it is the hypothesis, stated exactly.

  **The equality that holds is exact equality** of the
  two folds' final images at `p`
  (`redo_repeat_history`). This is stronger than
  S4.4a's off-stamp form, and the gate is precisely what
  buys it: phase 1 (the records of `R₁`) leaves the
  gated fold at `d`, while the ungated fold reaches an
  image `u₁` that agrees with `b₁` off-stamp and — by
  the stamp package — carries the *same* stamp as `d`;
  two page-sized images agreeing off-stamp with equal
  stamps are equal (`eq_of_agreeOffStamp_of_pageLsnOf_eq`
  below), so `d = u₁` on the nose. From there (phase 2)
  both folds hold the same image at `p`, the gate stays
  open (LSNs increase, each applied record restamps to
  its own LSN, which the next record exceeds), and the
  gated effect *is* the ungated effect at every step.
  The trailing-PageImage discrepancy of S4.4a does not
  arise between the two folds: both install and restamp
  it identically. The content corollary
  (`redo_repeat_history_content`) restates the result
  against the semantic chain: the recovered page agrees
  with `z` off-stamp, with the stamp law.

  ## The recLSN bridge

  The driver's per-page recLSN skip is justified by
  `gatedFold_from_recLsn`: with `ρ` the page's true DPT
  entry (S4.3: the first touching record's position),
  the gated fold over the whole tagged prefix and the
  gated fold over the suffix from `ρ` — both from the
  durable store — agree at `p`, exactly. Records below
  `ρ` do not touch `p` in the analysis sense (S4.3's
  first-touch characterisation); the only head records
  the physiological fold can even restamp are spanless
  CLRs, whose effect is stamp-only, and the record at
  `ρ` itself is a genuine touch that both runs apply,
  after which the runs coincide at `p`. The bridge
  carries the same durable-cut package (over the tagged
  prefix) plus the counter premise `R'.length < 2^64`
  (positions are read as 64-bit LSNs; counter overflow
  is a granted exclusion of the premise set).

  ## Scope notes

  Tracked pages are present in both stores
  (`σ p = some _`), as in S4.4a: the fold's `none` case
  (a page absent from the store) is the torn/missing
  page whose only rescue is an FPI `loadImage` install;
  that path's content is the carried image — the same
  `StepMatch` FPI step — but it is not modelled here.
  The gated effect mirrors `applyForward` /
  `installPageImage` on a *fetched* page: skip iff
  `pageLsnOf img ≥ ℓ`, else the S4.4a effect.
-/

import Proofs.RedoCompose
import Proofs.Analysis

namespace RedoHistory

open JomoDB SpliceTie RedoCompose

/-! ### Byte extensionality and the stamp field

Two page-sized images that agree at every off-stamp
byte and carry the same pageLSN stamp are equal: the
stamp field's eight bytes are the stamp's own bytes,
extracted here through the `loadU64`/`loadU32`/
`loadU16` join decomposition (the `Proofs` join
lemmas), so no byte of a page image is unaccounted
for. -/

/-- ByteArrays are equal when they have the same size
and the same byte at every in-range position. -/
theorem byteArray_eq_of_getElem! {x y : ByteArray}
    (hsize : x.size = y.size)
    (h : ∀ j, j < x.size → x[j]! = y[j]!) : x = y := by
  apply ByteArray.ext
  apply Array.ext
  · exact hsize
  · intro i hi1 hi2
    have h2 := h i hi1
    rwa [getElem!_data, getElem!_data,
      getElem!_pos x.data i hi1, getElem!_pos y.data i hi2] at h2

/-- Equal `loadU64`s at the stamp offset have equal
`loadU32` halves. -/
theorem loadU32_eq_of_loadU64_eq {x y : ByteArray}
    (h : loadU64 x 8 = loadU64 y 8) :
    loadU32 x 8 = loadU32 y 8 ∧ loadU32 x 12 = loadU32 y 12 := by
  have h' : (loadU32 x 8).toUInt64
        ||| ((loadU32 x 12).toUInt64 <<< 32)
      = (loadU32 y 8).toUInt64
        ||| ((loadU32 y 12).toUInt64 <<< 32) := h
  constructor
  · have hc := congrArg UInt64.toUInt32 h'
    rwa [Proofs.u64_join_lo, Proofs.u64_join_lo] at hc
  · have hc := congrArg (fun v : UInt64 => (v >>> 32).toUInt32) h'
    rwa [Proofs.u64_join_hi, Proofs.u64_join_hi] at hc

/-- Equal `loadU32`s have equal `loadU16` halves. -/
theorem loadU16_eq_of_loadU32_eq {x y : ByteArray} {off : Nat}
    (h : loadU32 x off = loadU32 y off) :
    loadU16 x off = loadU16 y off ∧
    loadU16 x (off + 2) = loadU16 y (off + 2) := by
  have h' : (loadU16 x off).toUInt32
        ||| ((loadU16 x (off + 2)).toUInt32 <<< 16)
      = (loadU16 y off).toUInt32
        ||| ((loadU16 y (off + 2)).toUInt32 <<< 16) := h
  constructor
  · have hc := congrArg UInt32.toUInt16 h'
    rwa [Proofs.u32_join_lo, Proofs.u32_join_lo] at hc
  · have hc := congrArg (fun v : UInt32 => (v >>> 16).toUInt16) h'
    rwa [Proofs.u32_join_hi, Proofs.u32_join_hi] at hc

/-- Equal `loadU16`s at `off` have equal bytes at `off`
and at `off + 1`. -/
theorem getElem!_eq_of_loadU16_eq {x y : ByteArray} {off : Nat}
    (h : loadU16 x off = loadU16 y off) :
    x[off]! = y[off]! ∧ x[off + 1]! = y[off + 1]! := by
  have h' : x[off]!.toUInt16 ||| (x[off + 1]!.toUInt16 <<< 8)
      = y[off]!.toUInt16 ||| (y[off + 1]!.toUInt16 <<< 8) := h
  constructor
  · have hc := congrArg UInt16.toUInt8 h'
    rwa [Proofs.u16_join_lo, Proofs.u16_join_lo] at hc
  · have hc := congrArg (fun v : UInt16 => (v >>> 8).toUInt8) h'
    rwa [Proofs.u16_join_hi, Proofs.u16_join_hi] at hc

/-- **Stamp extensionality.** Page-sized images
agreeing off the stamp field with equal stamps are
equal — the stamp field is eight bytes, each one a
byte of the stamp value itself (recovered slot by
slot through the load decomposition above). -/
theorem eq_of_agreeOffStamp_of_pageLsnOf_eq {x y : PageImage}
    (hAg : AgreeOffStamp x y) (hx : x.size = kPageSize)
    (hy : y.size = kPageSize)
    (hstamp : TreePage.pageLsnOf x = TreePage.pageLsnOf y) :
    x = y := by
  have h64 : loadU64 x 8 = loadU64 y 8 := hstamp
  obtain ⟨h32a, h32b⟩ := loadU32_eq_of_loadU64_eq h64
  obtain ⟨h16a, h16b⟩ := loadU16_eq_of_loadU32_eq h32a
  obtain ⟨h16c, h16d⟩ := loadU16_eq_of_loadU32_eq h32b
  obtain ⟨h8a, h8b⟩ := getElem!_eq_of_loadU16_eq h16a
  obtain ⟨h10a, h10b⟩ := getElem!_eq_of_loadU16_eq h16b
  obtain ⟨h12a, h12b⟩ := getElem!_eq_of_loadU16_eq h16c
  obtain ⟨h14a, h14b⟩ := getElem!_eq_of_loadU16_eq h16d
  apply byteArray_eq_of_getElem! (by rw [hx, hy])
  intro j hj
  by_cases hOff : OffStamp j
  · exact hAg j hj hOff
  · have hj8 : 8 ≤ j ∧ j < 16 := by
      have h8 : offPageLsn = 8 := rfl
      unfold OffStamp at hOff
      omega
    have hjj : j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12
        ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
    rcases hjj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h8a
    · exact h8b
    · exact h10a
    · exact h10b
    · exact h12a
    · exact h12b
    · exact h14a
    · exact h14b

/-! ### Agreement algebra (page-sized images) -/

/-- Off-stamp agreement is symmetric between
page-sized images. -/
theorem agreeOffStamp_symm {x y : ByteArray}
    (h : AgreeOffStamp x y) (hx : x.size = kPageSize)
    (hy : y.size = kPageSize) : AgreeOffStamp y x := by
  intro j hj hOff
  have hjx : j < x.size := by rw [hx, ← hy]; exact hj
  exact (h j hjx hOff).symm

/-- Off-stamp agreement is transitive between
page-sized images. -/
theorem agreeOffStamp_trans {x y z : ByteArray}
    (h1 : AgreeOffStamp x y) (h2 : AgreeOffStamp y z)
    (hx : x.size = kPageSize) (hy : y.size = kPageSize) :
    AgreeOffStamp x z := by
  intro j hj hOff
  have hjy : j < y.size := by rw [hy, ← hx]; exact hj
  rw [h1 j hj hOff]
  exact h2 j hjy hOff

/-! ### The empty splice and the empty diff -/

/-- Splicing no spans is the identity (the assembly is
the page itself, and the size check passes). -/
theorem spliceSpans_empty (img : PageImage)
    (h : img.size = kPageSize) :
    spliceSpans img #[] true = .ok img :=
  splice_law img img #[] true h h
    (by rw [Array.toList_empty]; exact SpansOrdered.nil 0)
    (fun s hs => by
      rw [Array.toList_empty] at hs
      exact (List.not_mem_nil hs).elim)
    (fun _ _ _ => rfl)

/-- A span record whose spans are empty — a spanless
CLR, the dummy/fallback shape — steps the semantic
chain to an image agreeing with the before-image off
the stamp field: its spans are the producer diff, the
empty diff's assembly is the before-image itself, and
`diff_forward` fixes the after-image's restamping. -/
theorem agree_of_stepMatch_empty {r : LogRecord}
    {b b' : PageImage} (hm : StepMatch r b b')
    (ht : r.type = .update ∨ r.type = .clr)
    (hspans : r.spans = #[]) (hb : b.size = kPageSize)
    (hb' : b'.size = kPageSize) : AgreeOffStamp b b' := by
  have hdiff : diffPageSpans b b' = #[] := by
    have h := StepMatch.update hm ht
    rw [hspans] at h
    exact h.symm
  have hf := diff_forward b b' hb hb'
  rw [hdiff, spliceSpans_empty b hb] at hf
  have hEq : b = TreePage.setPageLsn b' (TreePage.pageLsnOf b) := by
    rw [Except.ok.injEq] at hf
    exact hf
  rw [hEq]
  exact agreeOffStamp_setPageLsn b' b' _
    (agreeOffStamp_refl b')

/-! ### The gated pass

`gatedEffect` is `applyForward` / `installPageImage`'s
effect on a fetched page: the pageLSN gate first (skip
— the identity — when the page's stamp is already at
or past the record), else S4.4a's ungated effect. The
step and fold mirror `redoStep` / `redoFold` exactly,
so the two folds differ only in the gate. -/

/-- One record's gated redo effect on one page image:
if the page's stamp is already at or past the record's
LSN the record is skipped; otherwise the ungated
effect of S4.4a applies. -/
def gatedEffect (ℓ : Lsn) (r : LogRecord) (img : PageImage) :
    Option PageImage :=
  if TreePage.pageLsnOf img < ℓ then redoEffect ℓ r img
  else some img

theorem gatedEffect_of_gate_open (ℓ : Lsn) (r : LogRecord)
    (img : PageImage) (h : TreePage.pageLsnOf img < ℓ) :
    gatedEffect ℓ r img = redoEffect ℓ r img := by
  unfold gatedEffect
  rw [if_pos h]

theorem gatedEffect_of_gate_closed (ℓ : Lsn) (r : LogRecord)
    (img : PageImage) (h : ¬ TreePage.pageLsnOf img < ℓ) :
    gatedEffect ℓ r img = some img := by
  unfold gatedEffect
  rw [if_neg h]

/-- A record of a non-touching kind has the identity
gated effect, gate open or closed. -/
theorem gatedEffect_eq_id_of_not_touching_kind (ℓ : Lsn)
    (r : LogRecord) (img : PageImage)
    (hnd : ¬ (r.type = .update ∨ r.type = .clr ∨
      r.type = .pageImage ∨ r.type = .pageRewrite)) :
    gatedEffect ℓ r img = some img := by
  by_cases hgate : TreePage.pageLsnOf img < ℓ
  · rw [gatedEffect_of_gate_open ℓ r img hgate]
    exact redoEffect_eq_id ℓ r img
      (fun hc => hnd (hc.elim (fun h => Or.inl h)
        (fun h => Or.inr (Or.inl h))))
      (fun hc => hnd (hc.elim
        (fun h => Or.inr (Or.inr (Or.inl h)))
        (fun h => Or.inr (Or.inr (Or.inr h)))))
  · exact gatedEffect_of_gate_closed ℓ r img hgate

/-- One gated fold step: apply the record's gated
effect at its own page, leaving every other page
unchanged. -/
def gatedStep (r : LogRecord) (ℓ : Lsn) (σ : PageStore) :
    Option PageStore :=
  match σ r.pageId with
  | none => none
  | some img₀ =>
    match gatedEffect ℓ r img₀ with
    | some img => some (fun q => if q = r.pageId then some img else σ q)
    | none => none

/-- The gated redo fold over a prefix, in list order:
the implementation's redo pass, per page, with the
scan order shared across pages. -/
def gatedFold : List (Lsn × LogRecord) → PageStore → Option PageStore
  | [], σ => some σ
  | (ℓ, r) :: R, σ => gatedStep r ℓ σ >>= gatedFold R

theorem gatedFold_cons (ℓ : Lsn) (r : LogRecord)
    (R : List (Lsn × LogRecord)) (σ : PageStore) :
    gatedFold ((ℓ, r) :: R) σ
      = (gatedStep r ℓ σ >>= gatedFold R) := rfl

/-- What a successful gated step does to the store. -/
theorem gatedStep_eq {r : LogRecord} {ℓ : Lsn}
    {σ σ₁ : PageStore} {img₀ img : PageImage}
    (hσ : σ r.pageId = some img₀)
    (heff : gatedEffect ℓ r img₀ = some img)
    (h : gatedStep r ℓ σ = some σ₁) :
    σ₁ = fun q => if q = r.pageId then some img else σ q := by
  have h2 : gatedStep r ℓ σ
      = some (fun q => if q = r.pageId then some img else σ q) := by
    unfold gatedStep
    simp only [hσ, heff]
  have h3 : (fun q => if q = r.pageId then some img else σ q)
      = σ₁ := Option.some.inj (h2.symm.trans h)
  exact h3.symm

/-- If a gated step succeeds with effect `some A` on
its page's current image, the stepped store holds
`some A` at the record's page. -/
theorem gatedStep_at_page {r : LogRecord} {ℓ : Lsn}
    {σ σ₁ : PageStore} {img₀ A : PageImage}
    (hstep : gatedStep r ℓ σ = some σ₁)
    (hσ : σ r.pageId = some img₀)
    (heff : gatedEffect ℓ r img₀ = some A) :
    σ₁ r.pageId = some A := by
  have hfun := gatedStep_eq hσ heff hstep
  rw [hfun]
  show (if r.pageId = r.pageId then some A else σ r.pageId)
    = some A
  rw [if_pos rfl]

/-- A gated step at a record addressed away from `p`
leaves `p`'s entry unchanged. -/
theorem gatedStep_eq_of_page_ne {r : LogRecord} {ℓ : Lsn}
    {σ σ₁ : PageStore} {p : PageId}
    (h : gatedStep r ℓ σ = some σ₁) (hp : p ≠ r.pageId) :
    σ₁ p = σ p := by
  by_cases hσ : ∃ img₀, σ r.pageId = some img₀
  · obtain ⟨img₀, himg₀⟩ := hσ
    by_cases heff : ∃ img, gatedEffect ℓ r img₀ = some img
    · obtain ⟨img, himg⟩ := heff
      have hfun := gatedStep_eq himg₀ himg h
      rw [hfun]
      show (if p = r.pageId then some img else σ p) = σ p
      rw [if_neg hp]
    · have hnone : gatedEffect ℓ r img₀ = none := by
        cases he : gatedEffect ℓ r img₀ with
        | none => rfl
        | some img => exact absurd ⟨img, he⟩ heff
      have h2 : gatedStep r ℓ σ = none := by
        unfold gatedStep
        simp only [himg₀, hnone]
      rw [h2] at h
      cases h
  · have hnone : σ r.pageId = none := by
      cases he : σ r.pageId with
      | none => rfl
      | some img₀ => exact absurd ⟨img₀, he⟩ hσ
    have h2 : gatedStep r ℓ σ = none := by
      unfold gatedStep
      simp only [hnone]
    rw [h2] at h
    cases h

/-- A gated step at a record that does not touch page
`p` leaves `p`'s entry unchanged: at other pages by
the step's definition, and at the record's own page
because a non-touching kind's gated effect is the
identity. -/
theorem gatedStep_eq_of_not_touching {r : LogRecord} {ℓ : Lsn}
    {σ σ₁ : PageStore} {p : PageId}
    (h : gatedStep r ℓ σ = some σ₁) (hnt : ¬ Touching r p) :
    σ₁ p = σ p := by
  by_cases hp : p = r.pageId
  · subst hp
    by_cases hσ : ∃ img₀, σ r.pageId = some img₀
    · obtain ⟨img₀, himg₀⟩ := hσ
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
      have hid : gatedEffect ℓ r img₀ = some img₀ :=
        gatedEffect_eq_id_of_not_touching_kind ℓ r img₀ hnd
      have hfun := gatedStep_eq himg₀ hid h
      rw [hfun]
      show (if r.pageId = r.pageId then some img₀
        else σ r.pageId) = σ r.pageId
      rw [if_pos rfl]
      exact himg₀.symm
    · have hnone : σ r.pageId = none := by
        cases he : σ r.pageId with
        | none => rfl
        | some img₀ => exact absurd ⟨img₀, he⟩ hσ
      have h2 : gatedStep r ℓ σ = none := by
        unfold gatedStep
        simp only [hnone]
      rw [h2] at h
      cases h
  · exact gatedStep_eq_of_page_ne h hp

/-- One gated fold step at a touching record whose
gate is open, against the record's semantic step: the
gated effect is the ungated effect, so the stepped
store holds, at the page, an image agreeing off-stamp
with the semantic after-image, page-sized, stamped
with the record's LSN. -/
theorem gatedStep_touch {r : LogRecord} {ℓ : Lsn}
    {σ σ₁ : PageStore} {p : PageId} {img₀ b bmid : PageImage}
    (hstep : gatedStep r ℓ σ = some σ₁)
    (hσp : σ p = some img₀)
    (himg₀ : img₀.size = kPageSize)
    (hAg : AgreeOffStamp img₀ b)
    (hb : b.size = kPageSize) (hbmid : bmid.size = kPageSize)
    (ht : Touching r p) (hsm : StepMatch r b bmid)
    (hgate : TreePage.pageLsnOf img₀ < ℓ) :
    ∃ A, σ₁ p = some A ∧ AgreeOffStamp A bmid ∧
      A.size = kPageSize ∧ TreePage.pageLsnOf A = ℓ := by
  have hσp' : σ r.pageId = some img₀ := by
    rw [ht.2]; exact hσp
  have hge : gatedEffect ℓ r img₀ = redoEffect ℓ r img₀ :=
    gatedEffect_of_gate_open ℓ r img₀ hgate
  by_cases hspan : r.type = .update ∨ r.type = .clr
  · obtain ⟨A, hAeff, hAAg, hAsz, hAstamp⟩ :=
      redoEffect_span img₀ b bmid ℓ r himg₀ hb hbmid hAg hspan
        (StepMatch.update hsm hspan)
    refine ⟨A, ?_, hAAg, hAsz, hAstamp⟩
    have h1 := gatedStep_at_page hstep hσp'
      (by rw [hge]; exact hAeff)
    rwa [ht.2] at h1
  · by_cases hfpi : r.type = .pageImage ∨ r.type = .pageRewrite
    · obtain ⟨A, hAeff, hAAg, hAsz, hAstamp⟩ :=
        redoEffect_fpi img₀ b bmid ℓ r hb hbmid hfpi hsm
      refine ⟨A, ?_, hAAg, hAsz, hAstamp⟩
      have h1 := gatedStep_at_page hstep hσp'
        (by rw [hge]; exact hAeff)
      rwa [ht.2] at h1
    · exfalso
      have htf : touchesPage r = true := ht.1
      rw [touchesPage_eq_true] at htf
      rcases htf with h | h | h | h
      · exact hspan (Or.inl h)
      · exact hspan (Or.inr h)
      · exact hfpi (Or.inl h)
      · exact hfpi (Or.inr h)

/-- The gated fold splits over append. -/
theorem gatedFold_append : ∀ (L₁ L₂ : List (Lsn × LogRecord))
    (σ : PageStore),
    gatedFold (L₁ ++ L₂) σ = (gatedFold L₁ σ >>= gatedFold L₂) := by
  intro L₁
  induction L₁ with
  | nil => intro L₂ σ; rfl
  | cons lr L₁ ih =>
    obtain ⟨ℓ, r⟩ := lr
    intro L₂ σ
    rw [List.cons_append, gatedFold_cons, gatedFold_cons]
    cases hstep : gatedStep r ℓ σ with
    | none => rfl
    | some σ₁ => exact ih L₂ σ₁

/-- The ungated fold splits over append. -/
theorem redoFold_append : ∀ (L₁ L₂ : List (Lsn × LogRecord))
    (σ : PageStore),
    redoFold (L₁ ++ L₂) σ = (redoFold L₁ σ >>= redoFold L₂) := by
  intro L₁
  induction L₁ with
  | nil => intro L₂ σ; rfl
  | cons lr L₁ ih =>
    obtain ⟨ℓ, r⟩ := lr
    intro L₂ σ
    rw [List.cons_append, redoFold_cons, redoFold_cons]
    cases hstep : redoStep r ℓ σ with
    | none => rfl
    | some σ₁ => exact ih L₂ σ₁

/-- Two gated steps from stores holding the same image
at the record's page land on the same image there:
the step reads only that page. -/
theorem gatedStep_at_page_congr {r : LogRecord} {ℓ : Lsn}
    {σ τ σ₁ τ₁ : PageStore}
    (hs : gatedStep r ℓ σ = some σ₁)
    (ht : gatedStep r ℓ τ = some τ₁)
    (hp : σ r.pageId = τ r.pageId) :
    σ₁ r.pageId = τ₁ r.pageId := by
  cases heσ : σ r.pageId with
  | none =>
    have heτ : τ r.pageId = none := by
      rw [← hp]; exact heσ
    have h2 : gatedStep r ℓ σ = none := by
      unfold gatedStep
      simp only [heσ]
    rw [h2] at hs
    cases hs
  | some img₀ =>
    have heτ : τ r.pageId = some img₀ := by
      rw [← hp]; exact heσ
    cases heff : gatedEffect ℓ r img₀ with
    | none =>
      have h2 : gatedStep r ℓ σ = none := by
        unfold gatedStep
        simp only [heσ, heff]
      rw [h2] at hs
      cases hs
    | some img =>
      have e1 := gatedStep_at_page hs heσ heff
      have e2 := gatedStep_at_page ht heτ heff
      rw [e1, e2]

/-- Per-page congruence of the gated fold: two stores
agreeing at `p` whose gated folds both succeed have
results agreeing at `p` — a fold step reads and
writes only its own record's page. -/
theorem gatedFold_at_congr {p : PageId} :
    ∀ (L : List (Lsn × LogRecord)) (σ τ σ' τ' : PageStore),
      σ p = τ p → gatedFold L σ = some σ' →
      gatedFold L τ = some τ' → σ' p = τ' p := by
  intro L
  induction L with
  | nil =>
    intro σ τ σ' τ' hp h1 h2
    have e1 : σ' = σ :=
      (Option.some.inj (show some σ = some σ' from h1)).symm
    have e2 : τ' = τ :=
      (Option.some.inj (show some τ = some τ' from h2)).symm
    rw [e1, e2]
    exact hp
  | cons lr L ih =>
    obtain ⟨ℓ, r⟩ := lr
    intro σ τ σ' τ' hp h1 h2
    rw [gatedFold_cons] at h1 h2
    cases hs : gatedStep r ℓ σ with
    | none =>
      rw [hs] at h1
      cases h1
    | some σ₁ =>
      cases ht : gatedStep r ℓ τ with
      | none =>
        rw [ht] at h2
        cases h2
      | some τ₁ =>
        have hpp : σ₁ p = τ₁ p := by
          by_cases hpage : r.pageId = p
          · have hpg : σ r.pageId = τ r.pageId := by
              have e1 : σ r.pageId = σ p := congrArg σ hpage
              have e2 : τ r.pageId = τ p := congrArg τ hpage
              rw [e1, e2]
              exact hp
            have e := gatedStep_at_page_congr hs ht hpg
            have e1 : σ₁ p = σ₁ r.pageId := congrArg σ₁ hpage.symm
            have e2 : τ₁ p = τ₁ r.pageId := congrArg τ₁ hpage.symm
            rw [e1, e2]
            exact e
          · have e1 : σ₁ p = σ p :=
              gatedStep_eq_of_page_ne hs (Ne.symm hpage)
            have e2 : τ₁ p = τ p :=
              gatedStep_eq_of_page_ne ht (Ne.symm hpage)
            rw [e1, e2]
            exact hp
        have h1' : gatedFold L σ₁ = some σ' := by
          rw [hs] at h1
          exact h1
        have h2' : gatedFold L τ₁ = some τ' := by
          rw [ht] at h2
          exact h2
        exact ih σ₁ τ₁ σ' τ' hpp h1' h2'

/-! ## LSN order transfers

`UInt64`'s order is the `toNat` order; the generic
order lemmas and `omega` do not see through it, so
the few comparisons the argument needs are stated
as `Nat` transfers (all hold definitionally). -/

theorem lsn_not_lt_of_le {a b : Lsn} (h : b ≤ a) : ¬ a < b :=
  Nat.not_lt.mpr h

theorem lsn_lt_of_lt_of_le {a b c : Lsn} (h1 : a < b)
    (h2 : b ≤ c) : a < c :=
  Nat.lt_of_lt_of_le h1 h2

theorem lsn_le_of_lt {a b : Lsn} (h : a < b) : a ≤ b :=
  Nat.le_of_lt h

theorem lsn_lt_toNat {a b : Lsn} (h : a < b) :
    a.toNat < b.toNat := h

theorem lsn_le_toNat {a b : Lsn} (h : a ≤ b) :
    a.toNat ≤ b.toNat := h

theorem lsn_ofNat_toNat (a : Nat) (h : a < 2 ^ 64) :
    (UInt64.ofNat a).toNat = a := by
  have h2 : (UInt64.ofNat a).toNat = a % 2 ^ 64 :=
    UInt64.toNat_ofNat
  rwa [Nat.mod_eq_of_lt h] at h2

theorem lsn_ofNat_lt {a b : Nat} (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) (h : UInt64.ofNat a < UInt64.ofNat b) :
    a < b := by
  have h2 : (UInt64.ofNat a).toNat < (UInt64.ofNat b).toNat :=
    h
  rwa [lsn_ofNat_toNat a ha, lsn_ofNat_toNat b hb] at h2

theorem lsn_ofNat_le {a b : Nat} (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) (h : UInt64.ofNat a ≤ UInt64.ofNat b) :
    a ≤ b := by
  have h2 : (UInt64.ofNat a).toNat ≤ (UInt64.ofNat b).toNat :=
    h
  rwa [lsn_ofNat_toNat a ha, lsn_ofNat_toNat b hb] at h2

theorem lsn_lt_ofNat {a b : Nat} (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) (h : a < b) :
    UInt64.ofNat a < UInt64.ofNat b := by
  have h2 : (UInt64.ofNat a).toNat < (UInt64.ofNat b).toNat := by
    rwa [lsn_ofNat_toNat a ha, lsn_ofNat_toNat b hb]
  exact h2

theorem lsn_le_ofNat {a b : Nat} (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) (h : a ≤ b) :
    UInt64.ofNat a ≤ UInt64.ofNat b := by
  have h2 : (UInt64.ofNat a).toNat ≤ (UInt64.ofNat b).toNat := by
    rwa [lsn_ofNat_toNat a ha, lsn_ofNat_toNat b hb]
  exact h2

/-! ## Chain utilities

Bookkeeping about S4.4a's semantic chains: sizes,
splitting and composing at a list boundary, the
no-touch collapse, CLR-only agreement, and the key
determinism lemma — two chains over the same list
from off-stamp-agreeing starts end at off-stamp-
agreeing targets. -/

/-- A chain preserves page-sizedness. -/
theorem MatchesFrom.size {p : PageId} {b b' : PageImage}
    {L : List (Lsn × LogRecord)} (h : MatchesFrom p b L b') :
    b.size = kPageSize → b'.size = kPageSize := by
  induction h with
  | nil => intro hb; exact hb
  | skip _ _ ih => intro hb; exact ih hb
  | touch _ _ hsz _ ih => intro _; exact ih hsz

/-- A chain over an appended list splits at the
boundary. -/
theorem MatchesFrom.split {p : PageId} :
    ∀ {L₁ L₂ : List (Lsn × LogRecord)} {b z : PageImage},
      MatchesFrom p b (L₁ ++ L₂) z →
      ∃ bm, MatchesFrom p b L₁ bm ∧ MatchesFrom p bm L₂ z := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ b z h
    exact ⟨b, MatchesFrom.nil, h⟩
  | cons lr L₁ ih =>
    obtain ⟨ℓ, r⟩ := lr
    intro L₂ b z h
    rcases MatchesFrom.cons_cases h with ⟨hskip, htail⟩ |
      ⟨bmid, ht, hsm, hsz, htail⟩
    · obtain ⟨bm, h1, h2⟩ := ih htail
      exact ⟨bm, MatchesFrom.skip hskip h1, h2⟩
    · obtain ⟨bm, h1, h2⟩ := ih htail
      exact ⟨bm, MatchesFrom.touch ht hsm hsz h1, h2⟩

/-- Chains compose over an appended list. -/
theorem MatchesFrom.append {p : PageId} :
    ∀ {L₁ L₂ : List (Lsn × LogRecord)}
      {b bm z : PageImage},
      MatchesFrom p b L₁ bm → MatchesFrom p bm L₂ z →
      MatchesFrom p b (L₁ ++ L₂) z := by
  intro L₁ L₂ b bm z h₁
  induction h₁ with
  | nil => intro h₂; exact h₂
  | skip hskip _ ih =>
    intro h₂
    exact MatchesFrom.skip hskip (ih h₂)
  | touch ht hsm hsz _ ih =>
    intro h₂
    exact MatchesFrom.touch ht hsm hsz (ih h₂)

/-- A chain with no touching record ends where it
started. -/
theorem MatchesFrom.eq_of_no_touch {p : PageId} :
    ∀ {L : List (Lsn × LogRecord)} {b b' : PageImage},
      MatchesFrom p b L b' →
      (∀ x ∈ L, ¬ Touching x.2 p) → b' = b := by
  intro L b b' h
  induction h with
  | nil => intro _; rfl
  | skip _ _ ih =>
    intro hnt
    exact ih (fun x hx => hnt x (List.mem_cons_of_mem _ hx))
  | touch ht _ _ _ _ =>
    intro hnt
    exact absurd ht (hnt _ List.mem_cons_self)

/-- A chain whose touching steps are all spanless
CLRs preserves off-stamp agreement with its start
(such steps are the identity or a pure restamp). -/
theorem MatchesFrom.agree_of_clr_only {p : PageId} :
    ∀ {L : List (Lsn × LogRecord)} {b b' : PageImage},
      MatchesFrom p b L b' → b.size = kPageSize →
      (∀ x ∈ L, Touching x.2 p →
        x.2.type = .clr ∧ x.2.spans = #[]) →
      AgreeOffStamp b' b ∧ b'.size = kPageSize := by
  intro L b b' h
  induction h with
  | nil =>
    intro hb _
    exact ⟨agreeOffStamp_refl _, hb⟩
  | skip _ _ ih =>
    intro hb hclr
    exact ih hb (fun x hx => hclr x (List.mem_cons_of_mem _ hx))
  | touch ht hm hsz _ ih =>
    intro hb hclr
    obtain ⟨htype, hspans⟩ :=
      hclr _ List.mem_cons_self ht
    have hAg1 :=
      agree_of_stepMatch_empty hm (Or.inr htype) hspans hb hsz
    have hAg1' := agreeOffStamp_symm hAg1 hb hsz
    obtain ⟨hAg2, hsz'⟩ :=
      ih hsz (fun x hx => hclr x (List.mem_cons_of_mem _ hx))
    exact ⟨agreeOffStamp_trans hAg2 hAg1' hsz' hsz, hsz'⟩

/-- One chain step is deterministic up to off-stamp
agreement: the same record applied (semantically) to
two off-stamp-agreeing page-sized images yields
off-stamp-agreeing images. The span case goes
through S4.4a's weak splice law: both targets agree
with the common span payload on covered ranges and
with their (agreeing) sources elsewhere. -/
theorem StepMatch.agree_of_two {r : LogRecord}
    {b₁ b₂ bm₁ bm₂ : PageImage}
    (hsm₁ : StepMatch r b₁ bm₁) (hsm₂ : StepMatch r b₂ bm₂)
    (hAg : AgreeOffStamp b₁ b₂)
    (hb₁ : b₁.size = kPageSize) (hb₂ : b₂.size = kPageSize)
    (hbm₁ : bm₁.size = kPageSize)
    (hbm₂ : bm₂.size = kPageSize) :
    AgreeOffStamp bm₁ bm₂ := by
  by_cases hspan : r.type = .update ∨ r.type = .clr
  · have hspans₁ : r.spans = diffPageSpans b₁ bm₁ :=
      StepMatch.update hsm₁ hspan
    have hspans₂ : r.spans = diffPageSpans b₂ bm₂ :=
      StepMatch.update hsm₂ hspan
    have hd₁ := diffSpansOK b₁ bm₁ hb₁ hbm₁
    have hd₂ := diffSpansOK b₂ bm₂ hb₂ hbm₂
    obtain ⟨A₁, hsp₁, hAgA₁, hAsz₁⟩ :=
      splice_weak_law b₂ bm₁ (diffPageSpans b₂ bm₂)
        hb₂ hd₂.1
        (fun s hs => by
          have hs₁ : s ∈ (diffPageSpans b₁ bm₁).toList := by
            have heq : (diffPageSpans b₁ bm₁).toList
                = (diffPageSpans b₂ bm₂).toList := by
              rw [← hspans₁, ← hspans₂]
            rwa [heq]
          exact weakSpanOK_of_spanOK b₁ bm₁ hbm₁ s
            (hd₁.2.2.1 s hs₁))
        (fun i hi hOff hnin => by
          have hnin₁ : ∀ s ∈ (diffPageSpans b₁ bm₁).toList,
              ¬ (s.offset.toNat ≤ i
                ∧ i < s.offset.toNat + s.before.size) := by
            intro s hs hsrange
            have hs₂ : s ∈ (diffPageSpans b₂ bm₂).toList := by
              have heq : (diffPageSpans b₁ bm₁).toList
                  = (diffPageSpans b₂ bm₂).toList := by
                rw [← hspans₁, ← hspans₂]
              rwa [heq] at hs
            apply hnin s hs₂
            exact ⟨hsrange.1, by
              have hsz : s.before.size = s.after.size :=
                (hd₁.2.2.1 s hs).1
              omega⟩
          have hcov₁ := hd₁.2.2.2 i hi hnin₁
          have e1 := getElem!_setPageLsn_of_offStamp bm₁
            (TreePage.pageLsnOf b₁) i hOff
          have hi₁ : i < b₁.size := by rw [hb₁]; exact hi
          have e3 : b₁[i]! = b₂[i]! := hAg i hi₁ hOff
          rw [← e1, hcov₁, e3])
    obtain ⟨A₂, hsp₂, hAgA₂, hAsz₂⟩ :=
      splice_weak_law b₂ bm₂ (diffPageSpans b₂ bm₂)
        hb₂ hd₂.1
        (fun s hs => weakSpanOK_of_spanOK b₂ bm₂ hbm₂ s
          (hd₂.2.2.1 s hs))
        (fun i hi hOff hnin => by
          have hnin₂ : ∀ s ∈ (diffPageSpans b₂ bm₂).toList,
              ¬ (s.offset.toNat ≤ i
                ∧ i < s.offset.toNat + s.before.size) := by
            intro s hs hsrange
            apply hnin s hs
            exact ⟨hsrange.1, by
              have hsz : s.before.size = s.after.size :=
                (hd₂.2.2.1 s hs).1
              omega⟩
          have hcov₂ := hd₂.2.2.2 i hi hnin₂
          have e2 := getElem!_setPageLsn_of_offStamp bm₂
            (TreePage.pageLsnOf b₂) i hOff
          rw [e2] at hcov₂
          exact hcov₂.symm)
    have hAeq : A₁ = A₂ := Except.ok.inj (hsp₁.symm.trans hsp₂)
    have h1 : AgreeOffStamp bm₂ A₁ := by
      have h := agreeOffStamp_symm hAgA₂ hAsz₂ hbm₂
      rwa [← hAeq] at h
    exact agreeOffStamp_symm
      (agreeOffStamp_trans h1 hAgA₁ hbm₂ hAsz₁) hbm₂ hbm₁
  · by_cases hpi : r.type = .pageImage
    · obtain ⟨-, e1⟩ := StepMatch.pageImage hsm₁ hpi
      obtain ⟨-, e2⟩ := StepMatch.pageImage hsm₂ hpi
      rw [e1, e2]
      exact hAg
    · by_cases hpr : r.type = .pageRewrite
      · have e1 : r.pageImage = bm₁ :=
          StepMatch.pageRewrite hsm₁ hpr
        have e2 : r.pageImage = bm₂ :=
          StepMatch.pageRewrite hsm₂ hpr
        rw [← e1, ← e2]
        exact agreeOffStamp_refl _
      · have hoth : ¬ (r.type = .pageImage
            ∨ r.type = .pageRewrite) := by
          intro h
          cases h with
          | inl h => exact hpi h
          | inr h => exact hpr h
        have e1 : bm₁ = b₁ := StepMatch.other hsm₁ hspan hoth
        have e2 : bm₂ = b₂ := StepMatch.other hsm₂ hspan hoth
        rw [e1, e2]
        exact hAg

/-- Two chains over the same list from off-stamp-
agreeing page-sized starts end at off-stamp-agreeing
page-sized targets. -/
theorem MatchesFrom.agree_targets {p : PageId} :
    ∀ {L : List (Lsn × LogRecord)}
      {b₁ b₂ z₁ z₂ : PageImage},
      MatchesFrom p b₁ L z₁ → MatchesFrom p b₂ L z₂ →
      AgreeOffStamp b₁ b₂ → b₁.size = kPageSize →
      b₂.size = kPageSize →
      AgreeOffStamp z₁ z₂ ∧ z₁.size = kPageSize
        ∧ z₂.size = kPageSize := by
  intro L b₁ b₂ z₁ z₂ h₁
  induction h₁ generalizing b₂ z₂ with
  | nil =>
    intro h₂ hAg hb₁ hb₂
    cases h₂
    exact ⟨hAg, hb₁, hb₂⟩
  | skip hskip _ ih =>
    intro h₂ hAg hb₁ hb₂
    rcases MatchesFrom.cons_cases h₂ with ⟨-, htail₂⟩ |
      ⟨-, ht₂, -, -, -⟩
    · exact ih htail₂ hAg hb₁ hb₂
    · exact absurd ht₂ hskip
  | touch ht hsm hsz _ ih =>
    intro h₂ hAg hb₁ hb₂
    rcases MatchesFrom.cons_cases h₂ with ⟨hskip₂, -⟩ |
      ⟨bm₂, -, hsm₂, hsz₂, htail₂⟩
    · exact absurd ht hskip₂
    · have hAgm :=
        StepMatch.agree_of_two hsm hsm₂ hAg hb₁ hb₂ hsz hsz₂
      exact ih htail₂ hAgm hsz hsz₂

/-! ## The two phases

Phase 1 (the pre-recLSN segment): if every touching
record's LSN is at most the durable page's stamp, the
gate never opens and the gated fold leaves the
durable image in place. Phase 2 (the post-recLSN
segment): if the current image agrees off-stamp with
the chain's before-image and every touching record's
LSN exceeds its stamp, the gated and ungated folds
track each other exactly at the page — both produce,
at each touching step, an image agreeing off-stamp
with the chain's after-image and stamped with the
record's LSN, and stamp extensionality identifies
them. -/

/-- Pairwise-ness restricts to the tail of an append. -/
theorem pairwise_append_right {α : Type} {rel : α → α → Prop}
    {L₁ L₂ : List α} (h : List.Pairwise rel (L₁ ++ L₂)) :
    List.Pairwise rel L₂ := by
  induction L₁ with
  | nil => exact h
  | cons a L₁ ih =>
    exact ih (List.pairwise_cons.mp h).2

/-- Phase 1: with the gate closed for every touching
record, the gated fold does not move the page. -/
theorem gatedFold_eq_of_gate_closed {p : PageId} :
    ∀ (R : List (Lsn × LogRecord)) (σ σ₁ : PageStore)
      (d : PageImage),
      σ p = some d →
      (∀ x ∈ R, Touching x.2 p → x.1 ≤ TreePage.pageLsnOf d) →
      gatedFold R σ = some σ₁ → σ₁ p = some d := by
  intro R
  induction R with
  | nil =>
    intro σ σ₁ d hσp _ hfold
    have e : σ₁ = σ :=
      (Option.some.inj (show some σ = some σ₁ from hfold)).symm
    rw [e]
    exact hσp
  | cons lr R ih =>
    obtain ⟨ℓ, r⟩ := lr
    intro σ σ₁ d hσp hclosed hfold
    rw [gatedFold_cons] at hfold
    cases hstep : gatedStep r ℓ σ with
    | none =>
      rw [hstep] at hfold
      cases hfold
    | some σ₁' =>
      have hfold' : gatedFold R σ₁' = some σ₁ := by
        rw [hstep] at hfold
        exact hfold
      have hσ₁'p : σ₁' p = some d := by
        by_cases ht : Touching r p
        · have hle : ℓ ≤ TreePage.pageLsnOf d :=
            hclosed _ List.mem_cons_self ht
          have hge : gatedEffect ℓ r d = some d :=
            gatedEffect_of_gate_closed ℓ r d
              (lsn_not_lt_of_le hle)
          have hσr : σ r.pageId = some d := by
            have e : σ r.pageId = σ p := congrArg σ ht.2
            rw [e]
            exact hσp
          have h1 := gatedStep_at_page hstep hσr hge
          rwa [ht.2] at h1
        · have h1 := gatedStep_eq_of_not_touching hstep ht
          rw [h1]
          exact hσp
      exact ih σ₁' σ₁ d hσ₁'p
        (fun x hx => hclosed x (List.mem_cons_of_mem _ hx))
        hfold'

/-- Phase 2: over a segment whose touching records
all exceed the current stamp, the gated fold (from
the durable image) and the ungated fold (from the
chain's start-of-segment image) agree exactly at the
page. -/
theorem gatedFold_eq_redoFold_at {p : PageId} :
    ∀ (R : List (Lsn × LogRecord)) (b z w : PageImage)
      (σ τ σ' τ' : PageStore),
      MatchesFrom p b R z →
      σ p = some w → τ p = some w →
      w.size = kPageSize → AgreeOffStamp w b →
      b.size = kPageSize →
      List.Pairwise (fun x y : Lsn × LogRecord => x.1 < y.1) R →
      (∀ x ∈ R, Touching x.2 p → TreePage.pageLsnOf w < x.1) →
      gatedFold R σ = some σ' → redoFold R τ = some τ' →
      σ' p = τ' p := by
  intro R
  induction R with
  | nil =>
    intro b z w σ τ σ' τ' _ hσp hτp _ _ _ _ _ hg hu
    have eg : σ' = σ :=
      (Option.some.inj (show some σ = some σ' from hg)).symm
    have eu : τ' = τ :=
      (Option.some.inj (show some τ = some τ' from hu)).symm
    rw [eg, eu, hσp, hτp]
  | cons lr R ih =>
    obtain ⟨ℓ, r⟩ := lr
    intro b z w σ τ σ' τ' hchain hσp hτp hw hAg hb hpair
      hopen hg hu
    rw [gatedFold_cons] at hg
    rw [redoFold_cons] at hu
    cases hgstep : gatedStep r ℓ σ with
    | none =>
      rw [hgstep] at hg
      cases hg
    | some σ₁ =>
      cases hustep : redoStep r ℓ τ with
      | none =>
        rw [hustep] at hu
        cases hu
      | some τ₁ =>
        have hg' : gatedFold R σ₁ = some σ' := by
          rw [hgstep] at hg
          exact hg
        have hu' : redoFold R τ₁ = some τ' := by
          rw [hustep] at hu
          exact hu
        obtain ⟨hhead, hpairtail⟩ := List.pairwise_cons.mp hpair
        rcases MatchesFrom.cons_cases hchain with
          ⟨hskip, htail⟩ | ⟨bmid, ht, hsm, hszm, htail⟩
        · have e1 : σ₁ p = σ p :=
            gatedStep_eq_of_not_touching hgstep hskip
          have e2 : τ₁ p = τ p :=
            redoStep_eq_of_not_touching hustep hskip
          exact ih b z w σ₁ τ₁ σ' τ' htail
            (by rw [e1]; exact hσp) (by rw [e2]; exact hτp)
            hw hAg hb hpairtail
            (fun x hx => hopen x (List.mem_cons_of_mem _ hx))
            hg' hu'
        · have hgate : TreePage.pageLsnOf w < ℓ :=
            hopen _ List.mem_cons_self ht
          obtain ⟨A, hAσ, hAAg, hAsz, hAstamp⟩ :=
            gatedStep_touch hgstep hσp hw hAg hb hszm ht hsm
              hgate
          obtain ⟨A', hAτ, hAAg', hAsz', hAstamp'⟩ :=
            redoStep_touch hustep hτp hw hAg hb hszm ht hsm
          have hAA : A = A' :=
            eq_of_agreeOffStamp_of_pageLsnOf_eq
              (agreeOffStamp_trans hAAg
                (agreeOffStamp_symm hAAg' hAsz' hszm) hAsz hszm)
              hAsz hAsz' (by rw [hAstamp, hAstamp'])
          have hAτ' : τ₁ p = some A := by
            rwa [← hAA] at hAτ
          exact ih bmid z A σ₁ τ₁ σ' τ' htail hAσ hAτ' hAsz
            hAAg hszm hpairtail
            (fun x hx _ => by
              have hlt : ℓ < x.1 := hhead x hx
              rw [hAstamp]
              exact hlt)
            hg' hu'

/-! ## Repeat history

The gated pass over the whole prefix, started from
the durable image `d`, reproduces the execution's
page exactly. The hypotheses are the durable-cut
package: the semantic chain of the prefix splits at
the recLSN boundary into `R₁` (records at or below
the durable stamp — phase 1 keeps them gated off)
and `R₂` (records above it); the durable image agrees
off-stamp with the chain's mid-image `b₁`, and its
stamp is exactly the last touching LSN of `R₁` (or
the start image's stamp when `R₁` never touches).
That stamp discipline — the content of "the durable
page is the execution's page as of the durable cut" —
is what makes the two phases compose. -/

/-- **Repeat history, exact form.** Under the
durable-cut package, the gated fold and the ungated
fold over the same prefix end with the *same* image
at `p` — exact equality, not merely off-stamp
agreement: phase 1 identifies the durable image with
the ungated fold's mid-image (stamp extensionality),
and in phase 2 the gate is open at every touching
step, so both folds install the same restamped
effect at each step. -/
theorem redo_repeat_history {p : PageId}
    (R₁ R₂ : List (Lsn × LogRecord)) (b b₁ z d : PageImage)
    (σd σe σd' σe' : PageStore)
    (hchain₁ : MatchesFrom p b R₁ b₁)
    (hchain₂ : MatchesFrom p b₁ R₂ z)
    (hpair : List.Pairwise
      (fun x y : Lsn × LogRecord => x.1 < y.1) (R₁ ++ R₂))
    (hσe : σe p = some b) (hb : b.size = kPageSize)
    (hσd : σd p = some d) (hd : d.size = kPageSize)
    (hAg : AgreeOffStamp d b₁)
    (hclosed : ∀ x ∈ R₁, Touching x.2 p →
      x.1 ≤ TreePage.pageLsnOf d)
    (hopen : ∀ x ∈ R₂, Touching x.2 p →
      TreePage.pageLsnOf d < x.1)
    (hstamp : TreePage.pageLsnOf d
      = match lastTouchLsn p R₁ with
        | some ℓ => ℓ
        | none => TreePage.pageLsnOf b)
    (hg : gatedFold (R₁ ++ R₂) σd = some σd')
    (hu : redoFold (R₁ ++ R₂) σe = some σe') :
    σd' p = σe' p := by
  rw [gatedFold_append] at hg
  rw [redoFold_append] at hu
  cases hg1 : gatedFold R₁ σd with
  | none =>
    rw [hg1] at hg
    cases hg
  | some σ₁ =>
    cases hu1 : redoFold R₁ σe with
    | none =>
      rw [hu1] at hu
      cases hu
    | some τ₁ =>
      have hg2 : gatedFold R₂ σ₁ = some σd' := by
        rw [hg1] at hg
        exact hg
      have hu2 : redoFold R₂ τ₁ = some σe' := by
        rw [hu1] at hu
        exact hu
      have hσ₁ : σ₁ p = some d :=
        gatedFold_eq_of_gate_closed R₁ σd σ₁ d hσd hclosed hg1
      have hb₁ : b₁.size = kPageSize := MatchesFrom.size hchain₁ hb
      obtain ⟨u₁, hτ₁, huAg, hustamp, husz⟩ :=
        redoFold_composition R₁ σe τ₁ p b b b₁ hσe hb
          (agreeOffStamp_refl b) hb hchain₁ hu1
      have hdu : d = u₁ :=
        eq_of_agreeOffStamp_of_pageLsnOf_eq
          (agreeOffStamp_trans hAg
            (agreeOffStamp_symm huAg husz hb₁) hd hb₁)
          hd husz (by
            cases hL : lastTouchLsn p R₁ with
            | some ℓ =>
              rw [hL] at hstamp hustamp
              have hstamp' : TreePage.pageLsnOf d = ℓ := hstamp
              have hustamp' : TreePage.pageLsnOf u₁ = ℓ :=
                hustamp
              rw [hstamp', hustamp']
            | none =>
              rw [hL] at hstamp hustamp
              have hstamp' : TreePage.pageLsnOf d
                  = TreePage.pageLsnOf b := hstamp
              have hustamp' : u₁ = b := hustamp
              rw [hustamp', hstamp'])
      have hpair₂ : List.Pairwise
          (fun x y : Lsn × LogRecord => x.1 < y.1) R₂ :=
        pairwise_append_right hpair
      have hopen₂ : ∀ x ∈ R₂, Touching x.2 p →
          TreePage.pageLsnOf u₁ < x.1 := by
        intro x hx ht
        have h1 : TreePage.pageLsnOf u₁
            = TreePage.pageLsnOf d := by
          rw [← hdu]
        rw [h1]
        exact hopen x hx ht
      exact gatedFold_eq_redoFold_at R₂ b₁ z u₁ σ₁ τ₁ σd' σe'
        hchain₂ (by rw [hσ₁, hdu]) hτ₁ husz huAg hb₁ hpair₂
        hopen₂ hg2 hu2

/-- The content form of repeat history: the gated
pass's result at `p` is S4.4a's composition content —
it agrees off-stamp with the chain's final image `z`,
carries the last touching LSN of the whole prefix as
its stamp, and is page-sized. -/
theorem redo_repeat_history_content {p : PageId}
    (R₁ R₂ : List (Lsn × LogRecord)) (b b₁ z d : PageImage)
    (σd σe σd' σe' : PageStore)
    (hchain₁ : MatchesFrom p b R₁ b₁)
    (hchain₂ : MatchesFrom p b₁ R₂ z)
    (hpair : List.Pairwise
      (fun x y : Lsn × LogRecord => x.1 < y.1) (R₁ ++ R₂))
    (hσe : σe p = some b) (hb : b.size = kPageSize)
    (hσd : σd p = some d) (hd : d.size = kPageSize)
    (hAg : AgreeOffStamp d b₁)
    (hclosed : ∀ x ∈ R₁, Touching x.2 p →
      x.1 ≤ TreePage.pageLsnOf d)
    (hopen : ∀ x ∈ R₂, Touching x.2 p →
      TreePage.pageLsnOf d < x.1)
    (hstamp : TreePage.pageLsnOf d
      = match lastTouchLsn p R₁ with
        | some ℓ => ℓ
        | none => TreePage.pageLsnOf b)
    (hg : gatedFold (R₁ ++ R₂) σd = some σd')
    (hu : redoFold (R₁ ++ R₂) σe = some σe') :
    ∃ img', σd' p = some img' ∧ AgreeOffStamp img' z ∧
      (match lastTouchLsn p (R₁ ++ R₂) with
       | some ℓ => TreePage.pageLsnOf img' = ℓ
       | none => img' = b) ∧ img'.size = kPageSize := by
  have hmain := redo_repeat_history R₁ R₂ b b₁ z d σd σe
    σd' σe' hchain₁ hchain₂ hpair hσe hb hσd hd hAg hclosed
    hopen hstamp hg hu
  have hchain := MatchesFrom.append hchain₁ hchain₂
  obtain ⟨img', h1, h2, h3, h4⟩ :=
    redoFold_composition (R₁ ++ R₂) σe σe' p b b z hσe hb
      (agreeOffStamp_refl b) hb hchain hu
  exact ⟨img', by rw [hmain]; exact h1, h2, h3, h4⟩

/-! ## The DPT / recLSN bridge

The driver's per-page scan start: redo for page `p`
begins at the record whose position is `p`'s DPT
entry (its recLSN) in the decoded prefix `R'`, whose
records carry their positions as LSNs. `tagLsn` is
S4.3's position tagging with positions read as LSNs
(the prefix fits in 64 bits, as LSNs do). -/

/-- The prefix's records tagged by position-as-LSN. -/
def tagLsn (base : Nat) (R : List LogRecord) :
    List (Lsn × LogRecord) :=
  (Analysis.tagFrom base R).map
    (fun q => (UInt64.ofNat q.1, q.2))

theorem mem_tagLsn {base : Nat} {R : List LogRecord}
    {ℓ : Lsn} {r : LogRecord} :
    (ℓ, r) ∈ tagLsn base R ↔
    ∃ i, ℓ = UInt64.ofNat i
      ∧ (i, r) ∈ Analysis.tagFrom base R := by
  constructor
  · intro h
    obtain ⟨q, hq, hqr⟩ := List.mem_map.mp h
    obtain ⟨i, s⟩ := q
    have hqr' : (UInt64.ofNat i, s) = (ℓ, r) := hqr
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hqr'
    have h1' : UInt64.ofNat i = ℓ := h1
    have h2' : s = r := h2
    subst h2'
    exact ⟨i, h1'.symm, hq⟩
  · intro h
    obtain ⟨i, hℓ, hmem⟩ := h
    exact List.mem_map.mpr ⟨(i, r), hmem, by
      show (UInt64.ofNat i, r) = (ℓ, r)
      rw [hℓ]⟩

theorem tagFrom_length (base : Nat) :
    ∀ (R : List LogRecord),
    (Analysis.tagFrom base R).length = R.length := by
  intro R
  induction R generalizing base with
  | nil => rfl
  | cons r rs ih =>
    simp only [Analysis.tagFrom, List.length_cons, ih]

theorem tagLsn_length (base : Nat) (R : List LogRecord) :
    (tagLsn base R).length = R.length := by
  unfold tagLsn
  rw [List.length_map, tagFrom_length]

theorem tagFrom_drop (base n : Nat) :
    ∀ (R : List LogRecord),
    (Analysis.tagFrom base R).drop n
      = Analysis.tagFrom (base + n) (R.drop n) := by
  induction n generalizing base with
  | zero =>
    intro R
    simp
  | succ n ih =>
    intro R
    cases R with
    | nil => simp [Analysis.tagFrom]
    | cons r rs =>
      show (Analysis.tagFrom (base + 1) rs).drop n
        = Analysis.tagFrom (base + (n + 1)) (rs.drop n)
      rw [ih (base + 1) rs,
        show base + 1 + n = base + (n + 1) from by omega]

theorem tagLsn_drop (base n : Nat) (R : List LogRecord) :
    (tagLsn base R).drop n
      = tagLsn (base + n) (R.drop n) := by
  unfold tagLsn
  rw [← List.map_drop, tagFrom_drop]

theorem tagLsn_cons (base : Nat) (r : LogRecord)
    (rs : List LogRecord) :
    tagLsn base (r :: rs)
      = (UInt64.ofNat base, r)
        :: tagLsn (base + 1) rs := by
  simp only [tagLsn, Analysis.tagFrom, List.map_cons]

/-- Tagging splits at a position: the head is the
tagging of the taken prefix, the tail is the tagging
of the dropped suffix at the shifted base. -/
theorem tagLsn_split (R : List LogRecord) (n : Nat) :
    tagLsn 0 R
      = tagLsn 0 (R.take n) ++ tagLsn n (R.drop n) := by
  unfold tagLsn
  have h1 : Analysis.tagFrom 0 R
      = Analysis.tagFrom 0 (R.take n)
        ++ Analysis.tagFrom (0 + (R.take n).length)
          (R.drop n) := by
    have h2 := Analysis.tagFrom_append 0 (R.take n)
      (R.drop n)
    rwa [List.take_append_drop] at h2
  rw [h1, List.map_append]
  congr 1
  by_cases hn : n ≤ R.length
  · rw [List.length_take_of_le hn, Nat.zero_add]
  · have hd : R.drop n = [] :=
      List.drop_of_length_le (by omega)
    rw [hd]
    rfl

/-! ### The two `touchesPage` notions

S4.3's `Analysis.touchesPage` (the DPT's notion) and
S4.4a's `RedoCompose.touchesPage` (the fold's notion)
differ exactly on spanless CLRs: a CLR with no spans
touches no page for the DPT, but the fold's step
relation still treats it as touching (it restamps).
That single discrepancy is what the bridge has to
absorb. -/

theorem logRecordType_eq_of_beq {t s : LogRecordType}
    (h : (t == s) = true) : t = s :=
  of_decide_eq_true h

/-- A record the DPT counts as touching a page is a
page-bearing record in the fold's sense too. -/
theorem type_of_analysis_touch {r : LogRecord}
    (h : Analysis.touchesPage r = true) :
    r.type = .update ∨ r.type = .clr ∨
    r.type = .pageImage ∨ r.type = .pageRewrite := by
  unfold Analysis.touchesPage at h
  by_cases hcond : (r.type == .clr && r.spans.isEmpty)
      = true
  · rw [if_pos hcond] at h
    cases h
  · rw [if_neg hcond] at h
    unfold Analysis.isPageBearing at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]
      at h
    rcases h with ((h | h) | h) | h
    · exact Or.inl (logRecordType_eq_of_beq h)
    · exact Or.inr (Or.inl (logRecordType_eq_of_beq h))
    · exact Or.inr (Or.inr (Or.inl
        (logRecordType_eq_of_beq h)))
    · exact Or.inr (Or.inr (Or.inr
        (logRecordType_eq_of_beq h)))

theorem touching_of_analysis_touch {r : LogRecord}
    {p : PageId} (hA : Analysis.touchesPage r = true)
    (hp : r.pageId = p) : Touching r p :=
  ⟨touchesPage_eq_true.mpr (type_of_analysis_touch hA), hp⟩

/-- A fold-touching record the DPT does *not* count
is a spanless CLR. -/
theorem clr_only_of_not_analysis_touch {r : LogRecord}
    {p : PageId} (ht : Touching r p)
    (hna : ¬ Analysis.touchesPage r = true) :
    r.type = .clr ∧ r.spans = #[] := by
  obtain ⟨htR, -⟩ := ht
  rw [touchesPage_eq_true] at htR
  have hA : Analysis.touchesPage r = false :=
    Bool.eq_false_iff.mpr hna
  unfold Analysis.touchesPage at hA
  by_cases hcond : (r.type == .clr && r.spans.isEmpty)
      = true
  · rw [Bool.and_eq_true] at hcond
    obtain ⟨htc, hsp⟩ := hcond
    refine ⟨logRecordType_eq_of_beq htc, ?_⟩
    have hsz : r.spans.size = 0 := by
      simpa [Array.isEmpty] using hsp
    exact Array.eq_empty_of_size_eq_zero hsz
  · rw [if_neg hcond] at hA
    exfalso
    have hpb : Analysis.isPageBearing r.type = true := by
      unfold Analysis.isPageBearing
      rcases htR with h | h | h | h <;> rw [h] <;> decide
    rw [hpb] at hA
    cases hA

/-- The DPT entry is the first touching record's
position, and every touching record sits at or after
it. -/
theorem dpt_head_facts {p : PageId} (R' : List LogRecord)
    (ρ : Nat)
    (hdpt : Model.alookup (Analysis.trueTables R').dpt p
      = some ρ) :
    ρ < R'.length ∧ ∃ r₀, R'[ρ]? = some r₀ ∧
      Analysis.touchesPage r₀ = true ∧ r₀.pageId = p ∧
      ∀ x ∈ Analysis.touchRecords R' p, ρ ≤ x.1 := by
  have hpairTR : List.Pairwise
      (fun a b : Nat × LogRecord => a.1 < b.1)
      (Analysis.touchRecords R' p) :=
    List.Pairwise.filter _ (Analysis.pairwise_tagFrom 0 R')
  cases htr : Analysis.touchRecords R' p with
  | nil =>
    exfalso
    have h := Analysis.dpt_eq_firstTouch R' p
    rw [hdpt, htr] at h
    simp at h
  | cons q qs =>
    have hρq : ρ = q.1 := by
      have h := Analysis.dpt_eq_firstTouch R' p
      rw [hdpt, htr] at h
      exact Option.some.inj h
    have hqmem : q ∈ Analysis.touchRecords R' p := by
      rw [htr]
      exact List.Mem.head qs
    obtain ⟨hqtag, hqpred⟩ := List.mem_filter.mp hqmem
    rw [Bool.and_eq_true] at hqpred
    obtain ⟨-, hqlt, hqget⟩ :=
      (Analysis.mem_tagFrom 0 q.1 q.2 R').mp hqtag
    have hpair' := hpairTR
    rw [htr] at hpair'
    obtain ⟨hmin', -⟩ := List.pairwise_cons.mp hpair'
    refine ⟨by
      have h2 : q.1 < R'.length := by simpa using hqlt
      rwa [hρq], q.2, ?_, hqpred.1,
      of_decide_eq_true hqpred.2, ?_⟩
    · rw [hρq]
      exact hqget
    · intro x hx
      cases List.mem_cons.mp hx with
      | inl h =>
        have h1 : x.1 = q.1 := congrArg Prod.fst h
        exact Nat.le_of_eq (hρq.trans h1.symm)
      | inr h =>
        have hlt : q.1 < x.1 := hmin' x h
        rw [hρq]
        exact Nat.le_of_lt hlt

/-- No record before the recLSN touches the page in
the DPT's sense: the head of the scan (positions
below the DPT entry) contains only records the DPT
skipped. -/
theorem not_analysis_touch_of_mem_take {p : PageId}
    (R' : List LogRecord) (ρ : Nat)
    (hdpt : Model.alookup (Analysis.trueTables R').dpt p
      = some ρ) :
    ∀ x ∈ tagLsn 0 (R'.take ρ),
      ¬ (Analysis.touchesPage x.2 = true
        ∧ x.2.pageId = p) := by
  obtain ⟨hρlen, -, -, -, -, hmin⟩ :=
    dpt_head_facts R' ρ hdpt
  intro x hx hcon
  obtain ⟨ℓ, r⟩ := x
  obtain ⟨i, -, hmem⟩ := mem_tagLsn.mp hx
  obtain ⟨-, hi2, hget⟩ :=
    (Analysis.mem_tagFrom 0 i r _).mp hmem
  have hiρ : i < ρ := by
    rw [List.length_take] at hi2
    omega
  have hget' : R'[i]? = some r := by
    have h := hget
    simp only [Nat.sub_zero] at h
    rw [List.getElem?_take, if_pos hiρ] at h
    exact h
  have htag : (i, r) ∈ Analysis.tagFrom 0 R' :=
    (Analysis.mem_tagFrom 0 i r R').mpr
      ⟨Nat.zero_le _, by omega, hget'⟩
  have hmemTR : (i, r) ∈ Analysis.touchRecords R' p :=
    List.mem_filter.mpr ⟨htag, by
      show (Analysis.touchesPage r
        && (r.pageId == p)) = true
      rw [Bool.and_eq_true]
      exact ⟨hcon.1, by
        rw [hcon.2]
        exact decide_eq_true rfl⟩⟩
  have hle : ρ ≤ i := hmin _ hmemTR
  omega

/-! ### The head phase of the bridge

Over the head of the scan (positions below the
recLSN), every fold-touching record is a spanless
CLR, so the gated fold from the durable image only
ever restamps it: the result agrees off-stamp with
the durable image, is page-sized, and — while the
durable stamp is below the recLSN — keeps a stamp
below the recLSN (each step's new stamp is its
record's position, itself below the recLSN). -/

theorem gatedFold_agree_of_clr_only {p : PageId} :
    ∀ (L : List (Lsn × LogRecord)) (σ σ₁ : PageStore)
      (d : PageImage) (ρ : Nat),
      σ p = some d → d.size = kPageSize →
      TreePage.pageLsnOf d < UInt64.ofNat ρ →
      (∀ x ∈ L, x.1 < UInt64.ofNat ρ) →
      (∀ x ∈ L, Touching x.2 p →
        x.2.type = .clr ∧ x.2.spans = #[]) →
      gatedFold L σ = some σ₁ →
      ∃ h, σ₁ p = some h ∧ AgreeOffStamp h d ∧
        h.size = kPageSize ∧
        TreePage.pageLsnOf h < UInt64.ofNat ρ := by
  intro L
  induction L with
  | nil =>
    intro σ σ₁ d ρ hσp hd hlt _ _ hfold
    have e : σ₁ = σ :=
      (Option.some.inj (show some σ = some σ₁ from hfold)).symm
    exact ⟨d, by rw [e]; exact hσp, agreeOffStamp_refl d,
      hd, hlt⟩
  | cons lr L ih =>
    obtain ⟨ℓ, r⟩ := lr
    intro σ σ₁ d ρ hσp hd hlt htag hclr hfold
    rw [gatedFold_cons] at hfold
    cases hstep : gatedStep r ℓ σ with
    | none =>
      rw [hstep] at hfold
      cases hfold
    | some σ₁' =>
      have hfold' : gatedFold L σ₁' = some σ₁ := by
        rw [hstep] at hfold
        exact hfold
      by_cases ht : Touching r p
      · obtain ⟨htype, hspans⟩ :=
          hclr _ List.mem_cons_self ht
        have hσr : σ r.pageId = some d := by
          have e : σ r.pageId = σ p := congrArg σ ht.2
          rw [e]
          exact hσp
        obtain ⟨img, himg⟩ :
            ∃ img, gatedEffect ℓ r d = some img := by
          by_cases he : ∃ img, gatedEffect ℓ r d = some img
          · exact he
          · exfalso
            apply he
            cases heff : gatedEffect ℓ r d with
            | none =>
              have hnone : gatedStep r ℓ σ = none := by
                unfold gatedStep
                simp only [hσr, heff]
              rw [hnone] at hstep
              cases hstep
            | some img => exact ⟨img, rfl⟩
        have hσ₁' : σ₁' p = some img := by
          have h1 := gatedStep_at_page hstep hσr himg
          rwa [ht.2] at h1
        by_cases hg : TreePage.pageLsnOf d < ℓ
        · have hge : gatedEffect ℓ r d = redoEffect ℓ r d := by
            unfold gatedEffect
            rw [if_pos hg]
          rw [hge] at himg
          have hredo : redoEffect ℓ r d
              = some (TreePage.setPageLsn d ℓ) := by
            rw [redoEffect_eq_span ℓ r d (Or.inr htype),
              hspans, spliceSpans_empty d hd]
          rw [hredo] at himg
          have himg' : img = TreePage.setPageLsn d ℓ :=
            (Option.some.inj himg).symm
          have hsz' : (TreePage.setPageLsn d ℓ).size
              = kPageSize := by
            rw [size_setPageLsn]
            exact hd
          obtain ⟨h, hh1, hh2, hh3, hh4⟩ := ih σ₁' σ₁
            (TreePage.setPageLsn d ℓ) ρ
            (by rwa [himg'] at hσ₁') hsz'
            (by
              rw [pageLsnOf_setPageLsn d ℓ hd]
              exact htag _ List.mem_cons_self)
            (fun x hx => htag x (List.mem_cons_of_mem _ hx))
            (fun x hx => hclr x (List.mem_cons_of_mem _ hx))
            hfold'
          exact ⟨h, hh1,
            agreeOffStamp_trans hh2
              (agreeOffStamp_setPageLsn d d ℓ
                (agreeOffStamp_refl d)) hh3 hsz',
            hh3, hh4⟩
        · have hge : gatedEffect ℓ r d = some d := by
            unfold gatedEffect
            rw [if_neg hg]
          rw [hge] at himg
          have himg' : img = d := (Option.some.inj himg).symm
          obtain ⟨h, hh1, hh2, hh3, hh4⟩ := ih σ₁' σ₁ d ρ
            (by rwa [himg'] at hσ₁') hd hlt
            (fun x hx => htag x (List.mem_cons_of_mem _ hx))
            (fun x hx => hclr x (List.mem_cons_of_mem _ hx))
            hfold'
          exact ⟨h, hh1, hh2, hh3, hh4⟩
      · have hσ₁' : σ₁' p = σ p :=
          gatedStep_eq_of_not_touching hstep ht
        obtain ⟨h, hh1, hh2, hh3, hh4⟩ := ih σ₁' σ₁ d ρ
          (by rw [hσ₁']; exact hσp) hd hlt
          (fun x hx => htag x (List.mem_cons_of_mem _ hx))
          (fun x hx => hclr x (List.mem_cons_of_mem _ hx))
          hfold'
        exact ⟨h, hh1, hh2, hh3, hh4⟩

/-! ### The bridge

Redo from the DPT recLSN reproduces the full redo:
the gated fold over the whole prefix from the
durable store ends at `p` exactly where the gated
fold started at the recLSN ends. The split of the
prefix at the recLSN is the head/tail decomposition
of `tagLsn_split`. On the head, the only discrepancy
between the two scans is which records the fold's
step relation counts as touching: spanless CLRs,
which the head lemma shows are restamps at worst.

Case A (the durable stamp is at or above the
recLSN): every head record's LSN is at most the
durable stamp, so phase 1 of the repeat-history
argument leaves the durable image in place over the
head, and per-page congruence finishes.

Case B (the durable stamp is below the recLSN): the
head turns the durable image into a restamp `h`
agreeing off-stamp with it; the semantic chain's
image `bρ` at the recLSN agrees off-stamp with the
durable image too — the segment between the durable
cut and the recLSN is CLR-only on one side and
gate-closed on the other, by where the two cuts sit
— and the recLSN record itself is a genuine touch,
applied identically from `h` and from `d` (both
gates open), after which per-page congruence
finishes. -/

theorem gatedFold_from_recLsn {p : PageId}
    (R' : List LogRecord) (T₁ T₂ : List (Lsn × LogRecord))
    (b b₁ z d : PageImage) (σd σ' σ'' : PageStore) (ρ : Nat)
    (hfit : R'.length < 2 ^ 64)
    (hT : tagLsn 0 R' = T₁ ++ T₂)
    (hchain₁ : MatchesFrom p b T₁ b₁)
    (hchain₂ : MatchesFrom p b₁ T₂ z)
    (hb : b.size = kPageSize) (hd : d.size = kPageSize)
    (hσd : σd p = some d)
    (hAg : AgreeOffStamp d b₁)
    (hclosed : ∀ x ∈ T₁, Touching x.2 p →
      x.1 ≤ TreePage.pageLsnOf d)
    (hdpt : Model.alookup (Analysis.trueTables R').dpt p
      = some ρ)
    (hg : gatedFold (tagLsn 0 R') σd = some σ')
    (hs : gatedFold (tagLsn ρ (R'.drop ρ)) σd = some σ'') :
    σ' p = σ'' p := by
  obtain ⟨hρlen, r₀, hgetρ, hAt₀, hpid₀, -⟩ :=
    dpt_head_facts R' ρ hdpt
  have hsplit : tagLsn 0 R'
      = tagLsn 0 (R'.take ρ) ++ tagLsn ρ (R'.drop ρ) :=
    tagLsn_split R' ρ
  rw [hsplit, gatedFold_append] at hg
  cases hgH : gatedFold (tagLsn 0 (R'.take ρ)) σd with
  | none =>
    rw [hgH] at hg
    cases hg
  | some σH =>
    have hgS : gatedFold (tagLsn ρ (R'.drop ρ)) σH
        = some σ' := by
      rw [hgH] at hg
      exact hg
    by_cases hcase : TreePage.pageLsnOf d < UInt64.ofNat ρ
    · -- Case B: the durable stamp is below the recLSN.
      obtain ⟨h, hσH, hAgh, hhsz, hhlt⟩ :=
        gatedFold_agree_of_clr_only _ σd σH d ρ hσd hd hcase
          (by
            intro x hx
            obtain ⟨ℓ, r⟩ := x
            obtain ⟨i, hx1, hmem⟩ := mem_tagLsn.mp hx
            obtain ⟨-, hi2, -⟩ :=
              (Analysis.mem_tagFrom 0 i r _).mp hmem
            have hiρ : i < ρ := by
              rw [List.length_take] at hi2
              omega
            show ℓ < UInt64.ofNat ρ
            rw [hx1]
            exact lsn_lt_ofNat (by omega) (by omega) hiρ)
          (by
            intro x hx ht
            exact clr_only_of_not_analysis_touch ht
              (fun hcon => not_analysis_touch_of_mem_take R' ρ
                hdpt x hx ⟨hcon, ht.2⟩))
          hgH
      have hchainT : MatchesFrom p b (tagLsn 0 R') z := by
        have hch := MatchesFrom.append hchain₁ hchain₂
        rwa [← hT] at hch
      rw [hsplit] at hchainT
      obtain ⟨bρ, hchainH, hchainS⟩ :=
        MatchesFrom.split hchainT
      have hbρ : bρ.size = kPageSize :=
        MatchesFrom.size hchainH hb
      have hb₁ : b₁.size = kPageSize :=
        MatchesFrom.size hchain₁ hb
      have hHlen : (tagLsn 0 (R'.take ρ)).length = ρ := by
        rw [tagLsn_length,
          List.length_take_of_le (Nat.le_of_lt hρlen)]
      have hHT : (tagLsn 0 R').take ρ
          = tagLsn 0 (R'.take ρ) := by
        have htake := List.take_left
          (l₁ := tagLsn 0 (R'.take ρ))
          (l₂ := tagLsn ρ (R'.drop ρ))
        rw [← hsplit] at htake
        rwa [hHlen] at htake
      have hT₁T : T₁ = (tagLsn 0 R').take T₁.length := by
        have htake := List.take_left (l₁ := T₁) (l₂ := T₂)
        rw [← hT] at htake
        exact htake.symm
      have hAgdbρ : AgreeOffStamp d bρ := by
        by_cases hn₁ : T₁.length ≤ ρ
        · have hT₁H : T₁
              = (tagLsn 0 (R'.take ρ)).take T₁.length := by
            have e1 : (tagLsn 0 (R'.take ρ)).take T₁.length
                = (tagLsn 0 R').take T₁.length := by
              rw [← hHT, List.take_take,
                Nat.min_eq_left hn₁]
            rw [e1, ← hT₁T]
          have hHsplit : tagLsn 0 (R'.take ρ)
              = T₁ ++ (tagLsn 0 (R'.take ρ)).drop
                  T₁.length := by
            have htd := List.take_append_drop T₁.length
              (tagLsn 0 (R'.take ρ))
            rw [← hT₁H] at htd
            exact htd.symm
          rw [hHsplit] at hchainH
          obtain ⟨b₁', hchainT₁', hchainM⟩ :=
            MatchesFrom.split hchainH
          obtain ⟨hAg₁₁, -, hb₁'⟩ :=
            MatchesFrom.agree_targets hchain₁ hchainT₁'
              (agreeOffStamp_refl b) hb hb
          have hclrM : ∀ x ∈ (tagLsn 0 (R'.take ρ)).drop
                T₁.length,
              Touching x.2 p →
              x.2.type = .clr ∧ x.2.spans = #[] := by
            intro x hx ht
            have hxH : x ∈ tagLsn 0 (R'.take ρ) :=
              List.mem_of_mem_drop hx
            exact clr_only_of_not_analysis_touch ht
              (fun hcon => not_analysis_touch_of_mem_take R' ρ
                hdpt x hxH ⟨hcon, ht.2⟩)
          obtain ⟨hAgρ₁, -⟩ :=
            MatchesFrom.agree_of_clr_only hchainM hb₁' hclrM
          exact agreeOffStamp_trans
            (agreeOffStamp_trans hAg hAg₁₁ hd hb₁)
            (agreeOffStamp_symm hAgρ₁ hbρ hb₁') hd hb₁'
        · have hn₁' : ρ < T₁.length := Nat.lt_of_not_ge hn₁
          have hT₁ρ : T₁.take ρ = tagLsn 0 (R'.take ρ) := by
            have h1 : ((tagLsn 0 R').take T₁.length).take ρ
                = (tagLsn 0 R').take ρ := by
              rw [List.take_take,
                Nat.min_eq_left (Nat.le_of_lt hn₁')]
            rw [hHT, ← hT₁T] at h1
            exact h1
          have hT₁split : T₁
              = tagLsn 0 (R'.take ρ) ++ T₁.drop ρ := by
            have htd := List.take_append_drop ρ T₁
            rw [hT₁ρ] at htd
            exact htd.symm
          rw [hT₁split] at hchain₁
          obtain ⟨bρ', hchainH', hchainM⟩ :=
            MatchesFrom.split hchain₁
          obtain ⟨hAgρρ, -, hbρ'⟩ :=
            MatchesFrom.agree_targets hchainH hchainH'
              (agreeOffStamp_refl b) hb hb
          have hntM : ∀ x ∈ T₁.drop ρ, ¬ Touching x.2 p := by
            intro x hx ht
            have hxT₁ : x ∈ T₁ := List.mem_of_mem_drop hx
            have hle : x.1 ≤ TreePage.pageLsnOf d :=
              hclosed x hxT₁ ht
            have hxdrop : x ∈ (tagLsn 0 R').drop ρ := by
              have e : T₁.drop ρ
                  = ((tagLsn 0 R').drop ρ).take
                    (T₁.length - ρ) := by
                have e1 : ((tagLsn 0 R').take T₁.length).drop ρ
                    = ((tagLsn 0 R').drop ρ).take
                      (T₁.length - ρ) :=
                  List.drop_take
                rwa [← hT₁T] at e1
              rw [e] at hx
              exact List.mem_of_mem_take hx
            rw [tagLsn_drop] at hxdrop
            obtain ⟨ℓ, r⟩ := x
            obtain ⟨i, hx1, hmem⟩ := mem_tagLsn.mp hxdrop
            obtain ⟨hiρ, hi2, -⟩ :=
              (Analysis.mem_tagFrom (0 + ρ) i r _).mp hmem
            rw [List.length_drop] at hi2
            have hiρ' : ρ ≤ i := by simpa using hiρ
            have hge : UInt64.ofNat ρ ≤ UInt64.ofNat i :=
              lsn_le_ofNat (by omega) (by omega) hiρ'
            have hgt : TreePage.pageLsnOf d < (ℓ, r).1 := by
              show TreePage.pageLsnOf d < ℓ
              rw [hx1]
              exact lsn_lt_of_lt_of_le hcase hge
            exact lsn_not_lt_of_le hle hgt
          have hb₁eq : b₁ = bρ' :=
            MatchesFrom.eq_of_no_touch hchainM hntM
          have hAg' : AgreeOffStamp d bρ' := by
            rwa [hb₁eq] at hAg
          exact agreeOffStamp_trans hAg'
            (agreeOffStamp_symm hAgρρ hbρ hbρ') hd hbρ'
      have hAghbρ : AgreeOffStamp h bρ :=
        agreeOffStamp_trans hAgh hAgdbρ hhsz hd
      have hdrop : R'.drop ρ = r₀ :: R'.drop (ρ + 1) := by
        have h1 : R'[ρ]'hρlen = r₀ := by
          have h2 : R'[ρ]? = some (R'[ρ]'hρlen) :=
            List.getElem?_eq_getElem hρlen
          rw [hgetρ] at h2
          exact (Option.some.inj h2).symm
        have h3 := List.getElem_cons_drop hρlen
        rw [h1] at h3
        exact h3.symm
      have hS : tagLsn ρ (R'.drop ρ)
          = (UInt64.ofNat ρ, r₀)
            :: tagLsn (ρ + 1) (R'.drop (ρ + 1)) := by
        rw [hdrop, tagLsn_cons]
      rw [hS] at hchainS hgS hs
      rcases MatchesFrom.cons_cases hchainS with
        ⟨hskip₀, -⟩ | ⟨bnext, ht₀, hsm₀, hszn, htailS⟩
      · exact absurd (touching_of_analysis_touch hAt₀ hpid₀)
          hskip₀
      · rw [gatedFold_cons] at hgS hs
        cases hgstep : gatedStep r₀ (UInt64.ofNat ρ) σH with
        | none =>
          rw [hgstep] at hgS
          cases hgS
        | some σ2H =>
          cases hsstep : gatedStep r₀ (UInt64.ofNat ρ) σd with
          | none =>
            rw [hsstep] at hs
            cases hs
          | some σ2d =>
            have hgS' : gatedFold (tagLsn (ρ + 1)
                (R'.drop (ρ + 1))) σ2H = some σ' := by
              rw [hgstep] at hgS
              exact hgS
            have hs' : gatedFold (tagLsn (ρ + 1)
                (R'.drop (ρ + 1))) σ2d = some σ'' := by
              rw [hsstep] at hs
              exact hs
            obtain ⟨Ah, hAh, hAgAh, hAsz_h, hAstamp_h⟩ :=
              gatedStep_touch hgstep hσH hhsz hAghbρ hbρ
                hszn ht₀ hsm₀ hhlt
            obtain ⟨Ad, hAd, hAgAd, hAsz_d, hAstamp_d⟩ :=
              gatedStep_touch hsstep hσd hd hAgdbρ hbρ hszn
                ht₀ hsm₀ hcase
            have hAA : Ah = Ad :=
              eq_of_agreeOffStamp_of_pageLsnOf_eq
                (agreeOffStamp_trans hAgAh
                  (agreeOffStamp_symm hAgAd hAsz_d hszn)
                  hAsz_h hszn)
                hAsz_h hAsz_d (by rw [hAstamp_h, hAstamp_d])
            have hEq : σ2H p = σ2d p := by
              rw [hAh, hAA, hAd]
            exact gatedFold_at_congr _ _ _ _ _ hEq hgS' hs'
    · -- Case A: the durable stamp is at or above the
      -- recLSN.
      have hρle : UInt64.ofNat ρ ≤ TreePage.pageLsnOf d := by
        have h1 : (UInt64.ofNat ρ).toNat
            ≤ (TreePage.pageLsnOf d).toNat :=
          Nat.le_of_not_lt (fun hlt => hcase hlt)
        exact h1
      have hclosedH : ∀ x ∈ tagLsn 0 (R'.take ρ),
          Touching x.2 p → x.1 ≤ TreePage.pageLsnOf d := by
        intro x hx _
        obtain ⟨ℓ, r⟩ := x
        obtain ⟨i, hx1, hmem⟩ := mem_tagLsn.mp hx
        obtain ⟨-, hi2, -⟩ :=
          (Analysis.mem_tagFrom 0 i r _).mp hmem
        have hiρ : i < ρ := by
          rw [List.length_take] at hi2
          omega
        have hlt : (ℓ, r).1 < TreePage.pageLsnOf d := by
          show ℓ < TreePage.pageLsnOf d
          rw [hx1]
          exact lsn_lt_of_lt_of_le
            (lsn_lt_ofNat (by omega) (by omega) hiρ) hρle
        exact lsn_le_of_lt hlt
      have hσH : σH p = some d :=
        gatedFold_eq_of_gate_closed _ σd σH d hσd hclosedH hgH
      exact gatedFold_at_congr _ _ _ _ _
        (by rw [hσH, hσd]) hgS hs

end RedoHistory
