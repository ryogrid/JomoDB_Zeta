/-
S1.6 — the `spliceSpans` tie (PROOF-PLAN F-10, mandatory).

The model's page-effect function for Update/CLR redo and undo is
the implementation's own `JomoDB.spliceSpans`
(`JomoDB/PageDiff.lean`): this file defines a structural,
list-based counterpart `spliceModel` and proves it equal to the
implementation function (`spliceSpans_eq_model`), then proves
the forward/backward splice laws for span lists in the form the
recovery argument uses, and finally the diff laws for
`JomoDB.diffPageSpans`: splicing a diff forward reconstructs the
(after-stamp-normalised) after-image, and splicing it backward
reconstructs the before-image.
-/
import JomoDB.PageDiff
import Proofs.Bytes

namespace SpliceTie

open JomoDB

/-! ## The proof-side splice model -/

/-- The structural fold behind `spliceModel`: thread the output
bytes and the cursor through the span list, failing (`none`) on
exactly the implementation's per-span check — a span that starts
before the cursor or whose replaced range runs past the page. -/
def spliceFrom (image : PageImage) (forward : Bool) :
    List LogSpan → ByteArray → Nat → Option (ByteArray × Nat)
  | [], out, cursor => some (out, cursor)
  | span :: rest, out, cursor =>
    let replaced := if forward then span.before else span.after
    let replacement := if forward then span.after else span.before
    let off := span.offset.toNat
    if off < cursor ∨ off + replaced.size > kPageSize then none
    else spliceFrom image forward rest
      ((out ++ image.extract cursor off) ++ replacement)
      (off + replaced.size)

/-- The proof-side splice: the fold, the tail append, and the
implementation's final whole-page size check. -/
def spliceModel (image : PageImage) (spans : List LogSpan)
    (forward : Bool) : Option PageImage :=
  match spliceFrom image forward spans ByteArray.empty 0 with
  | none => none
  | some (out, cursor) =>
    let out := out ++ image.extract cursor image.size
    if out.size = kPageSize then some out else none

/-- The total byte assembly behind the splice (no checks): what
the splice produces whenever it succeeds. -/
def spliceBytesFrom (image : PageImage) (forward : Bool) :
    List LogSpan → ByteArray → Nat → ByteArray
  | [], out, cursor => out ++ image.extract cursor image.size
  | span :: rest, out, cursor =>
    spliceBytesFrom image forward rest
      ((out ++ image.extract cursor span.offset.toNat) ++
        (if forward then span.after else span.before))
      (span.offset.toNat +
        (if forward then span.before else span.after).size)

/-- The total byte assembly from the start of the page. -/
def spliceBytes (image : PageImage) (spans : List LogSpan)
    (forward : Bool) : ByteArray :=
  spliceBytesFrom image forward spans ByteArray.empty 0

/-- When the checked fold succeeds, the total assembly is the
fold's output plus the tail. -/
theorem spliceBytesFrom_of_spliceFrom (image : PageImage)
    (forward : Bool) :
    ∀ (spans : List LogSpan) (out : ByteArray) (cursor : Nat)
      (out' : ByteArray) (cursor' : Nat),
      spliceFrom image forward spans out cursor = some (out', cursor') →
      spliceBytesFrom image forward spans out cursor =
        out' ++ image.extract cursor' image.size := by
  intro spans
  induction spans with
  | nil =>
    intro out cursor out' cursor' h
    cases h
    rfl
  | cons span rest ih =>
    intro out cursor out' cursor' h
    by_cases herr : span.offset.toNat < cursor ∨
        span.offset.toNat +
          (if forward then span.before else span.after).size >
            kPageSize
    · simp only [spliceFrom, herr, ↓reduceIte] at h
      cases h
    · have h2 : spliceFrom image forward (span :: rest) out cursor =
          spliceFrom image forward rest
            ((out ++ image.extract cursor span.offset.toNat) ++
              (if forward then span.after else span.before))
            (span.offset.toNat +
              (if forward then span.before else span.after).size) := by
        simp only [spliceFrom, herr, ↓reduceIte]
      rw [h2] at h
      exact ih _ _ _ _ h

/-- When the model splice succeeds, its value is the total
assembly. -/
theorem spliceModel_eq_spliceBytes (image : PageImage)
    (spans : List LogSpan) (forward : Bool) (out : PageImage)
    (h : spliceModel image spans forward = some out) :
    spliceBytes image spans forward = out ∧ out.size = kPageSize := by
  unfold spliceModel at h
  cases hfrom : spliceFrom image forward spans ByteArray.empty 0 with
  | none => rw [hfrom] at h; cases h
  | some p =>
    obtain ⟨out', cursor'⟩ := p
    rw [hfrom] at h
    dsimp only at h
    by_cases hsize : (out' ++ image.extract cursor' image.size).size
        = kPageSize
    · rw [if_pos hsize] at h
      cases h
      exact ⟨spliceBytesFrom_of_spliceFrom image forward spans
        ByteArray.empty 0 out' cursor' hfrom, hsize⟩
    · rw [if_neg hsize] at h
      cases h

/-! ## The tie to the implementation's loop

`spliceSpans` compiles to a `forIn` over the span array in `Id`,
with state `(Option (Result PageImage) × ByteArray × Nat)`: the
first component is the early-return slot (a span that fails the
check ends the loop with the corrupt error there), the other two
are the output bytes and the cursor.  The characterisation below
is proved for an abstract step function satisfying the one-step
equation, then instantiated with the implementation's step. -/

/-- The one-step equation the implementation's loop step
satisfies, and the characterisation of the whole loop by the
proof-side fold `spliceFrom`. -/
theorem forIn_spliceFrom_gen (image : PageImage) (forward : Bool)
    (step : LogSpan → Option (Result PageImage) × ByteArray × Nat →
      Id (ForInStep (Option (Result PageImage) × ByteArray × Nat)))
    (hstep : ∀ (span : LogSpan) (out : ByteArray) (cursor : Nat),
      step span (none, out, cursor) =
        if span.offset.toNat < cursor ∨
            span.offset.toNat +
              (if forward then span.before else span.after).size >
                kPageSize then
          pure (.done (some (.error { error := .corrupt }), out,
            cursor))
        else
          pure (.yield (none,
            (out ++ image.extract cursor span.offset.toNat) ++
              (if forward then span.after else span.before),
            span.offset.toNat +
              (if forward then span.before else span.after).size))) :
    ∀ (spans : List LogSpan) (out : ByteArray) (cursor : Nat),
      (∀ out' cursor',
        spliceFrom image forward spans out cursor
            = some (out', cursor') →
        forIn spans (none, out, cursor) step
          = (none, out', cursor')) ∧
      (spliceFrom image forward spans out cursor = none →
        ∃ outF cursorF,
          forIn spans (none, out, cursor) step =
            (some (.error { error := .corrupt }), outF, cursorF)) := by
  intro spans
  induction spans with
  | nil =>
    intro out cursor
    refine ⟨fun out' cursor' h => ?_, fun h => ?_⟩
    · cases h
      show forIn ([] : List LogSpan) (none, out, cursor) step
          = (none, out, cursor)
      rw [List.forIn_nil]
      rfl
    · cases h
  | cons span rest ih =>
    intro out cursor
    by_cases herr : span.offset.toNat < cursor ∨
        span.offset.toNat +
          (if forward then span.before else span.after).size >
            kPageSize
    · refine ⟨fun out' cursor' h => ?_, fun _ => ?_⟩
      · have hnone : spliceFrom image forward (span :: rest) out
            cursor = none := by
          simp only [spliceFrom, herr, ↓reduceIte]
        rw [hnone] at h
        cases h
      · refine ⟨out, cursor, ?_⟩
        rw [List.forIn_cons, hstep, if_pos herr]
        rfl
    · have hfrom : spliceFrom image forward (span :: rest) out
          cursor =
          spliceFrom image forward rest
            ((out ++ image.extract cursor span.offset.toNat) ++
              (if forward then span.after else span.before))
            (span.offset.toNat +
              (if forward then span.before else span.after).size) := by
        simp only [spliceFrom, herr, ↓reduceIte]
      constructor
      · intro out' cursor' h
        rw [hfrom] at h
        have hfor := (ih _ _).1 out' cursor' h
        rw [List.forIn_cons, hstep, if_neg herr]
        exact hfor
      · intro h
        rw [hfrom] at h
        obtain ⟨outF, cursorF, hfor⟩ := (ih _ _).2 h
        refine ⟨outF, cursorF, ?_⟩
        rw [List.forIn_cons, hstep, if_neg herr]
        exact hfor

/-- The implementation's loop step (the lambda in the compiled
body of `spliceSpans`) satisfies the one-step equation: its
`decide`-form check is the model's disjunction, and its state
updates are the model's. -/
theorem spliceStep_eq (image : PageImage) (forward : Bool)
    (span : LogSpan) (out : ByteArray) (cursor : Nat) :
    ((fun (span : LogSpan)
        (__s : Option (Result PageImage) × ByteArray × Nat) =>
      have __s := __s.snd
      have out := __s.fst
      have cursor := __s.snd
      have replaced := if forward = true then span.before
        else span.after
      have replacement := if forward = true then span.after
        else span.before
      have off := span.offset.toNat
      if (decide (off < cursor) ||
          decide (off + replaced.size > kPageSize)) = true then
        pure (ForInStep.done
          (some (Except.error { error := Error.corrupt }), out,
            cursor))
      else
        have out := out ++ ByteArray.extract image cursor off
        have out := out ++ replacement
        have cursor := off + replaced.size
        pure (ForInStep.yield (none, out, cursor))) :
      LogSpan → Option (Result PageImage) × ByteArray × Nat →
        Id (ForInStep (Option (Result PageImage) × ByteArray × Nat)))
      span (none, out, cursor) =
    if span.offset.toNat < cursor ∨
        span.offset.toNat +
          (if forward then span.before else span.after).size >
            kPageSize then
      pure (.done (some (.error { error := .corrupt }), out, cursor))
    else
      pure (.yield (none,
        (out ++ image.extract cursor span.offset.toNat) ++
          (if forward then span.after else span.before),
        span.offset.toNat +
          (if forward then span.before else span.after).size)) := by
  by_cases herr : span.offset.toNat < cursor ∨
      span.offset.toNat +
        (if forward then span.before else span.after).size > kPageSize
  · rw [if_pos herr]
    show (if (decide (span.offset.toNat < cursor) ||
        decide (span.offset.toNat +
          (if forward = true then span.before else span.after).size
            > kPageSize)) = true then
      pure (ForInStep.done
        (some (Except.error { error := Error.corrupt } :
          Result PageImage), out, cursor))
      else pure (ForInStep.yield (none,
        (out ++ image.extract cursor span.offset.toNat) ++
          (if forward = true then span.after else span.before),
        span.offset.toNat +
          (if forward = true then span.before
            else span.after).size))) = _
    rw [if_pos (by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact herr)]
  · rw [if_neg herr]
    show (if (decide (span.offset.toNat < cursor) ||
        decide (span.offset.toNat +
          (if forward = true then span.before else span.after).size
            > kPageSize)) = true then
      pure (ForInStep.done
        (some (Except.error { error := Error.corrupt } :
          Result PageImage), out, cursor))
      else pure (ForInStep.yield (none,
        (out ++ image.extract cursor span.offset.toNat) ++
          (if forward = true then span.after else span.before),
        span.offset.toNat +
          (if forward = true then span.before
            else span.after).size))) = _
    rw [if_neg (by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact herr)]

/-- The tie (F-10): the model's page-effect function IS the
implementation's `spliceSpans`. -/
theorem spliceSpans_eq_model (image : PageImage)
    (spans : Array LogSpan) (forward : Bool) :
    spliceSpans image spans forward =
      match spliceModel image spans.toList forward with
      | some out => .ok out
      | none => .error { error := .corrupt } := by
  have hgen := forIn_spliceFrom_gen image forward
    ((fun (span : LogSpan)
        (__s : Option (Result PageImage) × ByteArray × Nat) =>
      have __s := __s.snd
      have out := __s.fst
      have cursor := __s.snd
      have replaced := if forward = true then span.before
        else span.after
      have replacement := if forward = true then span.after
        else span.before
      have off := span.offset.toNat
      if (decide (off < cursor) ||
          decide (off + replaced.size > kPageSize)) = true then
        pure (ForInStep.done
          (some (Except.error { error := Error.corrupt }), out,
            cursor))
      else
        have out := out ++ ByteArray.extract image cursor off
        have out := out ++ replacement
        have cursor := off + replaced.size
        pure (ForInStep.yield (none, out, cursor))) :
      LogSpan → Option (Result PageImage) × ByteArray × Nat →
        Id (ForInStep (Option (Result PageImage) × ByteArray × Nat)))
    (fun span out cursor => spliceStep_eq image forward span out cursor)
    spans.toList ByteArray.empty 0
  unfold spliceSpans
  dsimp only
  dsimp only at hgen
  rw [← Array.forIn_toList]
  cases hfrom : spliceFrom image forward spans.toList
      ByteArray.empty 0 with
  | none =>
    obtain ⟨outF, cursorF, hfor⟩ := hgen.2 hfrom
    have hm : spliceModel image spans.toList forward = none := by
      simp only [spliceModel, hfrom]
    rw [hfor, hm]
    rfl
  | some p =>
    obtain ⟨out', cursor'⟩ := p
    have hfor := hgen.1 out' cursor' hfrom
    rw [hfor]
    show (if ((out' ++ image.extract cursor' image.size).size
          != kPageSize) = true
        then (Except.error { error := .corrupt } : Result PageImage)
        else (Except.ok (out' ++ image.extract cursor' image.size) :
          Result PageImage)) =
      match spliceModel image spans.toList forward with
      | some out => Except.ok out
      | none => Except.error { error := .corrupt }
    by_cases hsize : (out' ++ image.extract cursor' image.size).size
        = kPageSize
    · have hm : spliceModel image spans.toList forward =
          some (out' ++ image.extract cursor' image.size) := by
        unfold spliceModel
        rw [hfrom]
        dsimp only
        rw [if_pos hsize]
      rw [hm, if_neg (show ¬ ((out' ++
          image.extract cursor' image.size).size != kPageSize) = true
        from fun hb => bne_iff_ne.mp hb hsize)]
    · have hm : spliceModel image spans.toList forward = none := by
        unfold spliceModel
        rw [hfrom]
        dsimp only
        rw [if_neg hsize]
      rw [hm, if_pos (show ((out' ++
            image.extract cursor' image.size).size != kPageSize) = true
          from bne_iff_ne.mpr hsize)]

/-! ## The splice laws

The forward/backward laws are proved for the total assembly
first: if the spans are ordered along the fold, each span's
replaced range holds the source image's bytes and its
replacement range holds the target's, and source and target
agree outside every span, then the assembly is the target. -/

/-- Byte extensionality for `ByteArray` through `getElem!`. -/
theorem byteArray_ext_getElem! {a b : ByteArray}
    (hsize : a.size = b.size)
    (h : ∀ i, i < a.size → a[i]! = b[i]!) : a = b := by
  apply ByteArray.ext
  apply Array.ext
  · exact hsize
  · intro i hi1 hi2
    have h1 : a[i]! = b[i]! := h i hi1
    rw [getElem!_pos a i hi1, getElem!_pos b i hi2] at h1
    exact h1

/-- Bytes of an extract inside the extracted range. -/
theorem extract_getElem! (s : ByteArray) (a b j : Nat)
    (h1 : a + j < b) (h2 : a + j < s.size) :
    (s.extract a b)[j]! = s[a + j]! := by
  have hsp : j < (s.extract a b).size := by
    rw [ByteArray.size_extract]; omega
  rw [getElem!_pos (s.extract a b) j hsp, getElem!_pos s (a + j) h2]
  exact ByteArray.getElem_extract hsp

/-- Extracting the whole array is the identity. -/
theorem extract_self (s : ByteArray) : s.extract 0 s.size = s := by
  have hs : (s.extract 0 s.size).size = s.size := by
    rw [ByteArray.size_extract]; simp
  apply byteArray_ext_getElem! hs
  intro i hi
  rw [hs] at hi
  rw [extract_getElem! s 0 s.size i (by omega) (by omega)]
  simp

/-- A span is *correct* for a source→target splice in the given
direction: equal-length overwrite, its replaced range holds the
source's bytes, its replacement range holds the target's. -/
def SpanOK (image target : PageImage) (forward : Bool)
    (span : LogSpan) : Prop :=
  (if forward then span.before else span.after).size =
    (if forward then span.after else span.before).size ∧
  span.offset.toNat +
    (if forward then span.before else span.after).size
      ≤ kPageSize ∧
  (if forward then span.before else span.after) =
    image.extract span.offset.toNat
      (span.offset.toNat +
        (if forward then span.before else span.after).size) ∧
  (if forward then span.after else span.before) =
    target.extract span.offset.toNat
      (span.offset.toNat +
        (if forward then span.after else span.before).size)

/-- The spans are ordered along the splice fold: each starts no
earlier than the cursor the previous spans left. -/
inductive SpansOrdered (forward : Bool) :
    List LogSpan → Nat → Prop where
  | nil (c : Nat) : SpansOrdered forward [] c
  | cons {span : LogSpan} {rest : List LogSpan} {c : Nat}
      (h1 : c ≤ span.offset.toNat)
      (h2 : SpansOrdered forward rest
        (span.offset.toNat +
          (if forward then span.before else span.after).size)) :
      SpansOrdered forward (span :: rest) c

/-- Every span in an ordered list starts at or after the
list's starting cursor. -/
theorem spansOrdered_le (forward : Bool) :
    ∀ {spans : List LogSpan} {c : Nat},
    SpansOrdered forward spans c →
    ∀ span ∈ spans, c ≤ span.offset.toNat := by
  intro spans c h
  induction h with
  | nil => intro span hspan; cases hspan
  | cons h1 _ ih =>
    intro span hspan
    cases hspan with
    | head => exact h1
    | tail _ hmem =>
      have := ih span hmem
      omega

/-- The replaced range of a correct span fits in the page. -/
theorem spanOK_fits (image target : PageImage) (forward : Bool)
    (span : LogSpan) (h : SpanOK image target forward span) :
    span.offset.toNat +
      (if forward then span.before else span.after).size
        ≤ kPageSize :=
  h.2.1

/-- Ordered correct spans always splice successfully. -/
theorem spliceFrom_success (image target : PageImage)
    (forward : Bool) (himg : image.size = kPageSize) :
    ∀ (spans : List LogSpan) (out : ByteArray) (cursor : Nat),
    SpansOrdered forward spans cursor →
    (∀ span ∈ spans, SpanOK image target forward span) →
    ∃ out' cursor',
      spliceFrom image forward spans out cursor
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
      have hfit := spanOK_fits image target forward span hokspan
      have hcheck : ¬ (span.offset.toNat < cursor ∨
          span.offset.toNat +
            (if forward then span.before else span.after).size >
              kPageSize) := by
        omega
      have hfrom : spliceFrom image forward (span :: rest) out
            cursor =
          spliceFrom image forward rest
            ((out ++ image.extract cursor span.offset.toNat) ++
              (if forward then span.after else span.before))
            (span.offset.toNat +
              (if forward then span.before else span.after).size) := by
        simp only [spliceFrom, hcheck, ↓reduceIte]
      rw [hfrom]
      exact ih _ _ h2 (fun s hs => hok s (by simp [hs]))

/-- The main invariant: the total assembly over ordered, correct
spans, started from the target's prefix, is the target. -/
theorem spliceBytesFrom_target (image target : PageImage)
    (forward : Bool) (himg : image.size = kPageSize)
    (htgt : target.size = kPageSize) :
    ∀ (spans : List LogSpan) (out : ByteArray) (cursor : Nat),
    out = target.extract 0 cursor →
    cursor ≤ kPageSize →
    SpansOrdered forward spans cursor →
    (∀ span ∈ spans, SpanOK image target forward span) →
    (∀ i, cursor ≤ i → i < kPageSize →
      (∀ span ∈ spans, ¬ (span.offset.toNat ≤ i ∧
        i < span.offset.toNat +
          (if forward then span.before else span.after).size)) →
      image[i]! = target[i]!) →
    spliceBytesFrom image forward spans out cursor = target := by
  intro spans
  induction spans with
  | nil =>
    intro out cursor hout hcursor _ _ hcov
    have hgap : image.extract cursor image.size
        = target.extract cursor target.size := by
      apply byteArray_ext_getElem!
      · rw [ByteArray.size_extract, ByteArray.size_extract, himg, htgt]
      · intro j hj
        rw [ByteArray.size_extract, himg] at hj
        rw [extract_getElem! image cursor image.size j (by omega)
          (by omega),
          extract_getElem! target cursor target.size j (by omega)
          (by omega)]
        exact hcov (cursor + j) (by omega) (by omega) (by simp)
    rw [show spliceBytesFrom image forward [] out cursor
        = out ++ image.extract cursor image.size from rfl,
      hout, hgap]
    have happ := ByteArray.extract_eq_extract_append_extract
      (a := target) (i := 0) (k := target.size) cursor (by omega)
      (by omega)
    rw [← happ, extract_self]
  | cons span rest ih =>
    intro out cursor hout hcursor hord hok hcov
    cases hord with
    | cons h1 h2 =>
      have hokspan := hok span (by simp)
      obtain ⟨heq, hfit, hrep, hrepl⟩ := hokspan
      have hgap : image.extract cursor span.offset.toNat
          = target.extract cursor span.offset.toNat := by
        apply byteArray_ext_getElem!
        · rw [ByteArray.size_extract, ByteArray.size_extract,
            himg, htgt]
        · intro j hj
          rw [ByteArray.size_extract, himg] at hj
          rw [extract_getElem! image cursor span.offset.toNat j
            (by omega) (by omega),
            extract_getElem! target cursor span.offset.toNat j
            (by omega) (by omega)]
          apply hcov (cursor + j) (by omega) (by omega)
          intro span' hspan' hinside
          cases hspan' with
          | head =>
            have := hinside.1
            omega
          | tail _ hmem =>
            have hle := spansOrdered_le forward h2 span' hmem
            have := hinside.2
            omega
      have hprefix : (out ++ image.extract cursor span.offset.toNat) ++
            (if forward then span.after else span.before)
          = target.extract 0
              (span.offset.toNat +
                (if forward then span.before else span.after).size) := by
        have hEnd : span.offset.toNat +
              (if forward then span.before else span.after).size
            = span.offset.toNat +
              (if forward then span.after else span.before).size := by
          omega
        rw [← hEnd] at hrepl
        have hsplit := ByteArray.extract_eq_extract_append_extract
          (a := target) (i := 0) (k :=
            span.offset.toNat +
              (if forward then span.before else span.after).size)
          span.offset.toNat (by omega) (by omega)
        rw [hsplit, hout, hgap, hrepl]
        have hsplit2 := ByteArray.extract_eq_extract_append_extract
          (a := target) (i := 0) (k := span.offset.toNat)
          cursor (by omega) (by omega)
        rw [hsplit2]
      have hbytes : spliceBytesFrom image forward (span :: rest)
            out cursor =
          spliceBytesFrom image forward rest
            ((out ++ image.extract cursor span.offset.toNat) ++
              (if forward then span.after else span.before))
            (span.offset.toNat +
              (if forward then span.before else span.after).size) :=
        rfl
      rw [hbytes]
      apply ih _ _ hprefix (by omega) h2
        (fun s hs => hok s (by simp [hs]))
      intro i hi1 hi2 hnin
      apply hcov i (by omega) hi2
      intro span' hspan' hinside
      cases hspan' with
      | head =>
        have := hinside.2
        omega
      | tail _ hmem =>
        exact hnin span' hmem hinside

/-- The forward/backward splice law, in the implementation's
own terms: under the ordering, correctness, and coverage
hypotheses, `spliceSpans` in the given direction reconstructs
the target image.  With `forward = true` this is the redo law;
with `forward = false` (source and target exchanged) it is the
undo law. -/
theorem splice_law (image target : PageImage)
    (spansArr : Array LogSpan) (forward : Bool)
    (himg : image.size = kPageSize)
    (htgt : target.size = kPageSize)
    (hord : SpansOrdered forward spansArr.toList 0)
    (hok : ∀ span ∈ spansArr.toList,
      SpanOK image target forward span)
    (hcov : ∀ i, i < kPageSize →
      (∀ span ∈ spansArr.toList, ¬ (span.offset.toNat ≤ i ∧
        i < span.offset.toNat +
          (if forward then span.before else span.after).size)) →
      image[i]! = target[i]!) :
    spliceSpans image spansArr forward = .ok target := by
  have hsucc := spliceFrom_success image target forward himg
    spansArr.toList ByteArray.empty 0 hord hok
  obtain ⟨out', cursor', hfrom⟩ := hsucc
  have hbytes : spliceBytesFrom image forward spansArr.toList
        ByteArray.empty 0 = target :=
    spliceBytesFrom_target image target forward himg htgt
      spansArr.toList ByteArray.empty 0
      (by
        apply byteArray_ext_getElem!
        · rw [ByteArray.size_extract]; simp
        · intro j hj
          have he : ByteArray.empty.size = 0 := rfl
          omega)
      (by omega) hord hok
      (fun i _ hi hnin => hcov i hi hnin)
  have hmodel : spliceModel image spansArr.toList forward
      = some target := by
    unfold spliceModel
    rw [hfrom]
    dsimp only
    have htail : out' ++ image.extract cursor' image.size
        = target := by
      have h := spliceBytesFrom_of_spliceFrom image forward
        spansArr.toList ByteArray.empty 0 out' cursor' hfrom
      rw [hbytes] at h
      exact h.symm
    rw [htail, if_pos htgt]
  rw [spliceSpans_eq_model, hmodel]

/-! ## The diff: `diffPageSpans`

The two while loops are specified by fuel recursions
(`innerSpec`, `outerSpec`) and tied to the implementation's
`Lean.Loop.forIn` loops by fuel induction through
`Lean.Loop.forIn_eq_of_monadTail`. -/

/-- The inner scan: from `(i, lastDiff)`, advance over a run of
differing bytes (separated by equal stretches of at most
`kCoalesceGap`), returning the position where the run ends and
the last differing position. -/
def innerSpec (before after : ByteArray) :
    Nat → Nat → Nat → Nat × Nat
  | 0, i, ld => (i, ld)
  | fuel + 1, i, ld =>
    if i < kPageSize then
      if after[i]! ≠ before[i]! then
        innerSpec before after fuel (i + 1) i
      else if i - ld > kCoalesceGap then (i, ld)
      else innerSpec before after fuel (i + 1) ld
    else (i, ld)

theorem innerSpec_succ (before after : ByteArray) (fuel i ld : Nat) :
    innerSpec before after (fuel + 1) i ld =
      if i < kPageSize then
        if after[i]! ≠ before[i]! then
          innerSpec before after fuel (i + 1) i
        else if i - ld > kCoalesceGap then (i, ld)
        else innerSpec before after fuel (i + 1) ld
      else (i, ld) :=
  rfl

/-- The inner loop tie, for an abstract step satisfying the
one-step equation. -/
theorem innerLoop_eq_gen (before after : ByteArray)
    (step : Unit → Nat × Nat → Id (ForInStep (Nat × Nat)))
    (hstep : ∀ i ld, step () (i, ld) =
      if i < kPageSize then
        if after[i]! ≠ before[i]! then pure (.yield (i + 1, i))
        else if i - ld > kCoalesceGap then pure (.done (i, ld))
        else pure (.yield (i + 1, ld))
      else pure (.done (i, ld))) :
    ∀ (fuel i ld : Nat), kPageSize - i ≤ fuel →
    Lean.Loop.forIn { } (i, ld) step
      = innerSpec before after fuel i ld := by
  intro fuel
  induction fuel with
  | zero =>
    intro i ld hfuel
    rw [Lean.Loop.forIn_eq_of_monadTail, hstep,
      if_neg (by omega : ¬ i < kPageSize)]
    rfl
  | succ fuel ih =>
    intro i ld hfuel
    rw [Lean.Loop.forIn_eq_of_monadTail, hstep, innerSpec_succ]
    by_cases hi : i < kPageSize
    · rw [if_pos hi, if_pos hi]
      by_cases hd : after[i]! ≠ before[i]!
      · rw [if_pos hd, if_pos hd]
        exact ih (i + 1) i (by omega)
      · rw [if_neg hd, if_neg hd]
        by_cases hg : i - ld > kCoalesceGap
        · rw [if_pos hg, if_pos hg]
          rfl
        · rw [if_neg hg, if_neg hg]
          exact ih (i + 1) ld (by omega)
    · rw [if_neg hi, if_neg hi]
      rfl

/-- The implementation's inner loop step (the lambda in the
compiled body of `diffPageSpans`) satisfies the one-step
equation: its `!=`-as-Bool check is the model's `≠`. -/
theorem innerStep_eq (before after : ByteArray) (i ld : Nat) :
    ((fun (x : Unit) (__s : Nat × Nat) =>
      have i := __s.fst
      have lastDiff := __s.snd
      if i < kPageSize then
        if (after[i]! != before[i]!) = true then
          have lastDiff := i
          have i := i + 1
          pure (ForInStep.yield (i, lastDiff))
        else
          if i - lastDiff > kCoalesceGap then
            pure (ForInStep.done (i, lastDiff))
          else
            have i := i + 1
            pure (ForInStep.yield (i, lastDiff))
      else pure (ForInStep.done (i, lastDiff))) :
      Unit → Nat × Nat → Id (ForInStep (Nat × Nat))) () (i, ld) =
    if i < kPageSize then
      if after[i]! ≠ before[i]! then pure (.yield (i + 1, i))
      else if i - ld > kCoalesceGap then pure (.done (i, ld))
      else pure (.yield (i + 1, ld))
    else pure (.done (i, ld)) := by
  dsimp only
  by_cases hi : i < kPageSize
  · rw [if_pos hi, if_pos hi]
    by_cases hd : after[i]! ≠ before[i]!
    · rw [if_pos hd, if_pos (bne_iff_ne.mpr hd)]
    · rw [if_neg hd, if_neg (by
        simp only [bne_iff_ne]; exact hd)]
  · rw [if_neg hi, if_neg hi]

theorem innerSpec_ok (before after : ByteArray) :
    ∀ (fuel i ld : Nat), kPageSize - i ≤ fuel →
    i ≤ kPageSize → ld < i →
    after[ld]! ≠ before[ld]! →
    (∀ p, ld < p → p < i → after[p]! = before[p]!) →
    (∀ p, p < i → after[p]! ≠ before[p]! → p ≤ ld) →
    i ≤ (innerSpec before after fuel i ld).1 ∧
    (innerSpec before after fuel i ld).1 ≤ kPageSize ∧
    ld ≤ (innerSpec before after fuel i ld).2 ∧
    (innerSpec before after fuel i ld).2
      < (innerSpec before after fuel i ld).1 ∧
    after[(innerSpec before after fuel i ld).2]! ≠
      before[(innerSpec before after fuel i ld).2]! ∧
    (∀ p, (innerSpec before after fuel i ld).2 < p →
      p < (innerSpec before after fuel i ld).1 →
      after[p]! = before[p]!) ∧
    (∀ p, p < (innerSpec before after fuel i ld).1 →
      after[p]! ≠ before[p]! →
      p ≤ (innerSpec before after fuel i ld).2) ∧
    ((innerSpec before after fuel i ld).1 = kPageSize ∨
      (after[(innerSpec before after fuel i ld).1]! =
        before[(innerSpec before after fuel i ld).1]! ∧
      (innerSpec before after fuel i ld).1 -
        (innerSpec before after fuel i ld).2
          > kCoalesceGap)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i ld hfuel hiK hld hdiff hscan hdiffs
    have hi : i = kPageSize := by omega
    rw [show innerSpec before after 0 i ld = (i, ld) from rfl]
    dsimp only
    refine ⟨by omega, hiK, by omega, hld, hdiff, hscan, hdiffs,
      Or.inl hi⟩
  | succ fuel ih =>
    intro i ld hfuel hiK hld hdiff hscan hdiffs
    rw [innerSpec_succ]
    by_cases hi : i < kPageSize
    · rw [if_pos hi]
      by_cases hd : after[i]! ≠ before[i]!
      · rw [if_pos hd]
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
          ih (i + 1) i (by omega) (by omega) (by omega) hd
            (by intro p hp1 hp2; omega)
            (by
              intro p hp hpd
              by_cases hpi : p = i
              · omega
              · have := hdiffs p (by omega) hpd
                omega)
        exact ⟨by omega, h2, by omega, h4, h5, h6, h7, h8⟩
      · rw [if_neg hd]
        by_cases hg : i - ld > kCoalesceGap
        · rw [if_pos hg]
          refine ⟨by omega, hiK, by omega, hld, hdiff, hscan,
            hdiffs, Or.inr ⟨?_, hg⟩⟩
          by_cases hb : after[i]! = before[i]!
          · exact hb
          · exact absurd hb hd
        · rw [if_neg hg]
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
            ih (i + 1) ld (by omega) (by omega) (by omega) hdiff
              (by
                intro p hp1 hp2
                by_cases hpi : p = i
                · subst hpi
                  by_cases hb : after[p]! = before[p]!
                  · exact hb
                  · exact absurd hb hd
                · exact hscan p hp1 (by omega))
              (by
                intro p hp hpd
                by_cases hpi : p = i
                · subst hpi; exact absurd hpd hd
                · exact hdiffs p (by omega) hpd)
          exact ⟨by omega, h2, h3, h4, h5, h6, h7, h8⟩
    · rw [if_neg hi]
      have hik : i = kPageSize := by omega
      refine ⟨by omega, hiK, by omega, hld, hdiff, hscan, hdiffs,
        Or.inl hik⟩

/-- The span the outer scan emits for a differing run starting
at `i` whose inner scan result is `r` (end position, last
differing position). -/
def spanOf (before after : ByteArray) (i : Nat) (r : Nat × Nat) :
    LogSpan :=
  { offset := i.toUInt16, before := before.extract i (r.2 + 1),
    after := after.extract i (r.2 + 1) }

/-- The outer scan as a fuel recursion (fuel `kPageSize - i`
always suffices), with the inner scan abstracted as `inner`
(start position ↦ (end position, last differing position)). -/
def outerSpec (inner : Nat → Nat × Nat) (before after : ByteArray) :
    Nat → Array LogSpan → Nat → Array LogSpan
  | 0, spans, _ => spans
  | fuel + 1, spans, i =>
    if i < kPageSize then
      if after[i]! = before[i]! then
        outerSpec inner before after fuel spans (i + 1)
      else
        outerSpec inner before after fuel
          (spans.push (spanOf before after i (inner i))) (inner i).1
    else spans

theorem outerSpec_succ (inner : Nat → Nat × Nat)
    (before after : ByteArray) (fuel : Nat)
    (spans : Array LogSpan) (i : Nat) :
    outerSpec inner before after (fuel + 1) spans i =
      if i < kPageSize then
        if after[i]! = before[i]! then
          outerSpec inner before after fuel spans (i + 1)
        else
          outerSpec inner before after fuel
            (spans.push (spanOf before after i (inner i)))
            (inner i).1
      else spans := rfl

/-- The outer loop, tied to `outerSpec` for any step function
satisfying the one-step equation, provided the abstracted
inner scan always advances at least one position and never
runs past the page. The loop's exit state is the final span
array paired with `kPageSize`. Fuel induction on
`kPageSize - i`. -/
theorem outerLoop_eq_gen (inner : Nat → Nat × Nat)
    (before after : ByteArray)
    (hmono : ∀ i, i < kPageSize → after[i]! ≠ before[i]! →
      i + 1 ≤ (inner i).1)
    (hbound : ∀ i, i < kPageSize → after[i]! ≠ before[i]! →
      (inner i).1 ≤ kPageSize)
    (step : Unit → Array LogSpan × Nat →
      Id (ForInStep (Array LogSpan × Nat)))
    (hstep : ∀ (spans : Array LogSpan) (i : Nat),
      step () (spans, i) =
        if i < kPageSize then
          if after[i]! = before[i]! then
            pure (.yield (spans, i + 1))
          else pure (.yield
            (spans.push (spanOf before after i (inner i)),
              (inner i).1))
        else pure (.done (spans, i))) :
    ∀ (fuel : Nat) (spans : Array LogSpan) (i : Nat),
      kPageSize - i ≤ fuel → i ≤ kPageSize →
      Lean.Loop.forIn { } (spans, i) step
        = (outerSpec inner before after fuel spans i,
            kPageSize) := by
  intro fuel
  induction fuel with
  | zero =>
    intro spans i hfuel hiK
    have hi : i = kPageSize := by omega
    rw [Lean.Loop.forIn_eq_of_monadTail, hstep,
      if_neg (by omega : ¬ i < kPageSize)]
    subst hi
    rfl
  | succ fuel ih =>
    intro spans i hfuel hiK
    rw [Lean.Loop.forIn_eq_of_monadTail, hstep, outerSpec_succ]
    by_cases hi : i < kPageSize
    · rw [if_pos hi, if_pos hi]
      by_cases hd : after[i]! = before[i]!
      · rw [if_pos hd, if_pos hd]
        exact ih spans (i + 1) (by omega) (by omega)
      · rw [if_neg hd, if_neg hd]
        exact ih _ _ (by
          have h1 := hmono i hi hd
          omega) (hbound i hi hd)
    · have hi2 : i = kPageSize := by omega
      rw [if_neg hi, if_neg hi]
      subst hi2
      rfl

/-- A `forIn` over a list whose step always yields a pure
accumulator update is the list's `foldl`. Used for the diff's
encoded-size loop. -/
theorem forIn_list_pure_yield {α β : Type} (g : β → α → β)
    (l : List α) (b : β) :
    (forIn l b (fun x acc =>
      pure (ForInStep.yield (g acc x))) : Id β)
      = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.foldl_cons]
    change (forIn xs (g b x) (fun x acc =>
      pure (ForInStep.yield (g acc x))) : Id β) = _
    exact ih (g b x)

/-- The `while` loops in the implementation elaborate to
`ForIn.forIn` over the unit `Lean.Loop` collection; that is
definitionally `Lean.Loop.forIn`, the form the loop ties are
stated in. -/
theorem loop_forIn_eq {β : Type} (b : β)
    (f : Unit → β → Id (ForInStep β)) :
    (forIn Lean.Loop.mk b f : Id β)
      = Lean.Loop.forIn Lean.Loop.mk b f := rfl

/-- The outer-loop step function of `diffPageSpans`, named
so the loop tie can refer to it. -/
def outerStepFn (before after : ByteArray) :
    Unit → Array LogSpan × Nat →
      Id (ForInStep (Array LogSpan × Nat)) :=
  (fun (x : Unit) (__s : Array LogSpan × Nat) =>
      have spans := __s.fst
      have i := __s.snd
      if i < kPageSize then
        if (after[i]! == before[i]!) = true then
          have i := i + 1
          pure (ForInStep.yield (spans, i))
        else
          have start := i
          have lastDiff := i
          have i := i + 1
          do
          let __s ←
            Lean.Loop.forIn { } (i, lastDiff) ((fun (x : Unit) (__s : Nat × Nat) =>
      have i := __s.fst
      have lastDiff := __s.snd
      if i < kPageSize then
        if (after[i]! != before[i]!) = true then
          have lastDiff := i
          have i := i + 1
          pure (ForInStep.yield (i, lastDiff))
        else
          if i - lastDiff > kCoalesceGap then
            pure (ForInStep.done (i, lastDiff))
          else
            have i := i + 1
            pure (ForInStep.yield (i, lastDiff))
      else pure (ForInStep.done (i, lastDiff))) :
      Unit → Nat × Nat → Id (ForInStep (Nat × Nat)))
          have i : Nat := __s.fst
          have lastDiff : Nat := __s.snd
          have spans : Array LogSpan :=
            spans.push
              { offset := start.toUInt16,
                before := ByteArray.extract before start
                  (lastDiff + 1),
                after := ByteArray.extract after start
                  (lastDiff + 1) }
          pure (ForInStep.yield (spans, i))
      else pure (ForInStep.done (spans, i)))

/-- The implementation's outer-loop step (`outerStepFn`)
satisfies the one-step equation of
`outerLoop_eq_gen`, with the inner scan resolved by
`innerLoop_eq_gen` / `innerStep_eq`. -/
theorem outerStep_eq (before after : ByteArray)
    (spans : Array LogSpan) (i : Nat) :
    outerStepFn before after () (spans, i) =
    if i < kPageSize then
      if after[i]! = before[i]! then
        pure (.yield (spans, i + 1))
      else pure (.yield
        (spans.push (spanOf before after i
          (innerSpec before after (kPageSize - (i + 1))
            (i + 1) i)),
        (innerSpec before after (kPageSize - (i + 1))
          (i + 1) i).1))
    else pure (.done (spans, i)) := by
  show ((fun (x : Unit) (__s : Array LogSpan × Nat) =>
      have spans := __s.fst
      have i := __s.snd
      if i < kPageSize then
        if (after[i]! == before[i]!) = true then
          have i := i + 1
          pure (ForInStep.yield (spans, i))
        else
          have start := i
          have lastDiff := i
          have i := i + 1
          do
          let __s ←
            Lean.Loop.forIn { } (i, lastDiff) ((fun (x : Unit) (__s : Nat × Nat) =>
      have i := __s.fst
      have lastDiff := __s.snd
      if i < kPageSize then
        if (after[i]! != before[i]!) = true then
          have lastDiff := i
          have i := i + 1
          pure (ForInStep.yield (i, lastDiff))
        else
          if i - lastDiff > kCoalesceGap then
            pure (ForInStep.done (i, lastDiff))
          else
            have i := i + 1
            pure (ForInStep.yield (i, lastDiff))
      else pure (ForInStep.done (i, lastDiff))) :
      Unit → Nat × Nat → Id (ForInStep (Nat × Nat)))
          have i : Nat := __s.fst
          have lastDiff : Nat := __s.snd
          have spans : Array LogSpan :=
            spans.push
              { offset := start.toUInt16,
                before := ByteArray.extract before start
                  (lastDiff + 1),
                after := ByteArray.extract after start
                  (lastDiff + 1) }
          pure (ForInStep.yield (spans, i))
      else pure (ForInStep.done (spans, i))) :
      Unit → Array LogSpan × Nat →
        Id (ForInStep (Array LogSpan × Nat))) () (spans, i) = _
  have hInner : (Lean.Loop.forIn { } (i + 1, i)
        ((fun (x : Unit) (__s : Nat × Nat) =>
      have i := __s.fst
      have lastDiff := __s.snd
      if i < kPageSize then
        if (after[i]! != before[i]!) = true then
          have lastDiff := i
          have i := i + 1
          pure (ForInStep.yield (i, lastDiff))
        else
          if i - lastDiff > kCoalesceGap then
            pure (ForInStep.done (i, lastDiff))
          else
            have i := i + 1
            pure (ForInStep.yield (i, lastDiff))
      else pure (ForInStep.done (i, lastDiff))) :
      Unit → Nat × Nat → Id (ForInStep (Nat × Nat))) : Id (Nat × Nat))
      = innerSpec before after (kPageSize - (i + 1)) (i + 1)
          i :=
    innerLoop_eq_gen before after _ (fun a b =>
      innerStep_eq before after a b) _ _ _ (Nat.le_refl _)
  dsimp only
  dsimp only at hInner
  by_cases hi : i < kPageSize
  · rw [if_pos hi, if_pos hi]
    by_cases hd : after[i]! = before[i]!
    · rw [if_pos (beq_iff_eq.mpr hd), if_pos hd]
    · rw [if_neg (by
        simp only [beq_iff_eq]; exact hd), if_neg hd]
      rw [hInner]
      rfl
  · rw [if_neg hi, if_neg hi]

/-- The invariant the outer scan maintains: the accumulated
spans are ordered from cursor 0, every span ends at or below
`i`, each satisfies `SpanOK`, and every position below `i`
not covered by a span is unchanged between the images. -/
def DiffSpansOK (before after : ByteArray) (i : Nat)
    (spans : Array LogSpan) : Prop :=
  SpansOrdered true spans.toList 0 ∧
  (∀ s ∈ spans.toList,
    s.offset.toNat + s.before.size ≤ i) ∧
  (∀ s ∈ spans.toList, SpanOK before after true s) ∧
  (∀ p, p < i →
    (∀ s ∈ spans.toList, ¬ (s.offset.toNat ≤ p ∧
      p < s.offset.toNat + s.before.size)) →
    after[p]! = before[p]!)

/-- Appending one last span to an ordered list whose spans
all end at or below `e`, where the new span starts at or
after `e`, keeps the list ordered. -/
theorem spansOrdered_append_single (forward : Bool) :
    ∀ (L : List LogSpan) (c e : Nat),
    SpansOrdered forward L c →
    (∀ s ∈ L, s.offset.toNat +
      (if forward then s.before else s.after).size ≤ e) →
    c ≤ e → ∀ (s' : LogSpan), e ≤ s'.offset.toNat →
    SpansOrdered forward (L ++ [s']) c := by
  intro L
  induction L with
  | nil =>
    intro c e _ _ hce s' hstart
    exact SpansOrdered.cons (Nat.le_trans hce hstart)
      (SpansOrdered.nil _)
  | cons s rest ih =>
    intro c e hord hends hce s' hstart
    cases hord with
    | cons h1 h2 =>
      refine SpansOrdered.cons h1 (ih _ _ h2 ?_ ?_ s' hstart)
      · intro t ht
        exact hends t (List.mem_cons_of_mem s ht)
      · exact hends s (List.mem_cons.mpr (Or.inl rfl))

/-- One differing-run step of the outer scan: pushing the
span for a run starting at `i` whose inner scan ended at
`r` (with `innerSpec_ok`'s exit properties) preserves
`DiffSpansOK`, at the new position `r.1`. -/
theorem outerSpec_push_ok (before after : ByteArray)
    (hbefore : before.size = kPageSize)
    (hafter : after.size = kPageSize)
    (i : Nat) (hi : i < kPageSize)
    (r : Nat × Nat)
    (hr1lo : i + 1 ≤ r.1) (hr1hi : r.1 ≤ kPageSize)
    (hr2lo : i ≤ r.2) (hr2lt : r.2 < r.1)
    (hrscan : ∀ p, r.2 < p → p < r.1 →
      after[p]! = before[p]!)
    (spans : Array LogSpan)
    (hok : DiffSpansOK before after i spans) :
    DiffSpansOK before after r.1
      (spans.push (spanOf before after i r)) := by
  have hK : kPageSize = 4096 := rfl
  obtain ⟨hord, hends, hspans, hcov⟩ := hok
  have hoff : (spanOf before after i r).offset.toNat
      = i := by
    show (i.toUInt16).toNat = i
    exact UInt16.toNat_ofNat_of_lt' (by omega : i < 65536)
  have hszb : (spanOf before after i r).before.size
      = r.2 + 1 - i := by
    show (before.extract i (r.2 + 1)).size = r.2 + 1 - i
    rw [ByteArray.size_extract, hbefore,
      Nat.min_eq_left (show r.2 + 1 ≤ kPageSize by omega)]
  have hsza : (spanOf before after i r).after.size
      = r.2 + 1 - i := by
    show (after.extract i (r.2 + 1)).size = r.2 + 1 - i
    rw [ByteArray.size_extract, hafter,
      Nat.min_eq_left (show r.2 + 1 ≤ kPageSize by omega)]
  have hspanOK : SpanOK before after true
      (spanOf before after i r) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (spanOf before after i r).before.size
        = (spanOf before after i r).after.size
      rw [hszb, hsza]
    · show (spanOf before after i r).offset.toNat
        + (spanOf before after i r).before.size ≤ kPageSize
      rw [hoff, hszb]
      omega
    · show (spanOf before after i r).before
        = before.extract (spanOf before after i r).offset.toNat
          ((spanOf before after i r).offset.toNat
            + (spanOf before after i r).before.size)
      rw [hoff, hszb]
      show before.extract i (r.2 + 1)
        = before.extract i (i + (r.2 + 1 - i))
      rw [show i + (r.2 + 1 - i) = r.2 + 1 by omega]
    · show (spanOf before after i r).after
        = after.extract (spanOf before after i r).offset.toNat
          ((spanOf before after i r).offset.toNat
            + (spanOf before after i r).after.size)
      rw [hoff, hsza]
      show after.extract i (r.2 + 1)
        = after.extract i (i + (r.2 + 1 - i))
      rw [show i + (r.2 + 1 - i) = r.2 + 1 by omega]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Array.toList_push]
    exact spansOrdered_append_single true spans.toList
      0 i hord hends (Nat.zero_le _) _ (by omega)
  · intro s hs
    rw [Array.toList_push] at hs
    rcases List.mem_append.mp hs with hs | hs
    · have h1 := hends s hs
      omega
    · rw [List.mem_singleton] at hs
      subst hs
      omega
  · intro s hs
    rw [Array.toList_push] at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hspans s hs
    · rw [List.mem_singleton] at hs
      subst hs
      exact hspanOK
  · intro p hp hnin
    by_cases hp1 : p < i
    · apply hcov p hp1
      intro s hs hrange
      exact hnin s (by
        rw [Array.toList_push]
        exact List.mem_append.mpr (Or.inl hs)) hrange
    · by_cases hp2 : p ≤ r.2
      · exfalso
        apply hnin (spanOf before after i r) (by simp)
        constructor
        · omega
        · omega
      · exact hrscan p (by omega) hp

/-- The outer scan produces spans satisfying `DiffSpansOK` at
the end of the page: ordered, page-bounded, individually
`SpanOK`, and jointly complete (any uncovered position is
unchanged). -/
theorem outerSpec_ok (before after : ByteArray)
    (hbefore : before.size = kPageSize)
    (hafter : after.size = kPageSize) :
    ∀ (fuel : Nat) (spans : Array LogSpan) (i : Nat),
      kPageSize - i ≤ fuel → i ≤ kPageSize →
      DiffSpansOK before after i spans →
      DiffSpansOK before after kPageSize
        (outerSpec (fun i => innerSpec before after
          (kPageSize - (i + 1)) (i + 1) i)
          before after fuel spans i) := by
  have hK : kPageSize = 4096 := rfl
  intro fuel
  induction fuel with
  | zero =>
    intro spans i hfuel hiK hok
    have hi : i = kPageSize := by omega
    subst hi
    exact hok
  | succ fuel ih =>
    intro spans i hfuel hiK hok
    rw [outerSpec_succ]
    by_cases hi : i < kPageSize
    · rw [if_pos hi]
      by_cases hd : after[i]! = before[i]!
      · rw [if_pos hd]
        apply ih spans (i + 1) (by omega) (by omega)
        obtain ⟨hord, hends, hspans, hcov⟩ := hok
        refine ⟨hord, fun s hs => by
          have h1 := hends s hs
          omega, hspans, ?_⟩
        intro p hp hnin
        by_cases hp2 : p < i
        · exact hcov p hp2 hnin
        · have hpi : p = i := by omega
          subst hpi
          exact hd
      · rw [if_neg hd]
        obtain ⟨hr1lo, hr1hi, hr2lo, hr2lt, _hrdiff, hrscan,
          _hrdiffs, -⟩ :=
          innerSpec_ok before after (kPageSize - (i + 1))
            (i + 1) i (Nat.le_refl _) (by omega) (by omega) hd
            (fun p hp1 hp2 => (Nat.lt_irrefl i
              (Nat.lt_of_lt_of_le hp1
                (Nat.le_of_lt_succ hp2))).elim)
            (fun p hp _ => Nat.le_of_lt_succ hp)
        exact ih _ _ (by omega) hr1hi
          (outerSpec_push_ok before after hbefore hafter i hi
            _ hr1lo hr1hi hr2lo hr2lt hrscan spans hok)
    · have hi2 : i = kPageSize := by omega
      rw [if_neg hi]
      subst hi2
      exact hok



/-- `SpanOK` for the backward direction follows from the
forward one: the two directions only swap the roles of the
two ranges, which have equal sizes. -/
theorem spanOK_swap (image target : PageImage) (span : LogSpan)
    (h : SpanOK image target true span) :
    SpanOK target image false span := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1' : span.before.size = span.after.size := h1
  have h2' : span.offset.toNat + span.before.size
      ≤ kPageSize := h2
  have h3' : span.before = image.extract span.offset.toNat
      (span.offset.toNat + span.before.size) := h3
  have h4' : span.after = target.extract span.offset.toNat
      (span.offset.toNat + span.after.size) := h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · show span.after.size = span.before.size
    exact h1'.symm
  · show span.offset.toNat + span.after.size ≤ kPageSize
    omega
  · show span.after = target.extract span.offset.toNat
      (span.offset.toNat + span.after.size)
    exact h4'
  · show span.before = image.extract span.offset.toNat
      (span.offset.toNat + span.before.size)
    exact h3'

/-- Ordering for the backward direction follows from the
forward one when every span's two ranges have equal sizes
(the cursor advance is then the same). -/
theorem spansOrdered_swap :
    ∀ (L : List LogSpan),
    (∀ s ∈ L, s.before.size = s.after.size) →
    ∀ (c : Nat), SpansOrdered true L c →
    SpansOrdered false L c := by
  intro L
  induction L with
  | nil =>
    intro _ c _
    exact SpansOrdered.nil c
  | cons s rest ih =>
    intro hsz c hord
    cases hord with
    | cons h1 h2 =>
      have hs : s.before.size = s.after.size :=
        hsz s (List.mem_cons.mpr (Or.inl rfl))
      refine SpansOrdered.cons h1 ?_
      have h2' : SpansOrdered true rest
          (s.offset.toNat + s.after.size) := by
        rw [← hs]
        exact h2
      exact ih (fun t ht => hsz t
        (List.mem_cons_of_mem s ht)) _ h2'



/-- The named outer step is the lambda appearing in
`diffPageSpans`' body. -/
theorem outerStepFn_eq (before after : ByteArray) :
    ((fun (x : Unit) (__s : Array LogSpan × Nat) =>
      have spans := __s.fst
      have i := __s.snd
      if i < kPageSize then
        if (after[i]! == before[i]!) = true then
          have i := i + 1
          pure (ForInStep.yield (spans, i))
        else
          have start := i
          have lastDiff := i
          have i := i + 1
          do
          let __s ←
            Lean.Loop.forIn { } (i, lastDiff) ((fun (x : Unit) (__s : Nat × Nat) =>
      have i := __s.fst
      have lastDiff := __s.snd
      if i < kPageSize then
        if (after[i]! != before[i]!) = true then
          have lastDiff := i
          have i := i + 1
          pure (ForInStep.yield (i, lastDiff))
        else
          if i - lastDiff > kCoalesceGap then
            pure (ForInStep.done (i, lastDiff))
          else
            have i := i + 1
            pure (ForInStep.yield (i, lastDiff))
      else pure (ForInStep.done (i, lastDiff))) :
      Unit → Nat × Nat → Id (ForInStep (Nat × Nat)))
          have i : Nat := __s.fst
          have lastDiff : Nat := __s.snd
          have spans : Array LogSpan :=
            spans.push
              { offset := start.toUInt16,
                before := ByteArray.extract before start
                  (lastDiff + 1),
                after := ByteArray.extract after start
                  (lastDiff + 1) }
          pure (ForInStep.yield (spans, i))
      else pure (ForInStep.done (spans, i))) :
      Unit → Array LogSpan × Nat →
        Id (ForInStep (Array LogSpan × Nat))) = outerStepFn before after := rfl

/-- The fallback span (whole page) of `diffPageSpans`
satisfies `SpanOK` in the forward direction. -/
theorem fallback_spanOK (before after : PageImage)
    (hbefore : before.size = kPageSize)
    (hafter : after.size = kPageSize) :
    SpanOK before after true
      ({ offset := 0, before := before, after := after } : LogSpan) := by
  have e1 : ({ offset := 0, before := before, after := after } : LogSpan).offset.toNat = 0 := rfl
  have e2 : ({ offset := 0, before := before, after := after } : LogSpan).offset.toNat
      + ({ offset := 0, before := before, after := after } : LogSpan).before.size
      = before.size := by
    rw [e1]
    exact Nat.zero_add _
  have e3 : ({ offset := 0, before := before, after := after } : LogSpan).offset.toNat
      + ({ offset := 0, before := before, after := after } : LogSpan).after.size
      = after.size := by
    rw [e1]
    exact Nat.zero_add _
  refine ⟨?_, ?_, ?_, ?_⟩
  · show before.size = after.size
    rw [hbefore, hafter]
  · show ({ offset := 0, before := before, after := after } : LogSpan).offset.toNat
      + before.size ≤ kPageSize
    rw [e1, hbefore]
    exact Nat.le_refl _
  · show ({ offset := 0, before := before, after := after } : LogSpan).before
      = before.extract
        ({ offset := 0, before := before, after := after } : LogSpan).offset.toNat
        (({ offset := 0, before := before, after := after } : LogSpan).offset.toNat
          + ({ offset := 0, before := before, after := after } : LogSpan).before.size)
    rw [e2]
    exact (extract_self _).symm
  · show ({ offset := 0, before := before, after := after } : LogSpan).after
      = after.extract
        ({ offset := 0, before := before, after := after } : LogSpan).offset.toNat
        (({ offset := 0, before := before, after := after } : LogSpan).offset.toNat
          + ({ offset := 0, before := before, after := after } : LogSpan).after.size)
    rw [e3]
    exact (extract_self _).symm

/-- The assembly tie for the diff: `diffPageSpans` is the
outer scan's result, or the whole-page fallback span when
the encoded size would exceed the threshold. -/
theorem diffPageSpans_eq (before afterImage : PageImage) :
    diffPageSpans before afterImage =
      if (outerSpec (fun i => innerSpec before (TreePage.setPageLsn afterImage (TreePage.pageLsnOf before)) (kPageSize - (i + 1)) (i + 1) i) before (TreePage.setPageLsn afterImage (TreePage.pageLsnOf before)) kPageSize #[] 0).toList.foldl (fun acc span => acc + 6 + span.before.size + span.after.size) 0 > 6 + 2 * kPageSize then #[({ offset := 0, before := before, after := (TreePage.setPageLsn afterImage (TreePage.pageLsnOf before)) } : LogSpan)] else outerSpec (fun i => innerSpec before (TreePage.setPageLsn afterImage (TreePage.pageLsnOf before)) (kPageSize - (i + 1)) (i + 1) i) before (TreePage.setPageLsn afterImage (TreePage.pageLsnOf before)) kPageSize #[] 0 := by
  unfold diffPageSpans
  generalize (TreePage.setPageLsn afterImage
    (TreePage.pageLsnOf before)) = nafter
  have hInnerOk : ∀ i, i < kPageSize →
      nafter[i]! ≠ before[i]! →
      i + 1 ≤ (innerSpec before nafter (kPageSize - (i + 1))
        (i + 1) i).1 ∧
      (innerSpec before nafter (kPageSize - (i + 1))
        (i + 1) i).1 ≤ kPageSize := by
    intro i hi hd
    obtain ⟨h1, h2, -⟩ := innerSpec_ok before nafter
      (kPageSize - (i + 1)) (i + 1) i (Nat.le_refl _)
      hi (Nat.lt_succ_self i) hd
      (fun p hp1 hp2 => (Nat.lt_irrefl i
        (Nat.lt_of_lt_of_le hp1
          (Nat.le_of_lt_succ hp2))).elim)
      (fun p hp _ => Nat.le_of_lt_succ hp)
    exact ⟨h1, h2⟩
  have hOuter := outerLoop_eq_gen
    (fun i => innerSpec before nafter (kPageSize - (i + 1))
      (i + 1) i)
    before nafter
    (fun i hi hd => (hInnerOk i hi hd).1)
    (fun i hi hd => (hInnerOk i hi hd).2)
    _ (fun spans i => outerStep_eq before nafter spans i)
    kPageSize #[] 0 (Nat.le_refl _) (Nat.zero_le _)
  dsimp only
  simp only [loop_forIn_eq]
  have hFnEq := outerStepFn_eq before nafter
  dsimp only at hFnEq
  rw [hFnEq]
  rw [hOuter]
  simp only [← Array.forIn_toList, forIn_list_pure_yield]
  rfl

/-- The forward diff law (F-10): splicing a diff's spans
forward into the before-image reconstructs the after-image
(with the page LSN taken from the before-image, as
`diffPageSpans` arranges). -/
theorem diff_forward (before afterImage : PageImage)
    (hbefore : before.size = kPageSize)
    (hafter : afterImage.size = kPageSize) :
    spliceSpans before (diffPageSpans before afterImage) true
      = .ok (TreePage.setPageLsn afterImage (TreePage.pageLsnOf before)) := by
  have hnafter : (TreePage.setPageLsn afterImage (TreePage.pageLsnOf before)).size = kPageSize := by
    show (storeU64 afterImage _ _).size = kPageSize
    rw [Proofs.size_storeU64, hafter]
  rw [diffPageSpans_eq]
  generalize hgen : (TreePage.setPageLsn afterImage
    (TreePage.pageLsnOf before)) = nafter
  rw [hgen] at hnafter
  by_cases henc : (outerSpec (fun i => innerSpec before nafter (kPageSize - (i + 1)) (i + 1) i) before nafter kPageSize #[] 0).toList.foldl (fun acc span => acc + 6 + span.before.size + span.after.size) 0 > 6 + 2 * kPageSize
  · rw [if_pos henc]
    refine splice_law before nafter #[({ offset := 0, before := before, after := nafter } : LogSpan)] true hbefore
      hnafter ?_ ?_ ?_
    · exact SpansOrdered.cons (Nat.zero_le _)
        (SpansOrdered.nil _)
    · intro s hs
      have hseq : s = ({ offset := 0, before := before, after := nafter } : LogSpan) := by simpa using hs
      subst hseq
      exact fallback_spanOK before nafter hbefore hnafter
    · intro p hp hnin
      exfalso
      apply hnin ({ offset := 0, before := before, after := nafter } : LogSpan) (by simp)
      constructor
      · exact Nat.zero_le _
      · show p < ({ offset := 0, before := before, after := nafter } : LogSpan).offset.toNat + before.size
        have e1 : ({ offset := 0, before := before, after := nafter } : LogSpan).offset.toNat = 0 := rfl
        rw [e1, hbefore]
        exact hp
  · rw [if_neg henc]
    have hInit : DiffSpansOK before nafter 0 #[] :=
      ⟨SpansOrdered.nil 0,
        fun s hs => (List.not_mem_nil hs).elim,
        fun s hs => (List.not_mem_nil hs).elim,
        fun p hp => (Nat.not_lt_zero p hp).elim⟩
    have hok := outerSpec_ok before nafter hbefore hnafter
      kPageSize #[] 0 (Nat.le_refl _) (Nat.zero_le _) hInit
    obtain ⟨hord, -, hspans, hcov⟩ := hok
    refine splice_law before nafter (outerSpec (fun i => innerSpec before nafter (kPageSize - (i + 1)) (i + 1) i) before nafter kPageSize #[] 0) true hbefore
      hnafter hord hspans ?_
    intro p hp hnin
    exact (hcov p hp hnin).symm

/-- The backward diff law (F-10): splicing a diff's spans
backward into the after-image reconstructs the
before-image. -/
theorem diff_backward (before afterImage : PageImage)
    (hbefore : before.size = kPageSize)
    (hafter : afterImage.size = kPageSize) :
    spliceSpans (TreePage.setPageLsn afterImage (TreePage.pageLsnOf before)) (diffPageSpans before afterImage) false
      = .ok before := by
  have hnafter : (TreePage.setPageLsn afterImage (TreePage.pageLsnOf before)).size = kPageSize := by
    show (storeU64 afterImage _ _).size = kPageSize
    rw [Proofs.size_storeU64, hafter]
  rw [diffPageSpans_eq]
  generalize hgen : (TreePage.setPageLsn afterImage
    (TreePage.pageLsnOf before)) = nafter
  rw [hgen] at hnafter
  by_cases henc : (outerSpec (fun i => innerSpec before nafter (kPageSize - (i + 1)) (i + 1) i) before nafter kPageSize #[] 0).toList.foldl (fun acc span => acc + 6 + span.before.size + span.after.size) 0 > 6 + 2 * kPageSize
  · rw [if_pos henc]
    refine splice_law nafter before #[({ offset := 0, before := before, after := nafter } : LogSpan)] false hnafter
      hbefore ?_ ?_ ?_
    · exact SpansOrdered.cons (Nat.zero_le _)
        (SpansOrdered.nil _)
    · intro s hs
      have hseq : s = ({ offset := 0, before := before, after := nafter } : LogSpan) := by simpa using hs
      subst hseq
      exact spanOK_swap before nafter ({ offset := 0, before := before, after := nafter } : LogSpan)
        (fallback_spanOK before nafter hbefore hnafter)
    · intro p hp hnin
      exfalso
      apply hnin ({ offset := 0, before := before, after := nafter } : LogSpan) (by simp)
      constructor
      · exact Nat.zero_le _
      · show p < ({ offset := 0, before := before, after := nafter } : LogSpan).offset.toNat + nafter.size
        have e1 : ({ offset := 0, before := before, after := nafter } : LogSpan).offset.toNat = 0 := rfl
        rw [e1, hnafter]
        exact hp
  · rw [if_neg henc]
    have hInit : DiffSpansOK before nafter 0 #[] :=
      ⟨SpansOrdered.nil 0,
        fun s hs => (List.not_mem_nil hs).elim,
        fun s hs => (List.not_mem_nil hs).elim,
        fun p hp => (Nat.not_lt_zero p hp).elim⟩
    have hok := outerSpec_ok before nafter hbefore hnafter
      kPageSize #[] 0 (Nat.le_refl _) (Nat.zero_le _) hInit
    obtain ⟨hord, -, hspans, hcov⟩ := hok
    refine splice_law nafter before (outerSpec (fun i => innerSpec before nafter (kPageSize - (i + 1)) (i + 1) i) before nafter kPageSize #[] 0) false hnafter
      hbefore ?_ ?_ ?_
    · exact spansOrdered_swap (outerSpec (fun i => innerSpec before nafter (kPageSize - (i + 1)) (i + 1) i) before nafter kPageSize #[] 0).toList
        (fun s hs => (hspans s hs).1) 0 hord
    · intro s hs
      exact spanOK_swap before nafter s (hspans s hs)
    · intro p hp hnin
      apply hcov p hp
      intro s hs hrange
      apply hnin s hs
      have hsz : s.before.size = s.after.size :=
        (hspans s hs).1
      exact ⟨hrange.1, hsz ▸ hrange.2⟩
