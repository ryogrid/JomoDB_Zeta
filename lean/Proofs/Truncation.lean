/-
  Truncation — truncation safety (PROOF-PLAN.md §6.2 item 3,
  TODO-PROOF.md S4.2).

  After a checkpoint completes, the writer may delete whole
  log segments below the bound

    T = min(redo start LSN, B, min first LSN over the ATT
        snapshot)

  (plan §2, design `03` §5.1), segment-granular, never the
  current segment, and clipped to the flushed frontier
  (`truncate_below` deletes only segments with
  end ≤ min(bound, flushedLsn), plan §4.2). This module
  proves §6.2.3 — §5.1's exactness argument, formalised:
  from the bound's three terms,

  - the **redo term**: the stream from `redoStart` on is
    exactly preserved (as a suffix of the retained stream),
    so redo still has every record it needs;
  - the **ATT term**: for every ATT snapshot entry, the
    stream from its first LSN on is exactly preserved, so
    undo of a snapshot loser still has every record of its
    chain;
  - the **B term**: the stream from `B` on is exactly
    preserved and the record at `B` itself survives, so
    analysis still starts at the BeginCheckpoint record;
  - and, since every bound satisfies `T ≤ B ≤ E` of its own
    checkpoint (plan §2), the checkpoint's own
    EndCheckpoint record is never in a deleted segment: the
    last completed checkpoint survives truncation (at its
    shifted index), which is the record-level content of
    the F8 (iii) retention fact at this abstraction.

  Equivalently: no record at an index `≥ T` is ever
  deleted, and `validPrefix` *from any need point `≥ T`
  onward* is unchanged. (The valid prefix itself is of
  course shortened from the front — that is what
  truncation is. What recovery reads, from `B`, from
  `redoStart`, and from each loser's first LSN on, is
  identical before and after; §6.2.3 claims exactly this,
  no more.)

  ## Vocabulary and the S4.1 dependency

  The S0.6 durable model (`Proofs/Durable.lean`) has no
  truncation step — its header reserves truncation as
  "S4.2's extension of this model" — and its records carry
  no checkpoint snapshot: there is no BeginCheckpoint
  record kind and no ATT in `Durable`. So this module
  introduces, as new definitions:

  - `CkptBound`: the truncation-relevant content of a
    checkpoint snapshot — `redoStart`, `beginLsn` (B), and
    `attFirst`, the first LSN of each ATT snapshot entry —
    with `boundOf` the three-term minimum;
  - `truncate d k`: deletion of the first `k` segments of
    `d` (whole segments by construction);
  - `TruncOk d c k`: the licence for that deletion —
    `k` stops before the current (last) segment, the cut
    point (the number of records deleted) is at most the
    bound, and the bound is clipped to the flushed
    frontier.

  **Dependency on S4.1 (flagged for integration):** when
  S4.1's full writer model lands, a checkpoint's snapshot
  is carried by its EndCheckpoint record / the meta it
  licenses, and `CkptBound` should be projected from that
  snapshot (and the meta-naming licence — the naming meta
  is durable before any unlink — is S4.1's invariant, plan
  §6.2 item 2, not restated here). Nothing in this module
  depends on more than the three numeric components, so
  the projection is a definitional substitution at
  integration. The byte-level `validPrefix` of
  `Proofs/ValidPrefix.lean` is likewise untouched: the
  statements here are over `P2.validPrefix` (the record
  abstraction), and the byte/record agreement is
  S4.1/S4.6 work, as `ValidPrefix.lean`'s header records.
-/

import Proofs.Durable
import Proofs.P2Statement

namespace Truncation

open Durable

/-! ### The checkpoint bound -/

/-- The truncation-relevant content of a checkpoint
snapshot (design `03` §4–§5.1), reduced to the three
numbers the §5.1 bound reads: the redo start LSN, the
BeginCheckpoint record's LSN `B`, and the first LSN of
each entry of the ATT snapshot. See the header for the
S4.1 projection this stands in for. -/
structure CkptBound where
  redoStart : Nat
  beginLsn : Nat
  attFirst : List Nat
  deriving DecidableEq, Repr

/-- The §5.1 truncation bound: the minimum of the three
terms. An empty ATT contributes no term (the fold starts
from the other two). -/
def boundOf (c : CkptBound) : Nat :=
  c.attFirst.foldl min (min c.redoStart c.beginLsn)

/-- A fold of `min` never exceeds its start value. -/
theorem foldl_min_le (l : List Nat) (m : Nat) :
    l.foldl min m ≤ m := by
  induction l generalizing m with
  | nil => exact Nat.le_refl m
  | cons a l ih =>
    exact Nat.le_trans (ih (m := min m a)) (Nat.min_le_left m a)

/-- A fold of `min` is at most every element folded in. -/
theorem foldl_min_le_of_mem (l : List Nat) (m a : Nat)
    (h : a ∈ l) : l.foldl min m ≤ a := by
  induction l generalizing m with
  | nil => cases h
  | cons x l ih =>
    cases h with
    | head =>
      exact Nat.le_trans (foldl_min_le l (min m a))
        (Nat.min_le_right m a)
    | tail _ hmem => exact ih (m := min m x) hmem

/-- The bound is at most the redo term. -/
theorem boundOf_le_redoStart (c : CkptBound) :
    boundOf c ≤ c.redoStart :=
  Nat.le_trans (foldl_min_le _ _) (Nat.min_le_left _ _)

/-- The bound is at most `B`. -/
theorem boundOf_le_beginLsn (c : CkptBound) :
    boundOf c ≤ c.beginLsn :=
  Nat.le_trans (foldl_min_le _ _) (Nat.min_le_right _ _)

/-- The bound is at most every ATT term. -/
theorem boundOf_le_attFirst (c : CkptBound) {f : Nat}
    (h : f ∈ c.attFirst) : boundOf c ≤ f :=
  foldl_min_le_of_mem _ _ _ h

/-- The bound is at most the checkpoint's own End LSN:
every bound satisfies `T ≤ B ≤ E` of its own checkpoint
(plan §2), so its End record is never in range of its
own truncation. -/
theorem boundOf_le_end (c : CkptBound) {E : Nat}
    (hBE : c.beginLsn ≤ E) : boundOf c ≤ E :=
  Nat.le_trans (boundOf_le_beginLsn c) hBE

/-! ### The truncation operation -/

/-- Delete the first `k` segments of `d` — whole
segments by construction; everything else (pending
tail, meta copies, pages) is untouched. -/
def truncate (d : DurableState) (k : Nat) : DurableState :=
  { d with segs := d.segs.drop k }

/-- The cut point of deleting the first `k` segments:
the number of records deleted, i.e. the LSN of the
first retained record. -/
def cutOf (d : DurableState) (k : Nat) : Nat :=
  (d.segs.take k).flatten.length

/-- The licence for `truncate d k` at bound `c`
(plan §2, §4.2, §6.2 item 2's component rules):

- `k` stops before the current segment — the last
  segment is never deleted (nor is anything of it);
- the cut point is at most the bound — no record at an
  index `≥ boundOf c` is deleted;
- the bound is clipped to the flushed frontier
  (`truncate_below` deletes only segments with
  end ≤ min(bound, flushedLsn)); at this abstraction
  every retained segment is durable by construction, so
  the clip is the inequality `boundOf c ≤ flushedUpto d`.

The remaining §6.2 item 2 licence — the meta naming the
new log start is durable before any unlink — is
S4.1's invariant, not a condition of the safety facts
below. -/
def TruncOk (d : DurableState) (c : CkptBound) (k : Nat) :
    Prop :=
  k < d.segs.length ∧ cutOf d k ≤ boundOf c
    ∧ boundOf c ≤ flushedUpto d

/-- The retained stream is the durable stream dropped
by the cut point. -/
theorem truncate_durableRecs (d : DurableState) (k : Nat) :
    durableRecs (truncate d k)
      = (durableRecs d).drop (cutOf d k) := by
  have h1 : durableRecs d
      = (d.segs.take k).flatten ++ (d.segs.drop k).flatten := by
    unfold durableRecs
    rw [← List.flatten_append, List.take_append_drop]
  show (d.segs.drop k).flatten
    = (durableRecs d).drop (cutOf d k)
  unfold cutOf
  rw [h1, List.drop_left]

/-- The deleted stream is exactly the first `k`
segments, flattened — deletion is segment-granular. -/
theorem deleted_stream (d : DurableState) (k : Nat) :
    (durableRecs d).take (cutOf d k)
      = (d.segs.take k).flatten := by
  have h1 : durableRecs d
      = (d.segs.take k).flatten ++ (d.segs.drop k).flatten := by
    unfold durableRecs
    rw [← List.flatten_append, List.take_append_drop]
  unfold cutOf
  rw [h1, List.take_left]

/-- Every deleted record sits at an index below the
bound: no record `≥ T` is ever deleted (plan §2). -/
theorem deleted_index_lt_bound {d : DurableState}
    {c : CkptBound} {k i : Nat} (hcut : cutOf d k ≤ boundOf c)
    (hi : i < cutOf d k) : i < boundOf c :=
  Nat.lt_of_lt_of_le hi hcut

/-! ### The master retention fact -/

/-- From any need point `t ≥ boundOf c` on, the retained
stream is *exactly* the original stream: truncation
below the bound does not change what is read from `t`.
This one fact is §6.2.3's three terms, instantiated
below at `redoStart`, at `B`, and at each ATT first
LSN. -/
theorem suffix_from_term {d : DurableState} {c : CkptBound}
    {k t : Nat} (hcut : cutOf d k ≤ boundOf c)
    (ht : boundOf c ≤ t) :
    (durableRecs (truncate d k)).drop (t - cutOf d k)
      = (durableRecs d).drop t := by
  rw [truncate_durableRecs, List.drop_drop,
    Nat.add_sub_cancel' (Nat.le_trans hcut ht)]

/-- `getElem?` of a dropped list, at a shifted index. -/
theorem getElem?_drop_aux {α : Type} (l : List α) (n i : Nat) :
    (l.drop n)[i]? = l[n + i]? := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      have hidx : n + 1 + i = (n + i) + 1 := by omega
      show (l.drop n)[i]? = _
      rw [ih, hidx, List.getElem?_cons_succ]

/-- Every individual record at an index at or above
the bound is kept, at its shifted index. -/
theorem record_kept {d : DurableState} {c : CkptBound}
    {k i : Nat} (hcut : cutOf d k ≤ boundOf c)
    (hi : boundOf c ≤ i) :
    (durableRecs (truncate d k))[i - cutOf d k]?
      = (durableRecs d)[i]? := by
  rw [truncate_durableRecs, getElem?_drop_aux,
    Nat.add_sub_cancel' (Nat.le_trans hcut hi)]

/-- Membership from a `getElem?` hit. -/
theorem mem_of_getElem?_aux {α : Type} (l : List α)
    (i : Nat) (r : α) (h : l[i]? = some r) : r ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero] at h
      cases h
      exact List.Mem.head l
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      exact List.Mem.tail a (ih i h)

/-- A record at an index at or above the bound is not
deleted: it is a member of the retained stream. -/
theorem record_mem_of_ge_bound {d : DurableState}
    {c : CkptBound} {k i : Nat} {r : LogRec}
    (hcut : cutOf d k ≤ boundOf c) (hi : boundOf c ≤ i)
    (hr : (durableRecs d)[i]? = some r) :
    r ∈ durableRecs (truncate d k) := by
  apply mem_of_getElem?_aux (i := i - cutOf d k)
  rw [record_kept hcut hi]
  exact hr

/-! ### §6.2.3's three terms, under the licence -/

/-- **The redo term.** The stream redo reads — from
`redoStart` on — is unchanged by a licensed
truncation: every record redo needs is retained. -/
theorem redo_suffix_preserved {d : DurableState}
    {c : CkptBound} {k : Nat} (h : TruncOk d c k) :
    (durableRecs (truncate d k)).drop (c.redoStart - cutOf d k)
      = (durableRecs d).drop c.redoStart :=
  suffix_from_term h.2.1 (boundOf_le_redoStart c)

/-- **The analysis term.** The stream analysis reads —
from `B` on — is unchanged by a licensed truncation,
and in particular the record at `B` itself survives
(at its shifted index): `B` itself survives for
analysis (§6.2.3). -/
theorem analysis_suffix_preserved {d : DurableState}
    {c : CkptBound} {k : Nat} (h : TruncOk d c k) :
    (durableRecs (truncate d k)).drop (c.beginLsn - cutOf d k)
      = (durableRecs d).drop c.beginLsn :=
  suffix_from_term h.2.1 (boundOf_le_beginLsn c)

/-- The record at `B` is kept. -/
theorem begin_record_kept {d : DurableState}
    {c : CkptBound} {k : Nat} (h : TruncOk d c k)
    {r : LogRec} (hr : (durableRecs d)[c.beginLsn]? = some r) :
    (durableRecs (truncate d k))[c.beginLsn - cutOf d k]?
      = some r := by
  rw [record_kept h.2.1 (boundOf_le_beginLsn c)]
  exact hr

/-- **The ATT term.** For every entry of the ATT
snapshot, the stream from its first LSN on is
unchanged by a licensed truncation: undo of a
snapshot loser keeps every record of its chain. -/
theorem undo_suffix_preserved {d : DurableState}
    {c : CkptBound} {k : Nat} (h : TruncOk d c k)
    {f : Nat} (hf : f ∈ c.attFirst) :
    (durableRecs (truncate d k)).drop (f - cutOf d k)
      = (durableRecs d).drop f :=
  suffix_from_term h.2.1 (boundOf_le_attFirst c hf)

/-- The valid prefix of the truncated state is the
valid prefix dropped by the cut point. -/
theorem truncate_validPrefix (d : DurableState) (k : Nat) :
    P2.validPrefix (truncate d k)
      = (P2.validPrefix d).drop (cutOf d k) := by
  rw [P2.validPrefix_eq, P2.validPrefix_eq,
    truncate_durableRecs]

/-! ### The checkpoint's own End record -/

/-- A record at the checkpoint's End LSN `E` is kept:
`T ≤ B ≤ E`, so the End record of the checkpoint that
licensed the truncation is never in a deleted segment
(plan §2). -/
theorem end_record_kept {d : DurableState} {c : CkptBound}
    {k E : Nat} {r : LogRec} (h : TruncOk d c k)
    (hBE : c.beginLsn ≤ E)
    (hr : (durableRecs d)[E]? = some r) :
    (durableRecs (truncate d k))[E - cutOf d k]? = some r := by
  rw [record_kept h.2.1 (boundOf_le_end c hBE)]
  exact hr

/-- `lastEndIdx` of a dropped stream: if the last
EndCheckpoint of `L` sits at `E` and the cut is at or
below it, it is still the last EndCheckpoint of the
retained stream, at `E - cut`. -/
theorem lastEndIdx_drop_of_le (L : List LogRec) (cut E : Nat)
    (hE : P2.lastEndIdx L = some E) (hcut : cut ≤ E) :
    P2.lastEndIdx (L.drop cut) = some (E - cut) := by
  induction L generalizing cut E with
  | nil => cases hE
  | cons r rs ih =>
    cases cut with
    | zero =>
      rw [List.drop_zero, Nat.sub_zero]
      exact hE
    | succ cut =>
      have h1 : P2.lastEndIdx (r :: rs)
          = match P2.lastEndIdx rs with
            | some i => some (i + 1)
            | none => if isEndCheckpoint r then some 0 else none := rfl
      rw [h1] at hE
      cases h2 : P2.lastEndIdx rs with
      | some i =>
        rw [h2] at hE
        cases hE
        have hcut' : cut ≤ i := by omega
        show P2.lastEndIdx (rs.drop cut) = some (i + 1 - (cut + 1))
        rw [ih cut i h2 hcut']
        congr 1
        omega
      | none =>
        rw [h2] at hE
        by_cases hr : isEndCheckpoint r = true
        · rw [if_pos hr] at hE
          cases hE
          omega
        · rw [if_neg hr] at hE
          cases hE

/-- The last completed checkpoint survives a licensed
truncation (at its shifted index), provided it is the
End of a checkpoint at or above the bound's `B` — in
particular for the checkpoint that licensed the
truncation, whose `T ≤ B ≤ E` (plan §2). This is the
record-level content of F8 (iii) — the retained log
contains the EndCheckpoint of the last checkpoint
that truncated — at this abstraction. -/
theorem lastCompletedCheckpoint_kept {d : DurableState}
    {c : CkptBound} {k E : Nat} (h : TruncOk d c k)
    (hE : P2.lastCompletedCheckpoint d = some E)
    (hBE : c.beginLsn ≤ E) :
    P2.lastCompletedCheckpoint (truncate d k)
      = some (E - cutOf d k) := by
  unfold P2.lastCompletedCheckpoint at hE ⊢
  rw [truncate_validPrefix]
  exact lastEndIdx_drop_of_le _ _ _ hE
    (Nat.le_trans h.2.1 (Nat.le_trans (boundOf_le_beginLsn c) hBE))

/-! ### The valid prefix from a need point, and the current segment -/

/-- From any need point at or above the bound, the
valid prefix is unchanged by a licensed truncation —
the form in which "truncating below the bound does
not change `validPrefix`" holds (§6.2.3). -/
theorem validPrefix_suffix_preserved {d : DurableState}
    {c : CkptBound} {k t : Nat} (h : TruncOk d c k)
    (ht : boundOf c ≤ t) :
    (P2.validPrefix (truncate d k)).drop (t - cutOf d k)
      = (P2.validPrefix d).drop t := by
  rw [truncate_validPrefix, List.drop_drop,
    Nat.add_sub_cancel' (Nat.le_trans h.2.1 ht)]

/-- A licensed truncation leaves at least the current
segment: the segment list stays nonempty. -/
theorem truncate_segs_nonempty {d : DurableState}
    {c : CkptBound} {k : Nat} (h : TruncOk d c k) :
    (truncate d k).segs ≠ [] := by
  have hk : k < d.segs.length := h.1
  intro hcon
  have h2 : (d.segs.drop k).length = 0 := by
    have h3 : (truncate d k).segs.length = 0 := by
      rw [hcon]; rfl
    exact h3
  rw [List.length_drop] at h2
  omega

/-- The current (last) segment is never deleted: the
segment at the last position is the same before and
after a licensed truncation. -/
theorem current_segment_kept {d : DurableState}
    {c : CkptBound} {k : Nat} (h : TruncOk d c k) :
    (truncate d k).segs[(truncate d k).segs.length - 1]?
      = d.segs[d.segs.length - 1]? := by
  show (d.segs.drop k)[(d.segs.drop k).length - 1]?
    = d.segs[d.segs.length - 1]?
  rw [List.length_drop, getElem?_drop_aux]
  congr 1
  have hk : k < d.segs.length := h.1
  omega

/-! ### Smoke checks

A three-segment log, decided by the kernel: the bound
`min(3, 2, 2) = 2` licenses deleting the first segment
(cut point 2); the retained stream is the suffix from
index 2, the record at `B = 2` (here the EndCheckpoint
record itself, so also the last completed checkpoint)
survives at its shifted index, and the last segment is
untouched. -/

/-- The smoke state: segments of lengths 2, 1, 1. -/
def smokeState : DurableState :=
  { initialDurable with
    segs := [[⟨.commit, 0⟩, ⟨.update, 7⟩],
             [⟨.endCheckpoint, 0⟩],
             [⟨.update, 9⟩]] }

/-- The smoke bound: redoStart 3, B 2, one ATT entry
with first LSN 2 — the bound is 2. -/
def smokeBound : CkptBound := ⟨3, 2, [2]⟩

example : boundOf smokeBound = 2 := rfl

example : TruncOk smokeState smokeBound 1 := by
  exact ⟨by decide, by decide, by decide⟩

example : durableRecs (truncate smokeState 1)
    = [⟨.endCheckpoint, 0⟩, ⟨.update, 9⟩] := rfl

/-- The record at `B` (the EndCheckpoint here, at
index 2) is kept at shifted index 0. -/
example : (durableRecs (truncate smokeState 1))[2 - cutOf smokeState 1]?
    = some ⟨.endCheckpoint, 0⟩ :=
  begin_record_kept (c := smokeBound)
    ⟨by decide, by decide, by decide⟩ rfl

/-- The last completed checkpoint (the EndCheckpoint
record, at index 2 in the smoke state) survives at
shifted index 0. -/
example : P2.lastCompletedCheckpoint (truncate smokeState 1)
    = some (2 - cutOf smokeState 1) :=
  lastCompletedCheckpoint_kept (c := smokeBound)
    ⟨by decide, by decide, by decide⟩ rfl (by decide)

end Truncation
