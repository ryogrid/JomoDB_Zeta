/-
  Undo — undo correctness and termination (PROOF-PLAN.md
  §6.2 item 6, TODO-PROOF.md S4.5).

  §6.2.6: walking a loser's chain from its last record
  via prev-LSN / CLR undo-next reaches its first record
  (all ≥ the truncation bound, by item 3) and the
  CLR-compensated result removes exactly the loser's
  effects; nested top actions (split undo as tx-0
  redo-only) preserve completed structural work.

  This module proves the chain-walk half of that item,
  at the record level of S4.3: the walk itself — where
  it goes, what it visits, that it terminates. What the
  visited records' undo *does* to the recovered content
  (the CLR-compensated result removing exactly the
  loser's effects) is the composition S4.6a performs
  with S4.3–S4.4; the walk facts proved here are its
  chain-level input. Nested top actions are tx-0
  records (the dummy CLR of `Recovery.lean`'s undo
  sink): they never belong to a loser's incarnation
  (every incarnation record has `txId = T ≠ 0`), and
  every visited position is an incarnation position, so
  a loser's walk never touches them
  (`undoChain_mem_txId` below).

  ## The walk, as the implementation performs it

  `JomoDB/Recovery.lean` (undo part 2 of `runRecovery`)
  seeds each loser `T` with the analysis ATT entry's
  `undoNextLsn` and steps: at a CLR, the next position
  is the CLR's `undoNextLsn` (skipping the record it
  compensates — already undone); at an Update /
  PageImage / PageRewrite / Abort record, the next
  position is the record's `prevLsn`; the walk stops
  when the next position is `0`. (A Commit / End /
  checkpoint record inside the chain is corruption
  there; the well-formedness below keeps visited
  positions on chain records.) The implementation's
  global order interleaves losers by descending
  `undoNextLsn`, but each loser's subsequence is
  exactly its own chain walk, which is what is modelled
  here: `undoWalk R fuel s` is the walk over the prefix
  `R` (positions are stream indices, S4.3's convention)
  from start position `s`, and `undoChain R s =
  undoWalk R s s` is the walk with the fuel its own
  termination bound supplies.

  ## The start pointer

  The walk's start is the true ATT entry's
  `undoNextLsn` (S4.3's `trueTables`). The walk
  theorems consume it through `StartOk` — the pointer
  is `0` or an incarnation position (`pos`); every
  update record above it is already compensated
  (`cover`: the resume frontier — a previous undo, or
  the abort path, has accounted for everything above
  it); and a CLR above it compensates only records
  above it (`barrier`). `start_ok_of_att` below
  discharges `StartOk` for the ATT pointer of a loser
  entry, under the chain well-formedness `UndoWF` and
  S4.3's `NoWriteAfterAbort`.

  ## Well-formedness hypotheses (the chain discipline)

  The theorems are stated over an arbitrary prefix `R`
  and transaction `T ≠ 0` under `UndoWF R T`, the
  discipline the writer and the undo paths themselves
  maintain (design 03 §2/§5, `Recovery.lean`):

  - `genesis`: no incarnation record sits at position
    `0`. The log's own convention reads a chain pointer
    of `0` as "no predecessor / nothing left to undo"
    (`LogRecord.prevLsn`: "0 = its first record"), so a
    record *at* position 0 would conflate the pointer
    with its target — the same genesis-offset
    conflation S4.3 records for the `firstLsn = 0`
    sentinel. In a retained stream the first record is
    not a loser's record (the log opens with system /
    checkpoint traffic), so the hypothesis is the
    model's reading of that convention.
  - `types`: incarnation records are chain records
    (Update / PageImage / PageRewrite / CLR / Abort) —
    no Commit inside a loser's chain (the walk treats
    it as corruption), no End (an End closes the
    incarnation), no checkpoint/FSM records (those
    carry `txId = 0`).
  - `prev`: a non-CLR chain record's `prevLsn` is the
    previous incarnation position (the greatest below
    it), or `0` for the incarnation's first record —
    appends chain each record to the transaction's
    previous one (`LogManager`'s `prev_lsn` chaining,
    `appendUndoRecord`'s `last_lsn` chaining).
  - `clr_target`: a CLR's `undoNextLsn` is `0` (the
    CLR compensates the incarnation's first record,
    whose `prevLsn` is `0`) or the `prevLsn` of the
    update record it compensates, which sits below it
    — the undo sink writes exactly this (the sink's
    CLR carries `undoNextLsn :=` the undone record's
    `prevLsn`; the fallback CLR likewise).
  - `clr_stack`: the records a CLR jumps over are
    already compensated below it: an update record
    strictly between a CLR's target and the CLR (other
    than the target itself) is compensated by a CLR in
    between — undo writes CLRs in decreasing target
    order, so the jumped-over segment is a completed
    stack of compensations.
  - `clr_antitone`: as CLR positions increase, their
    `undoNextLsn` values do not increase — undo
    sessions stack: a later CLR compensates a record
    at or below every earlier CLR's target (several
    CLRs for one record — one per key change, plus the
    fallback — share the value).

  Discharging `UndoWF` for prefixes that real
  executions produce is writer-side work (S4.1's model,
  S5.2's inventory); this module's theorems are
  conditional on it, as §6.2.6's statement presupposes
  the discipline.

  ## The truncation bound

  Every visited position is an incarnation position of
  `T`, hence ≥ `T`'s first LSN
  (`undoChain_mem_bounds`); for a snapshot loser,
  S4.2's `undo_suffix_preserved` keeps every record
  from the ATT term of the §5.1 bound on, so the walk's
  positions are among the records truncation retained
  for it. That composition is S4.6a's; the walk-side
  fact proved here is the first-LSN bound.
-/

import Proofs.Analysis

namespace Undo

open Model JomoDB Analysis

/-! ### The walk -/

/-- The walk's next position at a record: a CLR
dictates it through its `undoNextLsn` (skipping the
record it compensates); every other record through
its `prevLsn`. Mirrors the implementation's chain
walk (`Recovery.runRecovery`, undo part 2). -/
def ptrOf (r : LogRecord) : Nat :=
  if r.type = .clr then r.undoNextLsn.toNat
  else r.prevLsn.toNat

/-- The fuel-bounded undo walk over the prefix `R`
from position `s`: visit `s`, step to `ptrOf` of the
record there, stop when the step is `0` (or the
position holds no record). Fuel bounds the number of
visits; `undoChain` supplies fuel `s`, which the
termination theorem shows is always enough. -/
def undoWalk (R : List LogRecord) (fuel : Nat)
    (s : Nat) : List Nat :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    if s = 0 then []
    else match R[s]? with
      | none => []
      | some r =>
        if ptrOf r = 0 then [s]
        else s :: undoWalk R fuel (ptrOf r)

/-- The undo chain from `s`: the walk with fuel `s`.
Under the chain discipline the visited positions are
distinct values in `[1, s]`, so `s` visits always
suffice (`undoChain_terminates`). -/
def undoChain (R : List LogRecord) (s : Nat) :
    List Nat :=
  undoWalk R s s

/-- One unfolding step of the walk. -/
theorem undoWalk_succ (R : List LogRecord) (f s : Nat) :
    undoWalk R (f + 1) s =
      if s = 0 then []
      else match R[s]? with
        | none => []
        | some r =>
          if ptrOf r = 0 then [s]
          else s :: undoWalk R f (ptrOf r) := rfl

/-- One unfolding step at a position holding a
record. -/
theorem undoWalk_succ_some (R : List LogRecord)
    (f s : Nat) {r : LogRecord}
    (hget : R[s]? = some r) (hs : s ≠ 0) :
    undoWalk R (f + 1) s =
      if ptrOf r = 0 then [s]
      else s :: undoWalk R f (ptrOf r) := by
  rw [undoWalk_succ, if_neg hs, hget]

/-- The walk from `0` is empty: `0` is the chain's
"nothing left to undo" pointer, never a position to
visit. -/
theorem undoChain_zero (R : List LogRecord) :
    undoChain R 0 = [] := rfl

/-! ### Incarnation positions -/

/-- A record of the incarnation is the log's record
at its position, and it is `T`'s. -/
theorem rec_of_incarnation {R : List LogRecord}
    {T : JomoDB.TxId} {ℓ : Nat} {r : LogRecord}
    (h : (ℓ, r) ∈ incarnation R T) :
    R[ℓ]? = some r ∧ r.txId = T := by
  have hm := incarnation_mem h
  obtain ⟨htag, hfil⟩ := List.mem_filter.mp hm
  have h' := (mem_tagFrom 0 ℓ r R).mp htag
  obtain ⟨_, _, hget⟩ := h'
  simp only [Nat.sub_zero] at hget
  exact ⟨hget, by simpa using hfil⟩

/-- The record at an incarnation position is unique. -/
theorem incRec_unique {R : List LogRecord} {T : JomoDB.TxId}
    {ℓ : Nat} {r₁ r₂ : LogRecord}
    (h₁ : (ℓ, r₁) ∈ incarnation R T)
    (h₂ : (ℓ, r₂) ∈ incarnation R T) : r₁ = r₂ := by
  have g₁ := (rec_of_incarnation h₁).1
  have g₂ := (rec_of_incarnation h₂).1
  rw [g₁] at g₂
  exact Option.some.inj g₂

/-- The incarnation positions below `ℓ`. -/
def incBelow (R : List LogRecord) (T : JomoDB.TxId)
    (ℓ : Nat) : List Nat :=
  ((incarnation R T).filter
    (fun p => p.1 < ℓ)).map Prod.fst

/-- The chain predecessor of position `ℓ` in `T`'s
incarnation: the greatest incarnation position below
`ℓ`, or `0` when there is none. -/
def incPrev (R : List LogRecord) (T : JomoDB.TxId)
    (ℓ : Nat) : Nat :=
  (incBelow R T ℓ).foldl max 0

theorem mem_incBelow {R : List LogRecord} {T : JomoDB.TxId}
    {ℓ j : Nat} :
    j ∈ incBelow R T ℓ
      ↔ ∃ r, (j, r) ∈ incarnation R T ∧ j < ℓ := by
  unfold incBelow
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, hj⟩
    obtain ⟨hmem, hlt⟩ := List.mem_filter.mp hp
    have hlt' : p.1 < ℓ := of_decide_eq_true hlt
    exact ⟨p.2, hj ▸ hmem, hj ▸ hlt'⟩
  · rintro ⟨r, hmem, hlt⟩
    exact ⟨(j, r),
      List.mem_filter.mpr ⟨hmem, decide_eq_true hlt⟩,
      rfl⟩

/-- A fold of `max` is at least its initial value. -/
theorem foldl_max_ge_init : ∀ (l : List Nat) (a : Nat),
    a ≤ l.foldl max a := by
  intro l
  induction l with
  | nil => intro a; exact Nat.le_refl a
  | cons x xs ih =>
    intro a
    show a ≤ xs.foldl max (max a x)
    exact Nat.le_trans (Nat.le_max_left a x) (ih _)

/-- A fold of `max` is at least each element. -/
theorem foldl_max_ge_mem : ∀ (l : List Nat)
    (a j : Nat), j ∈ l → j ≤ l.foldl max a := by
  intro l
  induction l with
  | nil => intro a j hj; simp at hj
  | cons x xs ih =>
    intro a j hj
    show j ≤ xs.foldl max (max a x)
    cases hj with
    | head =>
      exact Nat.le_trans (Nat.le_max_right a x)
        (foldl_max_ge_init xs _)
    | tail _ hj' => exact ih _ j hj'

/-- A fold of `max` is its initial value or one of
the elements. -/
theorem foldl_max_cases : ∀ (l : List Nat) (a : Nat),
    l.foldl max a = a ∨ l.foldl max a ∈ l := by
  intro l
  induction l with
  | nil => intro a; exact Or.inl rfl
  | cons x xs ih =>
    intro a
    show xs.foldl max (max a x) = a
      ∨ xs.foldl max (max a x) ∈ x :: xs
    cases ih (max a x) with
    | inl h =>
      rw [h]
      cases Nat.le_total a x with
      | inl hle =>
        rw [Nat.max_eq_right hle]
        exact Or.inr (List.Mem.head xs)
      | inr hle =>
        rw [Nat.max_eq_left hle]
        exact Or.inl rfl
    | inr h => exact Or.inr (List.Mem.tail x h)

/-- An incarnation position below `ℓ` is at most
`incPrev R T ℓ`. -/
theorem le_incPrev_of_mem {R : List LogRecord}
    {T : JomoDB.TxId} {ℓ j : Nat} (hj : j < ℓ)
    (h : ∃ r, (j, r) ∈ incarnation R T) :
    j ≤ incPrev R T ℓ :=
  foldl_max_ge_mem _ 0 j
    ((mem_incBelow).mpr ⟨h.choose, h.choose_spec, hj⟩)

/-- `incPrev` is `0` or an incarnation position
below `ℓ`. -/
theorem incPrev_cases (R : List LogRecord) (T : JomoDB.TxId)
    (ℓ : Nat) :
    incPrev R T ℓ = 0
      ∨ ∃ r, (incPrev R T ℓ, r) ∈ incarnation R T
        ∧ incPrev R T ℓ < ℓ := by
  unfold incPrev
  cases foldl_max_cases (incBelow R T ℓ) 0 with
  | inl h => exact Or.inl h
  | inr h =>
    obtain ⟨r, hr, hlt⟩ := (mem_incBelow).mp h
    exact Or.inr ⟨r, hr, hlt⟩

/-- Every incarnation position below `ℓ` is at most
`incPrev R T ℓ`. -/
theorem le_incPrev {R : List LogRecord} {T : JomoDB.TxId}
    {ℓ j : Nat} {r : LogRecord}
    (h : (j, r) ∈ incarnation R T) (hj : j < ℓ) :
    j ≤ incPrev R T ℓ :=
  le_incPrev_of_mem hj ⟨r, h⟩

/-! ### Compensation and the chain discipline -/

/-- An update record at position `u` of `T`'s
incarnation is **already compensated** in `R`: some
CLR of the incarnation above `u` carries
`undoNextLsn = prevLsn` of the record at `u` — the
CLR the undo of `u` wrote (or a later CLR stacked at
the same value). The walk jumps over exactly these
records. -/
def Compensated (R : List LogRecord) (T : JomoDB.TxId)
    (u : Nat) : Prop :=
  ∃ (ru : LogRecord) (ℓ : Nat) (rc : LogRecord),
    (u, ru) ∈ incarnation R T ∧ ru.type = .update ∧
    (ℓ, rc) ∈ incarnation R T ∧ rc.type = .clr ∧
    u < ℓ ∧ rc.undoNextLsn.toNat = ru.prevLsn.toNat

/-- **The chain discipline** (`UndoWF`): the
well-formedness of `T`'s incarnation in `R` that the
undo walk reads. See the module header for the
field-by-field reading and its implementation
anchors. -/
structure UndoWF (R : List LogRecord)
    (T : JomoDB.TxId) : Prop where
  /-- No incarnation record sits at position `0`:
  the pointer value `0` is unambiguous. -/
  genesis : ∀ p ∈ incarnation R T, 1 ≤ p.1
  /-- Incarnation records are chain records. -/
  types : ∀ p ∈ incarnation R T,
    p.2.type = .update ∨ p.2.type = .pageImage ∨
    p.2.type = .pageRewrite ∨ p.2.type = .clr ∨
    p.2.type = .abort
  /-- A non-CLR chain record's `prevLsn` is the
  previous incarnation position, or `0` for the
  incarnation's first record. -/
  prev : ∀ p ∈ incarnation R T, p.2.type ≠ .clr →
    p.2.prevLsn.toNat = incPrev R T p.1
  /-- A CLR's `undoNextLsn` is `0`, or the `prevLsn`
  of the update record it compensates below it. -/
  clr_target : ∀ p ∈ incarnation R T,
    p.2.type = .clr →
    p.2.undoNextLsn.toNat = 0 ∨
    ∃ (u : Nat) (ru : LogRecord),
      (u, ru) ∈ incarnation R T ∧ ru.type = .update ∧
      u < p.1 ∧ p.2.undoNextLsn.toNat
        = ru.prevLsn.toNat
  /-- The records a CLR jumps over (other than its
  target) are compensated by CLRs in between. -/
  clr_stack : ∀ p ∈ incarnation R T,
    p.2.type = .clr →
    ∀ (w : Nat) (rw : LogRecord),
      (w, rw) ∈ incarnation R T →
      rw.type = .update →
      p.2.undoNextLsn.toNat < w → w < p.1 →
      rw.prevLsn.toNat ≠ p.2.undoNextLsn.toNat →
      ∃ (q : Nat) (rq : LogRecord),
        (q, rq) ∈ incarnation R T ∧ rq.type = .clr ∧
        w < q ∧ q < p.1 ∧
        rq.undoNextLsn.toNat = rw.prevLsn.toNat
  /-- CLR `undoNextLsn` values do not increase as
  CLR positions increase. -/
  clr_antitone : ∀ (p q : Nat × LogRecord),
    p ∈ incarnation R T → q ∈ incarnation R T →
    p.2.type = .clr → q.2.type = .clr → p.1 < q.1 →
    q.2.undoNextLsn.toNat ≤ p.2.undoNextLsn.toNat

/-- The **barrier** property of a start pointer `s`:
a CLR above `s` compensates only update records
above `s`. This is what keeps the walk from ever
landing on an already-compensated record below a
higher CLR. -/
def Barrier (R : List LogRecord) (T : JomoDB.TxId)
    (s : Nat) : Prop :=
  ∀ (ℓ : Nat) (rc : LogRecord) (u : Nat)
    (ru : LogRecord),
    (ℓ, rc) ∈ incarnation R T → rc.type = .clr →
    (u, ru) ∈ incarnation R T → ru.type = .update →
    u < ℓ → rc.undoNextLsn.toNat = ru.prevLsn.toNat →
    s < ℓ → s < u

/-- **Start correctness** for the walk from `s`:
the pointer is `0` or an incarnation position;
every update record above it is already
compensated (the resume frontier); and the barrier
holds. `start_ok_of_att` discharges this for the
true ATT entry's `undoNextLsn` of a loser. -/
structure StartOk (R : List LogRecord)
    (T : JomoDB.TxId) (s : Nat) : Prop where
  pos : s = 0 ∨ ∃ r, (s, r) ∈ incarnation R T
  cover : ∀ (w : Nat) (rw : LogRecord),
    (w, rw) ∈ incarnation R T → rw.type = .update →
    s < w → Compensated R T w
  barrier : Barrier R T s

/-! ### Pointer facts -/

/-- The pointer at an incarnation record is `0` or
points strictly below the record. -/
theorem ptrOf_eq_zero_or_lt (hWF : UndoWF R T)
    {s : Nat} {r : LogRecord}
    (hs : (s, r) ∈ incarnation R T) :
    ptrOf r = 0 ∨ ptrOf r < s := by
  by_cases hc : r.type = .clr
  · obtain h0 | ⟨u, ru, hu, hru, hult, heq⟩ :=
      hWF.clr_target (s, r) hs hc
    · exact Or.inl (by
        unfold ptrOf
        rw [if_pos hc]
        exact h0)
    · have hprev : ru.prevLsn.toNat = incPrev R T u :=
        hWF.prev (u, ru) hu (by simp [hru])
      cases incPrev_cases R T u with
      | inl h0 =>
        exact Or.inl (by
          unfold ptrOf
          rw [if_pos hc, heq, hprev, h0])
      | inr hmem =>
        obtain ⟨r', -, hlt'⟩ := hmem
        exact Or.inr (by
          unfold ptrOf
          rw [if_pos hc, heq, hprev]
          exact Nat.lt_trans hlt' hult)
  · have hprev : r.prevLsn.toNat = incPrev R T s :=
      hWF.prev (s, r) hs hc
    cases incPrev_cases R T s with
    | inl h0 =>
      exact Or.inl (by
        unfold ptrOf
        rw [if_neg hc, hprev, h0])
    | inr hmem =>
      obtain ⟨r', -, hlt'⟩ := hmem
      exact Or.inr (by
        unfold ptrOf
        rw [if_neg hc, hprev]
        exact hlt')

/-- The pointer at an incarnation record is `0` or
an incarnation position below the record. -/
theorem ptrOf_eq_zero_or_mem (hWF : UndoWF R T)
    {s : Nat} {r : LogRecord}
    (hs : (s, r) ∈ incarnation R T) :
    ptrOf r = 0
      ∨ ∃ r', (ptrOf r, r') ∈ incarnation R T
        ∧ ptrOf r < s := by
  by_cases hc : r.type = .clr
  · obtain h0 | ⟨u, ru, hu, hru, hult, heq⟩ :=
      hWF.clr_target (s, r) hs hc
    · exact Or.inl (by
        unfold ptrOf
        rw [if_pos hc]
        exact h0)
    · have hprev : ru.prevLsn.toNat = incPrev R T u :=
        hWF.prev (u, ru) hu (by simp [hru])
      cases incPrev_cases R T u with
      | inl h0 =>
        exact Or.inl (by
          unfold ptrOf
          rw [if_pos hc, heq, hprev, h0])
      | inr hmem =>
        refine Or.inr ⟨hmem.choose, ?_, ?_⟩
        · have h1 : ptrOf r = incPrev R T u := by
            unfold ptrOf
            rw [if_pos hc, heq, hprev]
          rw [h1]
          exact hmem.choose_spec.1
        · have h1 : ptrOf r = incPrev R T u := by
            unfold ptrOf
            rw [if_pos hc, heq, hprev]
          rw [h1]
          exact Nat.lt_trans hmem.choose_spec.2 hult
  · have hprev : r.prevLsn.toNat = incPrev R T s :=
      hWF.prev (s, r) hs hc
    cases incPrev_cases R T s with
    | inl h0 =>
      exact Or.inl (by
        unfold ptrOf
        rw [if_neg hc, hprev, h0])
    | inr hmem =>
      refine Or.inr ⟨hmem.choose, ?_, ?_⟩
      · have h1 : ptrOf r = incPrev R T s := by
          unfold ptrOf
          rw [if_neg hc, hprev]
        rw [h1]
        exact hmem.choose_spec.1
      · have h1 : ptrOf r = incPrev R T s := by
          unfold ptrOf
          rw [if_neg hc, hprev]
        rw [h1]
        exact hmem.choose_spec.2

/-! ### The first LSN -/

/-- `T`'s first LSN in `R`: the position of the
first ATT-affecting record of its incarnation — the
true ATT entry's `firstLsn` (S4.3's `att_firstLsn`).
`0` when the incarnation holds no such record. -/
def firstPos (R : List LogRecord) (T : JomoDB.TxId) :
    Nat :=
  ((firstTx (incarnation R T)).map Prod.fst).getD 0

/-- Every ATT-affecting incarnation position is at
least `firstPos`. -/
theorem firstPos_le {R : List LogRecord}
    {T : JomoDB.TxId} {p : Nat × LogRecord}
    (hp : p ∈ incarnation R T)
    (htx : isTxType p.2.type = true) :
    firstPos R T ≤ p.1 := by
  unfold firstPos
  cases h : firstTx (incarnation R T) with
  | none =>
    have hcon := (firstTx_none_iff).mp h p hp
    rw [htx] at hcon
    simp at hcon
  | some q =>
    exact firstTx_min (incarnation_pairwise R T) h
      p hp htx

/-- Under the chain discipline every incarnation
record is ATT-affecting, so every incarnation
position is at least `firstPos`. -/
theorem firstPos_le_of_inc (hWF : UndoWF R T)
    {p : Nat × LogRecord}
    (hp : p ∈ incarnation R T) :
    firstPos R T ≤ p.1 := by
  apply firstPos_le hp
  obtain h | h | h | h | h := hWF.types p hp <;>
    simp [isTxType, h]

/-- The true ATT entry's `firstLsn` is `firstPos`. -/
theorem att_firstLsn_eq_firstPos
    (R : List LogRecord) {T : JomoDB.TxId}
    (hT : T ≠ 0) {a : AttState}
    (ha : alookup (trueTables R).att T = some a) :
    a.firstLsn = firstPos R T := by
  have h := att_firstLsn R hT
  rw [ha] at h
  cases hft : firstTx (incarnation R T) with
  | none =>
    rw [hft] at h
    simp at h
  | some q =>
    rw [hft] at h
    have h1 : a.firstLsn = q.1 := by
      have h2 : (some a.firstLsn : Option Nat)
          = some q.1 := by simpa using h
      exact Option.some.inj h2
    unfold firstPos
    rw [hft]
    exact h1

/-! ### Termination: fuel irrelevance -/

/-- **Termination (fuel form).** From an incarnation
position `s`, any fuel `≥ s` computes the same walk
as fuel `s`: the walk terminates within `s` steps,
because every step strictly decreases the position. -/
theorem walk_eq_chain (hWF : UndoWF R T) :
    ∀ s : Nat, (∃ r, (s, r) ∈ incarnation R T) →
    ∀ f : Nat, s ≤ f → undoWalk R f s = undoChain R s := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    rintro ⟨r, hr⟩ f hf
    have hs1 : 1 ≤ s := hWF.genesis (s, r) hr
    have hget : R[s]? = some r :=
      (rec_of_incarnation hr).1
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 :=
      ⟨f - 1, by omega⟩
    rw [undoWalk_succ_some R f' s hget (by omega)]
    obtain ⟨g, rfl⟩ : ∃ g, s = g + 1 :=
      ⟨s - 1, by omega⟩
    show _ = undoWalk R (g + 1) (g + 1)
    rw [undoWalk_succ_some R g (g + 1) hget (by omega)]
    by_cases hv : ptrOf r = 0
    · rw [if_pos hv, if_pos hv]
    · rw [if_neg hv, if_neg hv]
      obtain ⟨r', hvmem, hvlt⟩ :=
        (ptrOf_eq_zero_or_mem hWF hr).resolve_left hv
      have h1 : undoWalk R f' (ptrOf r)
          = undoChain R (ptrOf r) :=
        ih (ptrOf r) hvlt ⟨r', hvmem⟩ f' (by omega)
      have h2 : undoWalk R g (ptrOf r)
          = undoChain R (ptrOf r) :=
        ih (ptrOf r) hvlt ⟨r', hvmem⟩ g (by omega)
      rw [h1, h2]

/-- One step of the chain: from an incarnation
position, the chain is `[s]` when the pointer is
`0`, else `s` followed by the chain from the
pointer. -/
theorem undoChain_eq (hWF : UndoWF R T)
    {s : Nat} {r : LogRecord}
    (hr : (s, r) ∈ incarnation R T) :
    undoChain R s =
      if ptrOf r = 0 then [s]
      else s :: undoChain R (ptrOf r) := by
  have hs1 : 1 ≤ s := hWF.genesis (s, r) hr
  have hget : R[s]? = some r :=
    (rec_of_incarnation hr).1
  obtain ⟨g, rfl⟩ : ∃ g, s = g + 1 :=
    ⟨s - 1, by omega⟩
  show undoWalk R (g + 1) (g + 1) = _
  rw [undoWalk_succ_some R g (g + 1) hget (by omega)]
  by_cases hv : ptrOf r = 0
  · rw [if_pos hv, if_pos hv]
  · rw [if_neg hv, if_neg hv]
    obtain ⟨r', hvmem, hvlt⟩ :=
      (ptrOf_eq_zero_or_mem hWF hr).resolve_left hv
    have h1 : undoWalk R g (ptrOf r)
        = undoChain R (ptrOf r) :=
      walk_eq_chain hWF (ptrOf r) ⟨r', hvmem⟩ g
        (by omega)
    rw [h1]

/-! ### The barrier descends -/

/-- The start position itself, when it holds an
update record, is not compensated: a compensating
CLR above it would contradict the barrier. -/
theorem not_compensated_start (hB : Barrier R T s)
    {r : LogRecord} (hr : (s, r) ∈ incarnation R T)
    (hru : r.type = .update) :
    ¬ Compensated R T s := by
  rintro ⟨ru', ℓ, rc, hu', hru', hℓ, hrc, hult, heq⟩
  have h2 := hB ℓ rc s ru' hℓ hrc hu' hru' hult heq hult
  exact Nat.lt_irrefl s h2

/-- The barrier descends along the walk: if it
holds at `s`, it holds at the walk's next position. -/
theorem barrier_step (hWF : UndoWF R T)
    {s : Nat} {r : LogRecord}
    (hr : (s, r) ∈ incarnation R T)
    (hB : Barrier R T s)
    (hv : ptrOf r ≠ 0) :
    Barrier R T (ptrOf r) := by
  intro ℓ rc u ru hℓ hrc hu hru hult heq hlt
  have hptr : ptrOf r < s :=
    (ptrOf_eq_zero_or_lt hWF hr).resolve_left hv
  have hprevu : ru.prevLsn.toNat = incPrev R T u :=
    hWF.prev (u, ru) hu (by simp [hru])
  have hinc : incPrev R T u < u := by
    cases incPrev_cases R T u with
    | inl h0 =>
      rw [h0]
      have hu1 : 1 ≤ u := hWF.genesis (u, ru) hu
      omega
    | inr hmem =>
      obtain ⟨r', -, hlt'⟩ := hmem
      exact hlt'
  rcases Nat.lt_trichotomy ℓ s with hℓs | hℓs | hℓs
  · by_cases hrcs : r.type = .clr
    · have hanti : r.undoNextLsn.toNat
          ≤ rc.undoNextLsn.toNat :=
        hWF.clr_antitone (ℓ, rc) (s, r)
          hℓ hr hrc hrcs hℓs
      have hptreq : ptrOf r = r.undoNextLsn.toNat := by
        unfold ptrOf
        rw [if_pos hrcs]
      rw [hptreq]
      omega
    · have hptreq : ptrOf r = incPrev R T s := by
        unfold ptrOf
        rw [if_neg hrcs]
        exact hWF.prev (s, r) hr hrcs
      have hle : ℓ ≤ incPrev R T s := le_incPrev hℓ hℓs
      omega
  · subst hℓs
    have hrcr : rc = r := incRec_unique hℓ hr
    have hptreq : ptrOf r = ru.prevLsn.toNat := by
      have hrtype : r.type = .clr := hrcr ▸ hrc
      calc ptrOf r = r.undoNextLsn.toNat := by
            unfold ptrOf
            rw [if_pos hrtype]
        _ = rc.undoNextLsn.toNat := by rw [hrcr]
        _ = ru.prevLsn.toNat := heq
    rw [hptreq, hprevu]
    exact hinc
  · have h2 := hB ℓ rc u ru hℓ hrc hu hru hult heq hℓs
    omega

/-! ### The chain specification -/

/-- The specification of the chain from an
incarnation position `s` satisfying the barrier:
visited positions are incarnation positions `≤ s`;
the chain is strictly decreasing; its length is
`≤ s`; it ends at a position whose pointer is `0`,
the least visited position; and an update record at
a position `≤ s` is visited iff it is not already
compensated. -/
def ChainSpec (R : List LogRecord) (T : JomoDB.TxId)
    (s : Nat) : Prop :=
  (∀ ℓ ∈ undoChain R s,
    (∃ r, (ℓ, r) ∈ incarnation R T) ∧ ℓ ≤ s) ∧
  List.Pairwise (fun a b : Nat => b < a)
    (undoChain R s) ∧
  (undoChain R s).length ≤ s ∧
  (∃ m, m ∈ undoChain R s ∧
    (∀ r, (m, r) ∈ incarnation R T → ptrOf r = 0) ∧
    ∀ ℓ ∈ undoChain R s, m ≤ ℓ) ∧
  (∀ (u : Nat) (ru : LogRecord),
    (u, ru) ∈ incarnation R T → ru.type = .update →
    u ≤ s →
    (u ∈ undoChain R s ↔ ¬ Compensated R T u))

/-- The chain specification, by strong induction on
the start position: the walk steps to a strictly
smaller position, where the induction hypothesis —
with the descended barrier — applies. -/
theorem chain_spec (hWF : UndoWF R T) :
    ∀ s : Nat, Barrier R T s →
    (∃ r, (s, r) ∈ incarnation R T) →
    ChainSpec R T s := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro hB hsmem
    obtain ⟨r, hr⟩ := hsmem
    have hs1 : 1 ≤ s := hWF.genesis (s, r) hr
    by_cases hv : ptrOf r = 0
    · have hchain : undoChain R s = [s] := by
        rw [undoChain_eq hWF hr, if_pos hv]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro ℓ hℓ
        rw [hchain] at hℓ
        have hℓs : ℓ = s := by simpa using hℓ
        rw [hℓs]
        exact ⟨⟨r, hr⟩, Nat.le_refl s⟩
      · rw [hchain]
        exact List.pairwise_singleton _ _
      · rw [hchain]
        exact hs1
      · refine ⟨s, ?_, ?_, ?_⟩
        · rw [hchain]
          exact List.mem_cons_self
        · intro r' hr'
          have hrr : r' = r := incRec_unique hr' hr
          rw [hrr]
          exact hv
        · intro ℓ hℓ
          rw [hchain] at hℓ
          have hℓs : ℓ = s := by simpa using hℓ
          omega
      · intro u ru hu hru hus
        by_cases hus2 : u = s
        · subst hus2
          have hru2 : ru = r := incRec_unique hu hr
          subst hru2
          constructor
          · intro _
            exact not_compensated_start hB hr hru
          · intro _
            rw [hchain]
            exact List.mem_cons_self
        · have hult : u < s := by omega
          have hu1 : 1 ≤ u := hWF.genesis (u, ru) hu
          constructor
          · intro hmem
            rw [hchain] at hmem
            have hus3 : u = s := by simpa using hmem
            exact absurd hus3 hus2
          · intro hnc
            exfalso
            apply hnc
            by_cases hc : r.type = .clr
            · have h1 : ptrOf r
                  = r.undoNextLsn.toNat := by
                unfold ptrOf
                rw [if_pos hc]
              by_cases hpe : ru.prevLsn.toNat = 0
              · exact ⟨ru, s, r, hu, hru, hr, hc, hult,
                  by omega⟩
              · have hlt1 : r.undoNextLsn.toNat < u := by
                  omega
                have hne1 : ru.prevLsn.toNat
                    ≠ r.undoNextLsn.toNat := by
                  omega
                obtain ⟨q, rq, hq, hrq, huq, hqs,
                  heqq⟩ :=
                  hWF.clr_stack (s, r) hr hc u ru hu
                    hru hlt1 hult hne1
                exact ⟨ru, q, rq, hu, hru, hq, hrq,
                  huq, heqq⟩
            · have hprev : r.prevLsn.toNat
                  = incPrev R T s :=
                hWF.prev (s, r) hr hc
              have hptr : ptrOf r = r.prevLsn.toNat := by
                unfold ptrOf
                rw [if_neg hc]
              have hle : u ≤ incPrev R T s :=
                le_incPrev hu hult
              rw [hptr, hprev] at hv
              exact (show False by omega).elim
    · have hchain : undoChain R s
          = s :: undoChain R (ptrOf r) := by
        rw [undoChain_eq hWF hr, if_neg hv]
      obtain ⟨r', hvmem, hvlt⟩ :=
        (ptrOf_eq_zero_or_mem hWF hr).resolve_left hv
      have hBv : Barrier R T (ptrOf r) :=
        barrier_step hWF hr hB hv
      obtain ⟨hb, hp, hl, he, hx⟩ :=
        ih (ptrOf r) hvlt hBv ⟨r', hvmem⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro ℓ hℓ
        rw [hchain] at hℓ
        cases List.mem_cons.mp hℓ with
        | inl h =>
          rw [h]
          exact ⟨⟨r, hr⟩, Nat.le_refl s⟩
        | inr h =>
          have hb' := hb ℓ h
          exact ⟨hb'.1, by omega⟩
      · rw [hchain]
        apply List.pairwise_cons.mpr
        constructor
        · intro a ha
          show a < s
          have ha' := (hb a ha).2
          omega
        · exact hp
      · rw [hchain]
        simp only [List.length_cons]
        omega
      · obtain ⟨m, hm, hm0, hmin⟩ := he
        refine ⟨m, ?_, hm0, ?_⟩
        · rw [hchain]
          exact List.mem_cons_of_mem s hm
        · intro ℓ hℓ
          rw [hchain] at hℓ
          cases List.mem_cons.mp hℓ with
          | inl h =>
            have hm' := (hb m hm).2
            omega
          | inr h => exact hmin ℓ h
      · intro u ru hu hru hus
        by_cases hus2 : u = s
        · subst hus2
          have hru2 : ru = r := incRec_unique hu hr
          subst hru2
          constructor
          · intro _
            exact not_compensated_start hB hr hru
          · intro _
            rw [hchain]
            exact List.mem_cons_self
        · by_cases huv : u ≤ ptrOf r
          · have hxu := hx u ru hu hru huv
            constructor
            · intro hmem
              rw [hchain] at hmem
              cases List.mem_cons.mp hmem with
              | inl h => exact absurd h hus2
              | inr h => exact hxu.mp h
            · intro hnc
              rw [hchain]
              exact List.mem_cons_of_mem s (hxu.mpr hnc)
          · have hult : u < s := by omega
            have hu1 : 1 ≤ u := hWF.genesis (u, ru) hu
            constructor
            · intro hmem
              rw [hchain] at hmem
              cases List.mem_cons.mp hmem with
              | inl h => exact absurd h hus2
              | inr h =>
                have hb' := (hb u h).2
                exact (show False by omega).elim
            · intro hnc
              exfalso
              apply hnc
              by_cases hc : r.type = .clr
              · have h1 : ptrOf r
                    = r.undoNextLsn.toNat := by
                  unfold ptrOf
                  rw [if_pos hc]
                by_cases hpe : ru.prevLsn.toNat
                    = ptrOf r
                · exact ⟨ru, s, r, hu, hru, hr, hc,
                    hult, by omega⟩
                · have hlt1 : r.undoNextLsn.toNat
                      < u := by
                    omega
                  have hne1 : ru.prevLsn.toNat
                      ≠ r.undoNextLsn.toNat := by
                    omega
                  obtain ⟨q, rq, hq, hrq, huq, hqs,
                    heqq⟩ :=
                    hWF.clr_stack (s, r) hr hc u ru hu
                      hru hlt1 hult hne1
                  exact ⟨ru, q, rq, hu, hru, hq, hrq,
                    huq, heqq⟩
              · have hprev : r.prevLsn.toNat
                    = incPrev R T s :=
                  hWF.prev (s, r) hr hc
                have hptr : ptrOf r
                    = r.prevLsn.toNat := by
                  unfold ptrOf
                  rw [if_neg hc]
                have hle : u ≤ incPrev R T s :=
                  le_incPrev hu hult
                exact (show False by omega).elim

/-! ### Headline consequences -/

/-- **(c) Termination.** Any fuel at least the
start position computes the full chain: the walk
terminates, within `s` steps. -/
theorem undoChain_terminates (hWF : UndoWF R T)
    {s : Nat} (hs : ∃ r, (s, r) ∈ incarnation R T)
    (f : Nat) (hf : s ≤ f) :
    undoWalk R f s = undoChain R s :=
  walk_eq_chain hWF s hs f hf

/-- **(b) Bounds.** Every visited position is an
incarnation position of `T`, at least `T`'s first
LSN and at most the start. -/
theorem undoChain_mem_bounds (hWF : UndoWF R T)
    (hB : Barrier R T s)
    (hs : ∃ r, (s, r) ∈ incarnation R T)
    {ℓ : Nat} (hℓ : ℓ ∈ undoChain R s) :
    (∃ r, (ℓ, r) ∈ incarnation R T)
      ∧ firstPos R T ≤ ℓ ∧ ℓ ≤ s := by
  have hspec := (chain_spec hWF s hB hs).1 ℓ hℓ
  refine ⟨hspec.1, ?_, hspec.2⟩
  obtain ⟨r, hr⟩ := hspec.1
  exact firstPos_le_of_inc hWF hr

/-- Every record the walk visits is `T`'s own:
tx-0 records — the dummy CLRs closing nested top
actions — are never visited by a loser's walk. -/
theorem undoChain_mem_txId (hWF : UndoWF R T)
    (hB : Barrier R T s)
    (hs : ∃ r, (s, r) ∈ incarnation R T)
    {ℓ : Nat} (hℓ : ℓ ∈ undoChain R s)
    {r : LogRecord} (hr : (ℓ, r) ∈ incarnation R T) :
    r.txId = T :=
  (rec_of_incarnation hr).2

/-- **Reverse order.** The chain is strictly
decreasing: update records are undone in decreasing
position order. -/
theorem undoChain_pairwise_gt (hWF : UndoWF R T)
    (hB : Barrier R T s)
    (hs : ∃ r, (s, r) ∈ incarnation R T) :
    List.Pairwise (fun a b : Nat => b < a)
      (undoChain R s) :=
  (chain_spec hWF s hB hs).2.1

/-- The chain has no duplicates: each record is
undone at most once. -/
theorem undoChain_nodup (hWF : UndoWF R T)
    (hB : Barrier R T s)
    (hs : ∃ r, (s, r) ∈ incarnation R T) :
    (undoChain R s).Nodup :=
  (undoChain_pairwise_gt hWF hB hs).imp
    (fun {a b} (h : b < a) => by omega)

/-- **(c) Length bound.** The chain has at most
`s` entries. -/
theorem undoChain_length_le (hWF : UndoWF R T)
    (hB : Barrier R T s)
    (hs : ∃ r, (s, r) ∈ incarnation R T) :
    (undoChain R s).length ≤ s :=
  (chain_spec hWF s hB hs).2.2.1

/-- **(a) The walk reaches the chain's end.** Some
visited position — the least visited — has pointer
`0`: the walk runs the chain down to `T`'s first
record. -/
theorem undoChain_end (hWF : UndoWF R T)
    (hB : Barrier R T s)
    (hs : ∃ r, (s, r) ∈ incarnation R T) :
    ∃ m ∈ undoChain R s,
      (∀ r, (m, r) ∈ incarnation R T → ptrOf r = 0)
      ∧ ∀ ℓ ∈ undoChain R s, m ≤ ℓ :=
  (chain_spec hWF s hB hs).2.2.2.1

/-- **(a) Nothing uncompensated below the end.**
Every update record below the chain's least visited
position is already compensated: the walk leaves no
un-undone record behind it, so together with the
exactness below, the first record of the incarnation
is visited or compensated. -/
theorem undoChain_below_end_compensated
    (hWF : UndoWF R T) (hB : Barrier R T s)
    (hs : ∃ r, (s, r) ∈ incarnation R T)
    {m : Nat} (hm : m ∈ undoChain R s)
    (hmin : ∀ ℓ ∈ undoChain R s, m ≤ ℓ)
    {u : Nat} {ru : LogRecord}
    (hu : (u, ru) ∈ incarnation R T)
    (hru : ru.type = .update) (hum : u < m) :
    Compensated R T u := by
  have hspec := chain_spec hWF s hB hs
  have hub : u ≤ s := by
    have hm' := (hspec.1 m hm).2
    omega
  have hnotin : u ∉ undoChain R s := by
    intro hmem
    have hle := hmin u hmem
    omega
  exact Classical.byContradiction
    (fun hnc => hnotin
      ((hspec.2.2.2.2 u ru hu hru hub).mpr hnc))

/-- **(b) Exactness.** For a start satisfying
`StartOk`, an update record of `T`'s incarnation is
visited by the walk iff it is not already
compensated: with `undoChain_nodup` and
`undoChain_pairwise_gt`, the walk undoes each
uncompensated update record exactly once, in
decreasing order, and no compensated one. -/
theorem undoChain_update_mem_iff (hWF : UndoWF R T)
    (hS : StartOk R T s)
    {u : Nat} {ru : LogRecord}
    (hu : (u, ru) ∈ incarnation R T)
    (hru : ru.type = .update) :
    u ∈ undoChain R s ↔ ¬ Compensated R T u := by
  rcases hS.pos with hs0 | hs
  · subst hs0
    have hu1 : 1 ≤ u := hWF.genesis (u, ru) hu
    constructor
    · intro hmem
      rw [undoChain_zero] at hmem
      simp at hmem
    · intro hnc
      have hcomp := hS.cover u ru hu hru (by omega)
      exact (hnc hcomp).elim
  · have hspec := chain_spec hWF s hS.barrier hs
    by_cases hus : u ≤ s
    · exact hspec.2.2.2.2 u ru hu hru hus
    · constructor
      · intro hmem
        have hub := (hspec.1 u hmem).2
        exact (show False by omega).elim
      · intro hnc
        have hcomp := hS.cover u ru hu hru (by omega)
        exact (hnc hcomp).elim

/-! ### The ATT start pointer -/

/-- `incPrev` at an incarnation position is
strictly below it. -/
theorem incPrev_lt (hWF : UndoWF R T)
    {u : Nat} {ru : LogRecord}
    (hu : (u, ru) ∈ incarnation R T) :
    incPrev R T u < u := by
  cases incPrev_cases R T u with
  | inl h0 =>
    rw [h0]
    have hu1 : 1 ≤ u := hWF.genesis (u, ru) hu
    omega
  | inr hmem =>
    obtain ⟨r', -, hlt'⟩ := hmem
    exact hlt'

/-- A status type is Commit, CLR, or Abort. -/
theorem eq_of_isStatusType {t : LogRecordType}
    (h : isStatusType t = true) :
    t = .commit ∨ t = .clr ∨ t = .abort := by
  cases t <;> simp_all [isStatusType]

/-- An ATT entry's existence puts a last
ATT-affecting record in the incarnation. -/
theorem lastTx_some_of_att {R : List LogRecord}
    {T : JomoDB.TxId} (hT : T ≠ 0) {a : AttState}
    (ha : alookup (trueTables R).att T = some a) :
    ∃ q, lastTx (incarnation R T) = some q := by
  by_cases h : ∃ q, lastTx (incarnation R T) = some q
  · exact h
  · have hnone : lastTx (incarnation R T) = none := by
      cases hx : lastTx (incarnation R T) with
      | none => rfl
      | some q => exact absurd ⟨q, hx⟩ h
    have h2 : endFreeOf none
        (firstTx (incarnation R T)) none
        (lastStatus (incarnation R T)) = none := rfl
    rw [att_eq R hT, hnone, h2] at ha
    cases ha

/-- **The ATT start pointer is a correct start.**
For a loser entry `a` of the true ATT (status not
committing; cf. S4.3's `att_loser_iff`), the entry's
`undoNextLsn` satisfies `StartOk`, under the chain
discipline `UndoWF` and S4.3's
`NoWriteAfterAbort`. The three components are the
resume frontier of §6.2.6: the pointer is `0` or an
incarnation position; everything above it is
already compensated (the last status record's own
accounting, plus `NoWriteAfterAbort` above it); and
the barrier holds (CLR targets stack antitonically
below the last status record). -/
theorem start_ok_of_att (hWF : UndoWF R T)
    (hNWAA : NoWriteAfterAbort R)
    (hT : T ≠ 0) {a : AttState}
    (ha : alookup (trueTables R).att T = some a)
    (hloser : a.status ≠ .committing) :
    StartOk R T a.undoNextLsn := by
  cases hst : lastStatus (incarnation R T) with
  | none =>
    obtain ⟨q, hq⟩ := lastTx_some_of_att hT ha
    have hqmem : q ∈ incarnation R T :=
      (lastTx_mem hq).1
    have hlast : a.lastLsn = q.1 := by
      have h := att_lastLsn R hT
      rw [ha, hq] at h
      have h2 : (some a.lastLsn : Option Nat)
          = some q.1 := by simpa using h
      exact Option.some.inj h2
    have hstart : a.undoNextLsn = q.1 := by
      rw [att_undoNext_of_lastStatus_none R hT hst ha]
      exact hlast
    refine ⟨?_, ?_, ?_⟩
    · right
      have hqmem' : (q.1, q.2) ∈ incarnation R T :=
        hqmem
      rw [hstart]
      exact ⟨q.2, hqmem'⟩
    · intro w rw hw hru hlt
      have htx : isTxType rw.type = true := by
        simp [isTxType, hru]
      have hle := lastTx_max (incarnation_pairwise R T)
        hq (w, rw) hw htx
      exact (show False by omega).elim
    · intro ℓ rc u ru hℓ hrc hu hru hult heq hlt
      have htx : isTxType rc.type = true := by
        simp [isTxType, hrc]
      have hle := lastTx_max (incarnation_pairwise R T)
        hq (ℓ, rc) hℓ htx
      omega
  | some q =>
    have hqmem : q ∈ incarnation R T :=
      (lastStatus_mem hst).1
    have hqmem' : (q.1, q.2) ∈ incarnation R T :=
      hqmem
    have hqst : isStatusType q.2.type = true :=
      (lastStatus_mem hst).2
    have hundo := att_undoNext_of_lastStatus_some
      R hT hst ha
    rcases eq_of_isStatusType hqst with hqc | hqc | hqc
    · -- Commit: the entry is committing, not a loser.
      have hstat := att_status_of_lastStatus_some
        R hT hst ha
      rw [if_pos hqc] at hstat
      exact (hloser hstat).elim
    · -- CLR: the pointer is the CLR's undoNext.
      have hstart : a.undoNextLsn
          = q.2.undoNextLsn.toNat := by
        rw [hundo,
          if_neg (show ¬ (q.2.type = .commit) by
            simp [hqc]),
          if_pos hqc]
      refine ⟨?_, ?_, ?_⟩
      · cases hWF.clr_target q hqmem hqc with
        | inl h0 =>
          left
          rw [hstart]
          exact h0
        | inr htar =>
          obtain ⟨u, ru, hu, hru, hult, heq⟩ := htar
          have hprev : ru.prevLsn.toNat
              = incPrev R T u :=
            hWF.prev (u, ru) hu (by simp [hru])
          cases incPrev_cases R T u with
          | inl h0 =>
            left
            rw [hstart, heq, hprev, h0]
          | inr hmem =>
            obtain ⟨r', hr', -⟩ := hmem
            right
            refine ⟨r', ?_⟩
            rw [hstart, heq, hprev]
            exact hr'
      · intro w rw hw hru hlt
        rcases Nat.lt_trichotomy w q.1 with hwq | hwq
          | hwq
        · by_cases hpe : rw.prevLsn.toNat
              = q.2.undoNextLsn.toNat
          · exact ⟨rw, q.1, q.2, hw, hru, hqmem', hqc,
              hwq, hpe.symm⟩
          · have hlt1 : q.2.undoNextLsn.toNat < w := by
              omega
            have hne1 : rw.prevLsn.toNat
                ≠ q.2.undoNextLsn.toNat := hpe
            obtain ⟨q', rq, hq', hrq, huq, hqs,
              heqq⟩ :=
              hWF.clr_stack q hqmem hqc w rw hw hru
                hlt1 hwq hne1
            exact ⟨rw, q', rq, hw, hru, hq', hrq,
              huq, heqq⟩
        · have hmem' : (q.1, rw) ∈ incarnation R T :=
            hwq ▸ hw
          have hrw : rw = q.2 :=
            incRec_unique hmem' hqmem'
          rw [hrw, hqc] at hru
          exact LogRecordType.noConfusion hru
        · have hor := hNWAA q.1 w q.2 rw
            (rec_of_incarnation hqmem).1
            (rec_of_incarnation hw).1 hwq
            (by rw [(rec_of_incarnation hqmem).2,
              (rec_of_incarnation hw).2])
            (by
              rw [(rec_of_incarnation hqmem).2]
              exact hT)
            (Or.inl hqc)
          rcases hor with h | h <;>
            rw [h] at hru <;>
            exact LogRecordType.noConfusion hru
      · intro ℓ rc u ru hℓ hrc hu hru hult heq hlt
        have hstx : isStatusType rc.type = true := by
          simp [isStatusType, hrc]
        have hle := lastStatus_max
          (incarnation_pairwise R T) hst (ℓ, rc) hℓ
          hstx
        have hprevu : ru.prevLsn.toNat
            = incPrev R T u :=
          hWF.prev (u, ru) hu (by simp [hru])
        have hinc : incPrev R T u < u :=
          incPrev_lt hWF hu
        rcases Nat.lt_trichotomy ℓ q.1 with hℓq | hℓq
          | hℓq
        · have hanti : q.2.undoNextLsn.toNat
              ≤ rc.undoNextLsn.toNat :=
            hWF.clr_antitone (ℓ, rc) q hℓ hqmem hrc
              hqc hℓq
          omega
        · have hmem' : (q.1, rc) ∈ incarnation R T :=
            hℓq ▸ hℓ
          have hrcq : rc = q.2 :=
            incRec_unique hmem' hqmem'
          subst hrcq
          omega
        · omega
    · -- Abort: the pointer is the Abort record's
      -- prevLsn, the incarnation position before it.
      have hstart : a.undoNextLsn
          = incPrev R T q.1 := by
        have h1 : a.undoNextLsn
            = q.2.prevLsn.toNat := by
          rw [hundo,
            if_neg (show ¬ (q.2.type = .commit) by
              simp [hqc]),
            if_neg (show ¬ (q.2.type = .clr) by
              simp [hqc])]
        rw [h1]
        exact hWF.prev q hqmem (by simp [hqc])
      refine ⟨?_, ?_, ?_⟩
      · cases incPrev_cases R T q.1 with
        | inl h0 =>
          left
          rw [hstart, h0]
        | inr hmem =>
          obtain ⟨r', hr', -⟩ := hmem
          right
          refine ⟨r', ?_⟩
          rw [hstart]
          exact hr'
      · intro w rw hw hru hlt
        rcases Nat.lt_trichotomy w q.1 with hwq | hwq
          | hwq
        · have hle : w ≤ incPrev R T q.1 :=
            le_incPrev hw hwq
          exact (show False by omega).elim
        · have hmem' : (q.1, rw) ∈ incarnation R T :=
            hwq ▸ hw
          have hrw : rw = q.2 :=
            incRec_unique hmem' hqmem'
          rw [hrw, hqc] at hru
          exact LogRecordType.noConfusion hru
        · have hor := hNWAA q.1 w q.2 rw
            (rec_of_incarnation hqmem).1
            (rec_of_incarnation hw).1 hwq
            (by rw [(rec_of_incarnation hqmem).2,
              (rec_of_incarnation hw).2])
            (by
              rw [(rec_of_incarnation hqmem).2]
              exact hT)
            (Or.inr hqc)
          rcases hor with h | h <;>
            rw [h] at hru <;>
            exact LogRecordType.noConfusion hru
      · intro ℓ rc u ru hℓ hrc hu hru hult heq hlt
        have hstx : isStatusType rc.type = true := by
          simp [isStatusType, hrc]
        have hle := lastStatus_max
          (incarnation_pairwise R T) hst (ℓ, rc) hℓ
          hstx
        rcases Nat.lt_trichotomy ℓ q.1 with hℓq | hℓq
          | hℓq
        · have hle2 : ℓ ≤ incPrev R T q.1 :=
            le_incPrev hℓ hℓq
          omega
        · have hmem' : (q.1, rc) ∈ incarnation R T :=
            hℓq ▸ hℓ
          have hrcq : rc = q.2 :=
            incRec_unique hmem' hqmem'
          rw [hrcq, hqc] at hrc
          exact LogRecordType.noConfusion hrc
        · omega

/-! ### Smoke checks

Small literal prefixes, computed by the kernel: a
loser's chain, and the same chain after a crashed
undo wrote the CLR for its second update. -/

/-- A loser's prefix: a system record at `0`, then
two updates of transaction 5 chained by `prevLsn`. -/
def smokeUndo : List LogRecord :=
  [ { type := .beginCheckpoint },
    { type := .update, txId := 5, prevLsn := 0 },
    { type := .update, txId := 5, prevLsn := 1 } ]

example : alookup (trueTables smokeUndo).att 5
    = some ⟨.running, 1, 2, 2⟩ := by decide

example : undoChain smokeUndo 2 = [2, 1] := by decide

/-- The same prefix after a crashed undo wrote the
CLR for the second update: the ATT entry points at
`1`, and the walk from the CLR itself skips the
compensated record. -/
def smokeUndoClr : List LogRecord :=
  [ { type := .beginCheckpoint },
    { type := .update, txId := 5, prevLsn := 0 },
    { type := .update, txId := 5, prevLsn := 1 },
    { type := .clr, txId := 5, undoNextLsn := 1 } ]

example : alookup (trueTables smokeUndoClr).att 5
    = some ⟨.aborting, 1, 3, 1⟩ := by decide

example : undoChain smokeUndoClr 1 = [1] := by decide

example : undoChain smokeUndoClr 3 = [3, 1] := by decide

end Undo
