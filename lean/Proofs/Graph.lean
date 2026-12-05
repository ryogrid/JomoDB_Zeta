/-
  Graph — the graph layer for the P1 cycle theorem
  (PROOF-PLAN.md §6.4 item F-1, §6.1.6; TODO-PROOF.md S3.1).

  `Proofs/P1Statement.lean` represents a cycle of the
  serialization graph `G(E)` as a vertex list with
  wrap-around adjacency (`P1.adjWrapOk`, `P1.IsCycle`).
  This module builds the small hand-rolled graph layer the
  plan prescribes for Stage 3, over an arbitrary vertex
  type and an arbitrary `Bool` adjacency predicate:

  - `pathOk`: ordinary (non-wrapping) consecutive
    adjacency of a vertex list, with concatenation and
    decomposition lemmas (`pathOk_append`,
    `pathOk_append_left`, `pathOk_append_right`,
    `pathOk_adj_of_append_pair`);
  - `wrapOk`: wrap-around adjacency with an explicit
    first vertex — the same recursion as
    `P1.adjWrapOk.go`, proved equal to it
    (`wrapOk_eq_go`) — and its master characterisation on
    a list ending in a singleton (`wrapOk_append_singleton`);
  - `cycOk`: the cycle predicate (length ≥ 2 plus
    wrap-around adjacency), proved equal to
    `P1.adjWrapOk` (`cycOk_eq_adjWrapOk`), characterised
    by a head/middle/last decomposition
    (`cycOk_iff_exists`), invariant under rotation of the
    vertex list (`cycOk_rotate_append`), and with the
    predecessor/successor extraction the cycle theorem
    needs: at any vertex of a cycle there are an incoming
    and an outgoing edge, and the three vertices occur
    consecutively in the cycle, cyclically
    (`cycOk_neighbors_triple`);
  - least-element extraction (`exists_min`): a nonempty
    vertex list has a vertex whose weight is minimal —
    specialised at the end of the file to commit sequence
    numbers (`P1.IsCycle.least_csn`,
    `P1.IsCycle.least_csn_neighbors`), which is the first
    step of the §6.1.6 first-committer argument (F-1).

  Nothing here unfolds the edge predicates of
  `P1Statement`; the layer is adjacency-agnostic, and the
  P1 specialisations instantiate `adj := P1.edgeAny ls`.
-/

import Proofs.P1Statement

namespace Graph

open Model

variable {α : Type} {adj : α → α → Bool}

/-! ### Paths: consecutive adjacency without wrap-around -/

/-- Consecutive adjacency of a vertex list (no
wrap-around): every consecutive pair is an edge. The
empty list and singletons are (vacuously) paths. -/
def pathOk (adj : α → α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => adj x y && pathOk adj (y :: rest)

theorem pathOk_cons_cons (x y : α) (rest : List α) :
    pathOk adj (x :: y :: rest) = (adj x y && pathOk adj (y :: rest)) :=
  rfl

theorem bool_and_eq_true {a b : Bool} :
    (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp

theorem pathOk_cons_adj {x y : α} {rest : List α}
    (h : pathOk adj (x :: y :: rest) = true) : adj x y = true := by
  rw [pathOk_cons_cons] at h
  exact (bool_and_eq_true.mp h).1

theorem pathOk_cons_tail {x : α} {t : List α}
    (h : pathOk adj (x :: t) = true) : pathOk adj t = true := by
  cases t with
  | nil => rfl
  | cons y t' =>
    cases t' with
    | nil => rfl
    | cons z rest =>
      rw [pathOk_cons_cons] at h
      exact (bool_and_eq_true.mp h).2

/-- Decomposition, left part: a path's prefix is a path. -/
theorem pathOk_append_left : ∀ {l₁ l₂ : List α},
    pathOk adj (l₁ ++ l₂) = true → pathOk adj l₁ = true := by
  intro l₁
  induction l₁ with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro l₂ h
    cases xs with
    | nil => rfl
    | cons y rest =>
      have h' : pathOk adj ((y :: rest) ++ l₂) = true :=
        pathOk_cons_tail h
      have := ih h'
      rw [pathOk_cons_cons]
      exact bool_and_eq_true.mpr ⟨pathOk_cons_adj h, this⟩

/-- Decomposition, right part: a path's suffix is a path. -/
theorem pathOk_append_right : ∀ {l₁ l₂ : List α},
    pathOk adj (l₁ ++ l₂) = true → pathOk adj l₂ = true := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ h; exact h
  | cons x xs ih =>
    intro l₂ h
    exact ih (pathOk_cons_tail h)

/-- Decomposition, a named consecutive pair: if the pair
`x, y` occurs consecutively in a path (as a two-element
block), it is an edge. -/
theorem pathOk_adj_of_append_pair : ∀ {pre post : List α} {x y : α},
    pathOk adj (pre ++ [x, y] ++ post) = true → adj x y = true := by
  intro pre
  induction pre with
  | nil => intro post x y h; exact pathOk_cons_adj h
  | cons a pre' ih =>
    intro post x y h
    exact ih (pathOk_cons_tail h)

/-- Concatenation: two paths join into a path when the
junction — last vertex of the left part against first
vertex of the right part, whenever both parts are
nonempty in the decomposed sense — is an edge. The
junction hypothesis is stated decompositionally so the
caller never has to unfold list-head/last functions. -/
theorem pathOk_append : ∀ {l₁ l₂ : List α},
    pathOk adj l₁ = true → pathOk adj l₂ = true →
    (∀ a b, (∃ l₁', l₁ = l₁' ++ [a]) → (∃ l₂', l₂ = b :: l₂') →
      adj a b = true) →
    pathOk adj (l₁ ++ l₂) = true := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ _ h₂ _; exact h₂
  | cons x xs ih =>
    intro l₂ h₁ h₂ hj
    cases xs with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons b l₂' =>
        show pathOk adj (x :: b :: l₂') = true
        rw [pathOk_cons_cons]
        exact bool_and_eq_true.mpr
          ⟨hj x b ⟨[], rfl⟩ ⟨l₂', rfl⟩, h₂⟩
    | cons y rest =>
      have hxy : adj x y = true := pathOk_cons_adj h₁
      have htail : pathOk adj (y :: rest) = true :=
        pathOk_cons_tail h₁
      have hj' : ∀ a b, (∃ l', (y :: rest) = l' ++ [a]) →
          (∃ l₂', l₂ = b :: l₂') → adj a b = true := by
        intro a b ha hb
        apply hj a b _ hb
        obtain ⟨l', hl'⟩ := ha
        refine ⟨x :: l', ?_⟩
        show (x :: y :: rest) = x :: (l' ++ [a])
        rw [hl']
      have := ih htail h₂ hj'
      show pathOk adj (x :: y :: (rest ++ l₂)) = true
      rw [pathOk_cons_cons]
      exact bool_and_eq_true.mpr ⟨hxy, this⟩

/-! ### Wrap-around adjacency -/

/-- Wrap-around adjacency with an explicit first vertex:
consecutive adjacency plus the closing edge from the
last vertex back to `first`. This is the recursion of
`P1.adjWrapOk.go`, restated over an arbitrary vertex
type so its lemmas are adjacency-agnostic. -/
def wrapOk (adj : α → α → Bool) (first : α) : List α → Bool
  | [] => false
  | [x] => adj x first
  | x :: y :: rest => adj x y && wrapOk adj first (y :: rest)

theorem wrapOk_cons_cons (first x y : α) (rest : List α) :
    wrapOk adj first (x :: y :: rest) =
      (adj x y && wrapOk adj first (y :: rest)) :=
  rfl

/-- `wrapOk` is `P1.adjWrapOk.go` on transaction ids. -/
theorem wrapOk_eq_go (adj : TxId → TxId → Bool) (first : TxId) :
    ∀ l : List TxId, wrapOk adj first l = P1.adjWrapOk.go adj first l := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y rest =>
      rw [wrapOk_cons_cons]
      have hgo : P1.adjWrapOk.go adj first (x :: y :: rest) =
          (adj x y && P1.adjWrapOk.go adj first (y :: rest)) := rfl
      rw [hgo, ← ih]

/-! ### Cycles -/

/-- A cycle: a vertex list of length ≥ 2 with wrap-around
adjacency. On transaction ids this is exactly
`P1.adjWrapOk` (`cycOk_eq_adjWrapOk` below). -/
def cycOk (adj : α → α → Bool) (cyc : List α) : Bool :=
  match cyc with
  | [] => false
  | h :: _ => decide (2 ≤ cyc.length) && wrapOk adj h cyc

theorem cycOk_cons (h : α) (t : List α) :
    cycOk adj (h :: t) =
      (decide (2 ≤ (h :: t).length) && wrapOk adj h (h :: t)) :=
  rfl

/-- `cycOk` on transaction ids is `P1.adjWrapOk` — the
graph layer's cycle predicate matches the statement-level
representation of `P1Statement` exactly. -/
theorem cycOk_eq_adjWrapOk (adj : TxId → TxId → Bool) :
    ∀ cyc : List TxId, cycOk adj cyc = P1.adjWrapOk adj cyc := by
  intro cyc
  cases cyc with
  | nil => rfl
  | cons h t =>
    cases t with
    | nil => rfl
    | cons i t' =>
      cases t' with
      | nil =>
        rw [cycOk_cons]
        have hdec : decide (2 ≤ [h, i].length) = true := rfl
        rw [hdec, Bool.true_and, wrapOk_eq_go]
        rfl
      | cons j t'' =>
        rw [cycOk_cons]
        have hdec : decide (2 ≤ (h :: i :: j :: t'').length) = true := rfl
        rw [hdec, Bool.true_and, wrapOk_eq_go]
        rfl

/-- The master characterisation of `wrapOk` on a list
ending in a singleton: wrap-around adjacency of
`l ++ [x]` is ordinary path adjacency of the whole list
together with the closing edge `x → first`. -/
theorem wrapOk_append_singleton : ∀ (l : List α) (x first : α),
    wrapOk adj first (l ++ [x]) =
      (pathOk adj (l ++ [x]) && adj x first) := by
  intro l
  induction l with
  | nil => intro x first; rfl
  | cons a xs ih =>
    intro x first
    cases xs with
    | nil =>
      show wrapOk adj first [a, x] = (pathOk adj [a, x] && adj x first)
      have hpath : pathOk adj [a, x] = adj a x := by
        rw [pathOk_cons_cons]
        show (adj a x && true) = adj a x
        exact Bool.and_true _
      rw [hpath]
      rfl
    | cons b rest =>
      show wrapOk adj first (a :: b :: (rest ++ [x])) =
        (pathOk adj (a :: b :: (rest ++ [x])) && adj x first)
      rw [wrapOk_cons_cons, pathOk_cons_cons]
      have ih' : wrapOk adj first (b :: (rest ++ [x])) =
          (pathOk adj (b :: (rest ++ [x])) && adj x first) := ih x first
      rw [ih']
      exact (Bool.and_assoc _ _ _).symm

/-- Every nonempty list ends in a singleton. -/
theorem exists_append_last : ∀ (l : List α), l ≠ [] →
    ∃ l' x, l = l' ++ [x] := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a xs ih =>
    intro _
    cases xs with
    | nil => exact ⟨[], a, rfl⟩
    | cons b rest =>
      obtain ⟨l', x, hx⟩ := ih (by simp)
      have hfin : (a :: b :: rest) = (a :: l') ++ [x] := by
        rw [hx]
        rfl
      exact ⟨a :: l', x, hfin⟩

/-- The last element of a singleton-append decomposition
is unique. -/
theorem append_last_inj {l₁ l₂ : List α} {a b : α}
    (h : l₁ ++ [a] = l₂ ++ [b]) : a = b := by
  have hrev := congrArg List.reverse h
  rw [List.reverse_append, List.reverse_append,
    List.reverse_singleton, List.reverse_singleton,
    List.singleton_append, List.singleton_append] at hrev
  exact (List.cons.inj hrev).1

/-- Characterisation of a cycle by decomposition: a
cycle is a list `h :: mid ++ [last]` (head, middle, last)
that is a path and whose closing edge `last → h` holds. -/
theorem cycOk_iff_exists {cyc : List α} :
    cycOk adj cyc = true ↔
    ∃ h mid last, cyc = h :: mid ++ [last] ∧
      pathOk adj cyc = true ∧ adj last h = true := by
  constructor
  · intro hc
    cases cyc with
    | nil => exact Bool.noConfusion hc
    | cons h t =>
      rw [cycOk_cons] at hc
      obtain ⟨hlen, hwrap⟩ := bool_and_eq_true.mp hc
      cases t with
      | nil => exact Bool.noConfusion hlen
      | cons i t' =>
        obtain ⟨mid, last, hlast⟩ := exists_append_last (i :: t') (by simp)
        have hcyc : (h :: i :: t') = h :: mid ++ [last] := by
          rw [hlast]
          rfl
        rw [hcyc, wrapOk_append_singleton] at hwrap
        obtain ⟨hp, hw⟩ := bool_and_eq_true.mp hwrap
        refine ⟨h, mid, last, hcyc, ?_, hw⟩
        rwa [← hcyc] at hp
  · intro h
    obtain ⟨h0, mid, last, hcyc, hpath, hwrap⟩ := h
    have hform : cyc = (h0 :: mid) ++ [last] := by rw [hcyc]
    have hpath' : pathOk adj ((h0 :: mid) ++ [last]) = true :=
      hform ▸ hpath
    have hwrap' : wrapOk adj h0 ((h0 :: mid) ++ [last]) = true := by
      rw [wrapOk_append_singleton]
      exact bool_and_eq_true.mpr ⟨hpath', hwrap⟩
    rw [hcyc]
    show cycOk adj (h0 :: (mid ++ [last])) = true
    rw [cycOk_cons]
    have h2 : 2 ≤ (h0 :: (mid ++ [last])).length := by
      rw [List.length_cons, List.length_append, List.length_singleton]
      omega
    have hlen : decide (2 ≤ (h0 :: (mid ++ [last])).length) = true := by
      rw [decide_eq_true_eq]
      exact h2
    rw [hlen, Bool.true_and]
    exact hwrap'

/-! ### Membership splits and cyclic triples -/

/-- Splitting a list at a named member. -/
theorem mem_split {a : α} : ∀ {l : List α}, a ∈ l →
    ∃ s t, l = s ++ a :: t := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons x xs ih =>
    intro h
    rw [List.mem_cons] at h
    cases h with
    | inl hax =>
      subst hax
      exact ⟨[], xs, rfl⟩
    | inr hmem =>
      obtain ⟨s, t, ht⟩ := ih hmem
      refine ⟨x :: s, t, ?_⟩
      rw [ht]
      rfl

/-- Three vertices occurring consecutively in a list,
cyclically: contiguously in `cyc ++ cyc.take 2`. This is
`P1.InCycleTriple` over an arbitrary vertex type. -/
def CycTriple (cyc : List α) (a b c : α) : Prop :=
  ∃ pre post, cyc ++ cyc.take 2 = pre ++ [a, b, c] ++ post

/-- A contiguous three-block in the list is a cyclic
triple. -/
theorem cycTriple_of_decomp {a b c : α} {pre post : List α}
    (h : cyc = pre ++ [a, b, c] ++ post) : CycTriple cyc a b c := by
  obtain ⟨t2, ht2⟩ : ∃ t, cyc.take 2 = t := ⟨_, rfl⟩
  refine ⟨pre, post ++ t2, ?_⟩
  rw [ht2, h]
  exact List.append_assoc _ _ _

/-- A cyclic triple crossing the end of the list: `a` is
the last vertex and `b, c` are the first two. -/
theorem cycTriple_of_last_head {a b c : α} {mid : List α}
    (h : cyc = mid ++ [a]) (ht : cyc.take 2 = [b, c]) :
    CycTriple cyc a b c := by
  refine ⟨mid, [], ?_⟩
  rw [ht, h, List.append_assoc, List.append_nil]
  rfl

/-- A cyclic triple crossing the start of the list:
`a, b` are the last two vertices and `c` is the first. -/
theorem cycTriple_of_append_pair {a b c d : α} {pre : List α}
    (h : cyc = pre ++ [a, b]) (ht : cyc.take 2 = [c, d]) :
    CycTriple cyc a b c := by
  refine ⟨pre, [d], ?_⟩
  rw [ht, h, List.append_assoc, List.append_assoc]
  rfl

/-- Splitting `(pre' ++ [p]) ++ rest` at the pair
`p, Tc`: the pair block form used by the predecessor
extraction. -/
theorem append_pair_split {p Tc s : α} {pre' post' : List α} :
    (pre' ++ [p]) ++ Tc :: s :: post' =
      pre' ++ [p, Tc] ++ (s :: post') := by
  induction pre' with
  | nil => rfl
  | cons a pre' ih => exact congrArg (a :: ·) ih

/-- Predecessor/successor extraction at a cycle vertex:
at any vertex `Tc` of a cycle there are vertices `p, s`
of the cycle with edges `p → Tc` and `Tc → s`, and the
three occur consecutively in the cycle, cyclically. -/
theorem cycOk_neighbors_triple {cyc : List α}
    (hcyc : cycOk adj cyc = true) {Tc : α} (hTc : Tc ∈ cyc) :
    ∃ p s, p ∈ cyc ∧ s ∈ cyc ∧ adj p Tc = true ∧ adj Tc s = true ∧
      CycTriple cyc p Tc s := by
  obtain ⟨h0, mid, last, hdecomp, hpath, hwrap⟩ :=
    cycOk_iff_exists.mp hcyc
  obtain ⟨pre, post, hsplit⟩ := mem_split hTc
  have hlen2 : 2 ≤ cyc.length := by
    have h1 : cyc = h0 :: (mid ++ [last]) := hdecomp
    rw [h1]
    simp [List.length_append]
  cases post with
  | cons s post' =>
    have hsucc : adj Tc s = true := by
      apply pathOk_adj_of_append_pair (pre := pre) (post := post')
      have e : pre ++ Tc :: s :: post' = pre ++ [Tc, s] ++ post' :=
        (List.append_assoc pre [Tc, s] post').symm
      rw [← e, ← hsplit]
      exact hpath
    have hsmem : s ∈ cyc := by
      rw [hsplit]
      exact List.mem_append.mpr
        (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_self)))
    by_cases hpre : pre = []
    · -- `Tc` is the head; the predecessor is the last vertex.
      subst hpre
      have hh0 : h0 = Tc := by
        have h1 : cyc = h0 :: (mid ++ [last]) := hdecomp
        have h2 : cyc = Tc :: s :: post' := hsplit
        rw [h2] at h1
        exact (List.cons.inj h1).1.symm
      have hpedge : adj last Tc = true := hh0 ▸ hwrap
      have hlastmem : last ∈ cyc := by
        have h1 : cyc = h0 :: (mid ++ [last]) := hdecomp
        rw [h1]
        exact List.mem_cons_of_mem _
          (List.mem_append.mpr (Or.inr (by simp)))
      have htake : cyc.take 2 = [Tc, s] := by
        have h2 : cyc = Tc :: s :: post' := hsplit
        have h3 : (Tc :: s :: post').take 2 = [Tc, s] := rfl
        rw [← h3, h2]
      refine ⟨last, s, hlastmem, hsmem, hpedge, hsucc, ?_⟩
      exact cycTriple_of_last_head hdecomp htake
    · obtain ⟨pre', p, hpre⟩ := exists_append_last pre hpre
      have hsplit2 : cyc = pre' ++ [p, Tc] ++ (s :: post') := by
        rw [hsplit, hpre]
        exact append_pair_split
      have hpedge : adj p Tc = true := by
        apply pathOk_adj_of_append_pair (pre := pre') (post := s :: post')
        exact hsplit2 ▸ hpath
      have hpmem : p ∈ cyc := by
        rw [hsplit]
        apply List.mem_append.mpr
        exact Or.inl (by
          rw [hpre]
          exact List.mem_append.mpr (Or.inr (by simp)))
      have hsplit3 : cyc = pre' ++ [p, Tc, s] ++ post' := by
        rw [hsplit, hpre, List.append_assoc, List.append_assoc]
        rfl
      refine ⟨p, s, hpmem, hsmem, hpedge, hsucc, ?_⟩
      exact cycTriple_of_decomp hsplit3
  | nil =>
    by_cases hpre : pre = []
    · subst hpre
      rw [hsplit] at hlen2
      simp at hlen2
    · obtain ⟨pre', p, hpre⟩ := exists_append_last pre hpre
      have hsplit2 : cyc = pre' ++ [p, Tc] ++ ([] : List α) := by
        rw [hsplit, hpre, List.append_assoc, List.append_nil]
        rfl
      have hpedge : adj p Tc = true := by
        apply pathOk_adj_of_append_pair (pre := pre') (post := ([] : List α))
        exact hsplit2 ▸ hpath
      obtain ⟨a, b, rest, hhead⟩ :
          ∃ a b rest, cyc = a :: b :: rest := by
        cases cyc with
        | nil => simp at hlen2
        | cons a t =>
          cases t with
          | nil => simp at hlen2
          | cons b rest => exact ⟨a, b, rest, rfl⟩
      have hh0 : h0 = a := by
        have h1 : cyc = h0 :: (mid ++ [last]) := hdecomp
        rw [hhead] at h1
        exact (List.cons.inj h1).1.symm
      have hlast : last = Tc := by
        have e1 : cyc = (h0 :: mid) ++ [last] := hdecomp
        have e2 : cyc = (pre' ++ [p]) ++ [Tc] := by
          rw [hsplit, hpre]
        exact append_last_inj (e1.symm.trans e2)
      have hsucc : adj Tc a = true := by
        have hw := hwrap
        rw [hlast, hh0] at hw
        exact hw
      have htake : cyc.take 2 = [a, b] := by
        have h3 : (a :: b :: rest).take 2 = [a, b] := rfl
        rw [← h3, hhead]
      have hpmem : p ∈ cyc := by
        rw [hsplit]
        apply List.mem_append.mpr
        exact Or.inl (by
          rw [hpre]
          exact List.mem_append.mpr (Or.inr (by simp)))
      have hamem : a ∈ cyc := by
        rw [hhead]
        exact List.mem_cons_self
      refine ⟨p, a, hpmem, hamem, hpedge, hsucc, ?_⟩
      have hsplit3 : cyc = pre' ++ [p, Tc] := by
        rw [hsplit, hpre, List.append_assoc]
        rfl
      exact cycTriple_of_append_pair hsplit3 htake

/-- Corollary: every vertex of a cycle has an incoming
edge from a vertex of the cycle. -/
theorem cycOk_pred {cyc : List α} (hcyc : cycOk adj cyc = true)
    {Tc : α} (hTc : Tc ∈ cyc) :
    ∃ p ∈ cyc, adj p Tc = true := by
  obtain ⟨p, _, hp, _, hpedge, _, _⟩ := cycOk_neighbors_triple hcyc hTc
  exact ⟨p, hp, hpedge⟩

/-- Corollary: every vertex of a cycle has an outgoing
edge to a vertex of the cycle. -/
theorem cycOk_succ {cyc : List α} (hcyc : cycOk adj cyc = true)
    {Tc : α} (hTc : Tc ∈ cyc) :
    ∃ s ∈ cyc, adj Tc s = true := by
  obtain ⟨_, s, _, hs, _, hsucc, _⟩ := cycOk_neighbors_triple hcyc hTc
  exact ⟨s, hs, hsucc⟩

/-- Reassociation at a cons head over a last-singleton:
the one append reassociation that is not definitional
in the middle. -/
theorem append_cons_append_last {a : α} {l₁ l₂ : List α} {x : α} :
    (a :: l₁) ++ (l₂ ++ [x]) = (a :: (l₁ ++ l₂)) ++ [x] := by
  rw [← List.append_assoc]
  rfl

/-! ### Rotation -/

/-- Cycles are invariant under rotation of the vertex
list: `pre ++ post` is a cycle iff `post ++ pre` is. -/
theorem cycOk_rotate_append {pre post : List α}
    (h : cycOk adj (pre ++ post) = true) :
    cycOk adj (post ++ pre) = true := by
  cases pre with
  | nil => simpa using h
  | cons ph pre' =>
    cases post with
    | nil => simpa using h
    | cons qh post' =>
      obtain ⟨h0, mid, last, hdecomp, hpath, hwrap⟩ :=
        cycOk_iff_exists.mp h
      have hh0 : h0 = ph := by
        have h1 : (ph :: pre') ++ (qh :: post') =
            h0 :: (mid ++ [last]) := hdecomp
        exact (List.cons.inj h1).1.symm
      obtain ⟨pmid, plast, hpre⟩ :=
        exists_append_last (ph :: pre') (by simp)
      have hrot : (qh :: post') ++ (ph :: pre') =
          qh :: (post' ++ pmid) ++ [plast] := by
        rw [hpre]
        exact append_cons_append_last
      have hpath_post : pathOk adj (qh :: post') = true :=
        pathOk_append_right hpath
      have hpath_pre : pathOk adj (ph :: pre') = true :=
        pathOk_append_left hpath
      have hpath_rot : pathOk adj ((qh :: post') ++ (ph :: pre')) = true := by
        apply pathOk_append hpath_post hpath_pre
        intro a b ha hb
        obtain ⟨post'', hpost''⟩ := ha
        obtain ⟨pre'', hpre''⟩ := hb
        have e1 : (ph :: pre') ++ (qh :: post') =
            ((ph :: pre') ++ post'') ++ [a] := by
          rw [hpost'']
          exact (List.append_assoc _ _ _).symm
        have hal : a = last :=
          append_last_inj (e1.symm.trans hdecomp)
        have hb0 : b = h0 :=
          (List.cons.inj hpre'').1.symm.trans hh0.symm
        rw [hal, hb0]
        exact hwrap
      have hwrap_rot : adj plast qh = true := by
        apply pathOk_adj_of_append_pair (pre := pmid) (post := post')
        have e : (ph :: pre') ++ (qh :: post') =
            pmid ++ [plast, qh] ++ post' := by
          rw [hpre, List.append_assoc, List.append_assoc]
          rfl
        exact e ▸ hpath
      apply cycOk_iff_exists.mpr
      exact ⟨qh, post' ++ pmid, plast, hrot, hpath_rot, hwrap_rot⟩

/-- Rotation invariance for `P1.adjWrapOk` itself. -/
theorem adjWrapOk_rotate_append {adj : TxId → TxId → Bool}
    {pre post : List TxId}
    (h : P1.adjWrapOk adj (pre ++ post) = true) :
    P1.adjWrapOk adj (post ++ pre) = true := by
  have h' : cycOk adj (pre ++ post) = true := by
    rw [cycOk_eq_adjWrapOk]
    exact h
  have := cycOk_rotate_append h'
  rwa [cycOk_eq_adjWrapOk] at this

/-! ### Least elements (F-1) -/

/-- A nonempty list has a vertex of minimal weight:
the least-element extraction the cycle theorem's first
step needs. -/
theorem exists_min (w : α → Nat) : ∀ (l : List α), l ≠ [] →
    ∃ v ∈ l, ∀ u ∈ l, w v ≤ w u := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
    intro _
    cases xs with
    | nil =>
      refine ⟨x, List.mem_cons_self, ?_⟩
      intro u hu
      have hux : u = x := List.mem_singleton.mp hu
      rw [hux]
      exact Nat.le_refl _
    | cons y rest =>
      obtain ⟨m, hm, hmin⟩ := ih (by simp)
      cases Nat.le_total (w x) (w m) with
      | inl hle =>
        refine ⟨x, List.mem_cons_self, ?_⟩
        intro u hu
        rw [List.mem_cons] at hu
        cases hu with
        | inl h => subst h; exact Nat.le_refl _
        | inr h => exact Nat.le_trans hle (hmin u h)
      | inr hle =>
        refine ⟨m, List.mem_cons_of_mem _ hm, ?_⟩
        intro u hu
        rw [List.mem_cons] at hu
        cases hu with
        | inl h => rw [h]; exact hle
        | inr h => exact hmin u h

end Graph

/-! ### P1 specialisations: least-csn extraction -/

namespace P1

open Model Graph

/-- A nonempty vertex list has a vertex whose commit
sequence number is least among the list's vertices —
the F-1 extraction, at the facts of an execution. -/
theorem exists_least_csn (f : Facts) (cyc : List TxId) (hne : cyc ≠ []) :
    ∃ Tc ∈ cyc, ∀ v ∈ cyc, csnOf f Tc ≤ csnOf f v :=
  Graph.exists_min (csnOf f) cyc hne

/-- Every cycle of `G(E)` has a least-csn vertex (its
first committer). -/
theorem IsCycle.least_csn {ls : List Label} {cyc : List TxId}
    (h : IsCycle ls cyc) :
    ∃ Tc ∈ cyc, ∀ v ∈ cyc, csnOf (factsOf ls) Tc ≤ csnOf (factsOf ls) v := by
  apply exists_least_csn
  intro hnil
  have h2 := h.1
  rw [hnil] at h2
  exact absurd h2 (by decide)

/-- A cycle, split at its least-csn vertex. -/
theorem IsCycle.exists_split_least_csn {ls : List Label} {cyc : List TxId}
    (h : IsCycle ls cyc) :
    ∃ pre Tc post, cyc = pre ++ Tc :: post ∧
      ∀ v ∈ cyc, csnOf (factsOf ls) Tc ≤ csnOf (factsOf ls) v := by
  obtain ⟨Tc, hTc, hmin⟩ := h.least_csn
  obtain ⟨pre, post, hsplit⟩ := Graph.mem_split hTc
  exact ⟨pre, Tc, post, hsplit, hmin⟩

/-- **The first step of the §6.1.6 cycle argument.** A
cycle of `G(E)` has a least-csn vertex `Tc` (its first
committer); the edge into `Tc` comes from a vertex `p`
of the cycle, the edge out of `Tc` goes to a vertex `s`
of the cycle, and `p, Tc, s` occur consecutively in the
cycle, cyclically — an `InCycleTriple`. -/
theorem IsCycle.least_csn_neighbors {ls : List Label} {cyc : List TxId}
    (h : IsCycle ls cyc) :
    ∃ Tc p s, Tc ∈ cyc ∧
      (∀ v ∈ cyc, csnOf (factsOf ls) Tc ≤ csnOf (factsOf ls) v) ∧
      edgeAny ls p Tc = true ∧ edgeAny ls Tc s = true ∧
      InCycleTriple cyc p Tc s := by
  obtain ⟨Tc, hTc, hmin⟩ := h.least_csn
  have hcycOk : Graph.cycOk (edgeAny ls) cyc = true := by
    rw [Graph.cycOk_eq_adjWrapOk]
    exact h.2.2
  obtain ⟨p, s, hp, hs, hpin, hsout, htriple⟩ :=
    Graph.cycOk_neighbors_triple hcycOk hTc
  exact ⟨Tc, p, s, hTc, hmin, hpin, hsout, htriple⟩

/-! ### Smoke checks -/

example : Graph.pathOk (fun a b : Nat => decide (a < b)) [1, 2, 3] = true :=
  rfl

example : Graph.cycOk (fun _ _ : Nat => true) [1, 2] = true := rfl

/-- The write-skew cycle of `P1Statement`: its least-csn
vertex exists (and the extraction computes). -/
example : ∃ Tc ∈ [1, 2], ∀ v ∈ [1, 2],
    csnOf (factsOf skewLs) Tc ≤ csnOf (factsOf skewLs) v :=
  IsCycle.least_csn ⟨by decide, by decide, by decide⟩

end P1
