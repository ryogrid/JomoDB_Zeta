/-
  EdgeFacts — the edge / commit-order facts of plan §6.1.5
  (TODO-PROOF.md S3.2), for the FCW-guarded model.

  For every execution (label list) `ls`, with `f = factsOf ls`
  the replay facts of `Proofs/P1Statement.lean`:

  - **(W)** `edgeWR ls a b = true` implies `csnOf f a ≤ snapOf f b`:
    a reader's snapshot covers the csn of every committed
    creator whose version it observed.
  - **(WW)** `edgeWW ls a b = true` implies `csnOf f a < csnOf f b`:
    version order per key agrees with creators' commit order,
    including the deleter-mark arm.
  - **(FCW)** `edgeWW ls a b = true` implies `csnOf f a ≤ snapOf f b`:
    the superseding transaction's guarded `applyWrite` passed
    the FCW test over the predecessor's head version, and the
    guard is exactly the negation of `csnOf f a > snapOf f b`.
    Equivalently, **no interposition edge exists** in any model
    execution (`no_interposition`).
  - **(RW)** `edgeRW ls a b = true` implies
    `snapOf f a < csnOf f b`: the creator of the next committed
    version after the one `a` observed committed after `a`'s
    snapshot was taken. The proof discharges the observation
    cases of §3.3 explicitly: visible anchor (next-version arm
    and deleter arm, the latter gated on `anchorVisible` by the
    S0.4 amendment), tombstone-absent anchor (the deleter arm
    does not fire there; the next-version arm is the visible
    argument at the deleted head), never-visible anchor and
    scan predicate antidependency (both definitional in
    `firstAfterCsnIn`, which selects only creators with
    `csn > snap`), and the staged-overlay case (a read of a
    key the reader had staged records no read event and no
    scan content key, by `stepFacts` — so it generates no rw
    edge at all and there is nothing to discharge).

  ## Method

  The facts are proved about the replay by a single invariant
  induction. `traceFrom` re-runs `runFrom` and `P1.traceFacts`
  in lockstep; `TraceInv` — well-formedness, the lock
  invariant, a mirror between the replay's id chains and the
  state's version chains, coherence between the recorded
  commits/snapshots and the state's status table, and the
  earlier-creator fact `Dd` — is preserved by every step.
  Each edge is then destructured to the step that recorded it
  (an origin lemma: creations originate at `applyWrite` steps,
  read/scan events at `get`/`scan` steps, marks at delete
  `applyWrite` steps), the §3.2/FCW analysis is done at that
  step's pre-state against `TraceInv`, and the resulting
  csn/snapshot facts are transported to the end of the
  execution along the suffix (commit entries and snapshots
  persist; a transaction whose status is not `.active` and
  which is burned never commits again).

  The theorems are stated for an arbitrary label list `ls`:
  `factsOf` of a non-execution is the facts of its longest
  enabled prefix, which is an execution, so no execution
  hypothesis is needed (`factsOf_prefix`).
-/

import Proofs.P1Statement
import Proofs.Visibility
import Proofs.Publication

namespace EdgeFacts

open Model

/-! ### Small bridges over the facts record -/

/-- `csnOf` read through an `alookup` hit. -/
theorem csnOf_eq_of_alookup {f : P1.Facts} {T : TxId} {c : Nat}
    (h : alookup f.commits T = some c) : P1.csnOf f T = c := by
  simp [P1.csnOf, h]

/-- `snapOf` read through an `alookup` hit. -/
theorem snapOf_eq_of_alookup {f : P1.Facts} {T : TxId} {n : Nat}
    (h : alookup f.snaps T = some n) : P1.snapOf f T = n := by
  simp [P1.snapOf, h]

/-- Membership in the committed-vertex list is a commits
entry. -/
theorem mem_committedList {f : P1.Facts} {T : TxId} :
    T ∈ P1.committedList f ↔ ∃ c, (T, c) ∈ f.commits := by
  constructor
  · intro h
    rw [P1.committedList, List.mem_map] at h
    obtain ⟨p, hp, hfst⟩ := h
    obtain ⟨T', c⟩ := p
    have hT : T' = T := hfst
    subst hT
    exact ⟨c, hp⟩
  · rintro ⟨c, hc⟩
    rw [P1.committedList, List.mem_map]
    exact ⟨(T, c), hc, rfl⟩

/-- With nodup keys, no commits entry is exactly
non-membership in the vertex list. -/
theorem alookup_commits_eq_none_iff {f : P1.Facts}
    (hnd : (akeys f.commits).Nodup) {T : TxId} :
    alookup f.commits T = none ↔ T ∉ P1.committedList f := by
  constructor
  · intro h hmem
    rw [mem_committedList] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [alookup_of_mem hnd hc] at h
    cases h
  · intro h
    cases hlk : alookup f.commits T with
    | some c =>
      exfalso
      exact h (mem_committedList.mpr ⟨c, mem_of_alookup hlk⟩)
    | none => rfl

/-- `isVertex` unfolds to vertex-list membership. -/
theorem isVertex_iff {f : P1.Facts} {T : TxId} :
    P1.isVertex f T = true ↔ T ∈ P1.committedList f := by
  simp [P1.isVertex]

/-! ### Position in a list -/

/-- `x` occurs strictly before `y` in `l`. -/
def BeforeIn {α : Type} (x y : α) (l : List α) : Prop :=
  ∃ pre mid post, l = pre ++ x :: mid ++ y :: post

theorem beforeIn_of_decomp {α : Type} {x y : α} {l : List α}
    (pre mid post : List α) (h : l = pre ++ x :: mid ++ y :: post) :
    BeforeIn x y l := ⟨pre, mid, post, h⟩

theorem mem_of_beforeIn_left {α : Type} {x y : α} {l : List α}
    (h : BeforeIn x y l) : x ∈ l := by
  obtain ⟨pre, mid, post, rfl⟩ := h
  simp

theorem mem_of_beforeIn_right {α : Type} {x y : α} {l : List α}
    (h : BeforeIn x y l) : y ∈ l := by
  obtain ⟨pre, mid, post, rfl⟩ := h
  simp

/-- Splitting a list at a member (first-occurrence form not
needed; any split will do). -/
theorem mem_split' {α : Type} {a : α} {l : List α} (h : a ∈ l) :
    ∃ s t, l = s ++ a :: t := by
  induction l with
  | nil => cases h
  | cons x rest ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨[], rest, rfl⟩
    · obtain ⟨s, t, hs⟩ := ih h
      exact ⟨x :: s, t, by simp [hs]⟩

/-- The head of a list is before every member of its tail. -/
theorem beforeIn_cons_head {α : Type} {x y : α} {rest : List α}
    (hy : y ∈ rest) : BeforeIn x y (x :: rest) := by
  obtain ⟨s, t, hs⟩ := mem_split' hy
  exact ⟨[], s, t, by simp [hs]⟩

/-- No element of an ascending list sits strictly between
two *adjacent* elements of it. -/
def AscPairs {α : Type} (proj : α → Nat) (l : List α) : Prop :=
  ∀ x y, BeforeIn x y l → proj x < proj y

theorem asc_no_between {α : Type} {proj : α → Nat} {l : List α}
    {x y z : α} (hasc : AscPairs proj l)
    {pre post : List α} (hxy : l = pre ++ x :: y :: post)
    (hz : z ∈ l) (h1 : proj x < proj z) (h2 : proj z < proj y) :
    False := by
  have hz' : z ∈ pre ∨ z = x ∨ z = y ∨ z ∈ post := by
    rw [hxy] at hz
    rcases List.mem_append.mp hz with hpre | hrest
    · exact Or.inl hpre
    · rcases List.mem_cons.mp hrest with rfl | hrest
      · exact Or.inr (Or.inl rfl)
      · rcases List.mem_cons.mp hrest with rfl | hpost
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr hpost))
  rcases hz' with hzpre | rfl | rfl | hzpost
  · obtain ⟨s, t, hs⟩ := mem_split' hzpre
    have hzx : BeforeIn z x l := by
      refine ⟨s, t, y :: post, ?_⟩
      simp [hxy, hs, List.append_assoc]
    have := hasc z x hzx
    omega
  · omega
  · omega
  · obtain ⟨s, t, hs⟩ := mem_split' hzpost
    have hyz : BeforeIn y z l := by
      refine ⟨pre ++ [x], s, t, ?_⟩
      simp [hxy, hs, List.append_assoc]
    have := hasc y z hyz
    omega

/-! ### `creOf` / `keyOfId` over the creations list -/

/-- `creOf`'s search finds the unique entry for an id. -/
theorem creOf_go_of_mem {l : List (Nat × Key × TxId)}
    (hnd : (l.map Prod.fst).Nodup) {id : Nat} {k : Key} {c : TxId}
    (h : (id, k, c) ∈ l) : P1.creOf.go id l = c := by
  induction l with
  | nil => cases h
  | cons e rest ih =>
    obtain ⟨i, kk, cc⟩ := e
    have hnd' : (rest.map Prod.fst).Nodup ∧ i ∉ rest.map Prod.fst := by
      have h2 := hnd
      simp only [List.map_cons, List.nodup_cons] at h2
      exact ⟨h2.2, h2.1⟩
    rcases List.mem_cons.mp h with h | h
    · have hid : id = i := (Prod.mk.inj h).1
      have hcc : c = cc := (Prod.mk.inj (Prod.mk.inj h).2).2
      subst hid; subst hcc
      simp [P1.creOf.go]
    · have hid : i ≠ id := by
        intro hh
        have hmem : id ∈ rest.map Prod.fst :=
          List.mem_map.mpr ⟨(id, k, c), h, rfl⟩
        rw [← hh] at hmem
        exact hnd'.2 hmem
      have : P1.creOf.go id ((i, kk, cc) :: rest) = P1.creOf.go id rest := by
        simp [P1.creOf.go, hid]
      rw [this]
      exact ih hnd'.1 h

/-- `creOf` of a recorded creation event. -/
theorem creOf_eq_of_mem {f : P1.Facts}
    (hnd : (f.creations.map Prod.fst).Nodup) {id : Nat} {k : Key}
    {c : TxId} (h : (id, k, c) ∈ f.creations) : P1.creOf f id = c := by
  have : P1.creOf f id = P1.creOf.go id f.creations := rfl
  rw [this]
  exact creOf_go_of_mem hnd h

/-- Appending a fresh creation does not change `creOf` of an
older recorded id. -/
theorem creOf_go_append_of_mem {l : List (Nat × Key × TxId)}
    {id : Nat} (h : ∃ k c, (id, k, c) ∈ l) (e : Nat × Key × TxId) :
    P1.creOf.go id (l ++ [e]) = P1.creOf.go id l := by
  induction l with
  | nil =>
    obtain ⟨k, c, h⟩ := h
    cases h
  | cons e' rest ih =>
    obtain ⟨i, kk, cc⟩ := e'
    by_cases hid : i = id
    · subst hid
      simp [P1.creOf.go]
    · have hrest : ∃ k c, (id, k, c) ∈ rest := by
        obtain ⟨k, c, h⟩ := h
        rcases List.mem_cons.mp h with h | h
        · exfalso
          exact hid (Prod.mk.inj h).1.symm
        · exact ⟨k, c, h⟩
      have h1 : P1.creOf.go id ((i, kk, cc) :: (rest ++ [e]))
          = P1.creOf.go id (rest ++ [e]) := by
        simp [P1.creOf.go, hid]
      have h2 : P1.creOf.go id ((i, kk, cc) :: rest)
          = P1.creOf.go id rest := by
        simp [P1.creOf.go, hid]
      rw [List.cons_append, h1, h2]
      exact ih hrest

/-- `creOf` after appending the creation of a fresh id. -/
theorem creOf_go_append_new {l : List (Nat × Key × TxId)}
    {id : Nat} {k : Key} {c : TxId}
    (h : ∀ e ∈ l, e.1 ≠ id) :
    P1.creOf.go id (l ++ [(id, k, c)]) = c := by
  induction l with
  | nil => simp [P1.creOf.go]
  | cons e rest ih =>
    obtain ⟨i, kk, cc⟩ := e
    have hid : i ≠ id := h _ List.mem_cons_self
    have hrest : ∀ e ∈ rest, e.1 ≠ id :=
      fun e he => h e (List.mem_cons_of_mem _ he)
    have h1 : P1.creOf.go id ((i, kk, cc) :: (rest ++ [(id, k, c)]))
        = P1.creOf.go id (rest ++ [(id, k, c)]) := by
      simp [P1.creOf.go, hid]
    rw [List.cons_append, h1]
    exact ih hrest

/-- `keyOfId`'s search finds the unique entry for an id. -/
theorem keyOfId_go_of_mem {l : List (Nat × Key × TxId)}
    (hnd : (l.map Prod.fst).Nodup) {id : Nat} {k : Key} {c : TxId}
    (h : (id, k, c) ∈ l) : P1.keyOfId.go id l = some k := by
  induction l with
  | nil => cases h
  | cons e rest ih =>
    obtain ⟨i, kk, cc⟩ := e
    have hnd' : (rest.map Prod.fst).Nodup ∧ i ∉ rest.map Prod.fst := by
      have h2 := hnd
      simp only [List.map_cons, List.nodup_cons] at h2
      exact ⟨h2.2, h2.1⟩
    rcases List.mem_cons.mp h with h | h
    · have hid : id = i := (Prod.mk.inj h).1
      have hkk : k = kk := (Prod.mk.inj (Prod.mk.inj h).2).1
      subst hid; subst hkk
      simp [P1.keyOfId.go]
    · have hid : i ≠ id := by
        intro hh
        have hmem : id ∈ rest.map Prod.fst :=
          List.mem_map.mpr ⟨(id, k, c), h, rfl⟩
        rw [← hh] at hmem
        exact hnd'.2 hmem
      have : P1.keyOfId.go id ((i, kk, cc) :: rest)
          = P1.keyOfId.go id rest := by
        simp [P1.keyOfId.go, hid]
      rw [this]
      exact ih hnd'.1 h

/-- `keyOfId` of a recorded creation event. -/
theorem keyOfId_eq_of_mem {f : P1.Facts}
    (hnd : (f.creations.map Prod.fst).Nodup) {id : Nat} {k : Key}
    {c : TxId} (h : (id, k, c) ∈ f.creations) :
    P1.keyOfId f id = some k := by
  have : P1.keyOfId f id = P1.keyOfId.go id f.creations := rfl
  rw [this]
  exact keyOfId_go_of_mem hnd h

/-! ### `walkChain` stop analysis -/

/-- The full stop analysis of `P1.walkChain`: the chain splits
at the stopping id; every skipped id is a non-self-deleter
whose creator is invisible at the snapshot; the stop is
either the self-deleter stop (invisible) or a visible stop,
whose visibility bit is exactly "no deleter, or the deleter
does not apply". -/
theorem walkChain_stop {status : List (TxId × TxStatus)}
    {snap : Nat} {self : TxId} {f : P1.Facts} {ids : List Nat}
    {id : Nat} {vis : Bool}
    (h : P1.walkChain status snap self f ids = some (id, vis)) :
    ∃ pre post, ids = pre ++ id :: post ∧
      (∀ id₀ ∈ pre, (P1.delOf f id₀ = 0 ∨ P1.delOf f id₀ ≠ self) ∧
        Model.creatorVisible status snap self (P1.creOf f id₀)
          = false) ∧
      ((P1.delOf f id ≠ 0 ∧ P1.delOf f id = self ∧ vis = false) ∨
       ((P1.delOf f id = 0 ∨ P1.delOf f id ≠ self) ∧
        Model.creatorVisible status snap self (P1.creOf f id)
          = true ∧
        (vis = true → P1.delOf f id = 0 ∨
          Model.deleterApplies status snap (P1.delOf f id)
            = false) ∧
        (vis = false → P1.delOf f id ≠ 0 ∧
          Model.deleterApplies status snap (P1.delOf f id)
            = true))) := by
  induction ids generalizing id vis with
  | nil => cases h
  | cons x rest ih =>
    by_cases hself : P1.delOf f x ≠ 0 ∧ P1.delOf f x = self
    · have hcond : (P1.delOf f x != 0 && P1.delOf f x == self)
          = true := by
        have h1' : self ≠ 0 := hself.2 ▸ hself.1
        simp [h1', hself.2]
      have hstep : P1.walkChain status snap self f (x :: rest)
          = some (x, false) := by
        simp [P1.walkChain, hcond]
      rw [hstep] at h
      have hix : id = x := (Prod.mk.inj (Option.some.inj h)).1.symm
      have hvv : vis = false := (Prod.mk.inj (Option.some.inj h)).2.symm
      subst hix; subst hvv
      exact ⟨[], rest, rfl, fun id₀ hid₀ => absurd hid₀ (by simp),
        Or.inl ⟨hself.1, hself.2, rfl⟩⟩
    · by_cases hvis : Model.creatorVisible status snap self
          (P1.creOf f x) = true
      · have hcond : (P1.delOf f x != 0 && P1.delOf f x == self)
            = false := by
          cases hc : (P1.delOf f x != 0 && P1.delOf f x == self) with
          | true =>
            exfalso
            apply hself
            simp at hc
            obtain ⟨h1, h2⟩ := hc
            exact ⟨by simpa using h1, by simpa using h2⟩
          | false => rfl
        by_cases hd0 : P1.delOf f x = 0
        · have hstep : P1.walkChain status snap self f (x :: rest)
              = some (x, true) := by
            simp [P1.walkChain, hcond, hvis, hd0]
          rw [hstep] at h
          have hix : id = x := (Prod.mk.inj (Option.some.inj h)).1.symm
          have hvv : vis = true := (Prod.mk.inj (Option.some.inj h)).2.symm
          subst hix; subst hvv
          exact ⟨[], rest, rfl, fun id₀ hid₀ => absurd hid₀ (by simp),
            Or.inr ⟨Or.inl hd0, hvis, fun _ => Or.inl hd0,
              fun hv => by simp at hv⟩⟩
        · by_cases happ : Model.deleterApplies status snap
              (P1.delOf f x) = true
          · have hstep : P1.walkChain status snap self f (x :: rest)
                = some (x, false) := by
              simp [P1.walkChain, hcond, hvis, hd0, happ]
            rw [hstep] at h
            have hix : id = x := (Prod.mk.inj (Option.some.inj h)).1.symm
            have hvv : vis = false := (Prod.mk.inj (Option.some.inj h)).2.symm
            subst hix; subst hvv
            exact ⟨[], rest, rfl, fun id₀ hid₀ => absurd hid₀ (by simp),
              Or.inr ⟨Or.inr (fun hh => hself ⟨hd0, hh⟩), hvis,
                fun hv => by simp at hv, fun _ => ⟨hd0, happ⟩⟩⟩
          · have happ' : Model.deleterApplies status snap
                (P1.delOf f x) = false := by
              cases hh : Model.deleterApplies status snap
                  (P1.delOf f x) with
              | true => exact absurd hh happ
              | false => rfl
            have hstep : P1.walkChain status snap self f (x :: rest)
                = some (x, true) := by
              simp [P1.walkChain, hcond, hvis, hd0, happ']
            rw [hstep] at h
            have hix : id = x := (Prod.mk.inj (Option.some.inj h)).1.symm
            have hvv : vis = true := (Prod.mk.inj (Option.some.inj h)).2.symm
            subst hix; subst hvv
            exact ⟨[], rest, rfl, fun id₀ hid₀ => absurd hid₀ (by simp),
              Or.inr ⟨Or.inr (fun hh => hself ⟨hd0, hh⟩), hvis,
                fun _ => Or.inr happ', fun hv => by simp at hv⟩⟩
      · have hvis' : Model.creatorVisible status snap self
            (P1.creOf f x) = false := by
          cases hh : Model.creatorVisible status snap self
              (P1.creOf f x) with
          | true => exact absurd hh hvis
          | false => rfl
        have hcond : (P1.delOf f x != 0 && P1.delOf f x == self)
            = false := by
          cases hc : (P1.delOf f x != 0 && P1.delOf f x == self) with
          | true =>
            exfalso
            apply hself
            simp at hc
            obtain ⟨h1, h2⟩ := hc
            exact ⟨by simpa using h1, by simpa using h2⟩
          | false => rfl
        have hstep : P1.walkChain status snap self f (x :: rest)
            = P1.walkChain status snap self f rest := by
          simp [P1.walkChain, hcond, hvis']
        rw [hstep] at h
        obtain ⟨pre, post, hdecomp, hskip, hstop⟩ := ih h
        refine ⟨x :: pre, post, ?_, ?_, hstop⟩
        · simp [hdecomp]
        · intro id₀ hid₀
          rcases List.mem_cons.mp hid₀ with hcase | hid₀
          · rw [hcase]
            exact ⟨by
              by_cases hd : P1.delOf f x = 0
              · exact Or.inl hd
              · exact Or.inr (fun hh => hself ⟨hd, hh⟩), hvis'⟩
          · exact hskip id₀ hid₀

/-- A visibly-observed anchor: its creator is visible at the
snapshot. -/
theorem walkChain_visible_creator {status : List (TxId × TxStatus)}
    {snap : Nat} {self : TxId} {f : P1.Facts} {ids : List Nat}
    {id : Nat}
    (h : P1.walkChain status snap self f ids = some (id, true)) :
    Model.creatorVisible status snap self (P1.creOf f id) = true
    ∧ id ∈ ids := by
  obtain ⟨pre, post, hdecomp, _hskip, hstop⟩ := walkChain_stop h
  rcases hstop with ⟨-, -, hv⟩ | ⟨-, hvis, -, -⟩
  · cases hv
  · exact ⟨hvis, by rw [hdecomp]; simp⟩

/-- A visibly-observed anchor with a deleter: the deleter
does not apply at the snapshot. -/
theorem walkChain_visible_deleter {status : List (TxId × TxStatus)}
    {snap : Nat} {self : TxId} {f : P1.Facts} {ids : List Nat}
    {id : Nat}
    (h : P1.walkChain status snap self f ids = some (id, true))
    (hd : P1.delOf f id ≠ 0) :
    Model.deleterApplies status snap (P1.delOf f id) = false := by
  obtain ⟨_pre, _post, _hd, _hskip, hstop⟩ := walkChain_stop h
  rcases hstop with ⟨-, -, hv⟩ | ⟨-, -, hvis, -⟩
  · cases hv
  · rcases hvis rfl with h0 | happ
    · exact absurd h0 hd
    · exact happ

/-- In a nodup list, whatever is before the displayed
element lies in the displayed prefix. -/
theorem beforeIn_mem_prefix {α : Type} {x y : α} :
    ∀ {l pre post : List α}, l.Nodup → l = pre ++ x :: post →
      BeforeIn y x l → y ∈ pre := by
  intro l pre
  induction pre generalizing l with
  | nil =>
    intro post hnd h hb
    obtain ⟨p, m, q, hdecomp⟩ := hb
    have hndx : x ∉ post := by
      have hl : l = x :: post := h
      rw [hl] at hnd
      exact (List.nodup_cons.mp hnd).1
    exfalso
    apply hndx
    have h2 : p ++ y :: m ++ x :: q = [] ++ x :: post := by
      rw [← hdecomp, h]
    cases p with
    | nil =>
      simp only [List.nil_append] at h2
      have hyx : y = x := (List.cons.inj h2).1
      have htail : m ++ x :: q = post := (List.cons.inj h2).2
      rw [← htail]
      simp
    | cons z p' =>
      simp only [List.cons_append, List.nil_append] at h2
      have hzx : z = x := (List.cons.inj h2).1
      have htail : p' ++ y :: m ++ x :: q = post :=
        (List.cons.inj h2).2
      rw [← htail, ← hzx]
      simp
  | cons z pre' ih =>
    intro post hnd h hb
    obtain ⟨p, m, q, hdecomp⟩ := hb
    have h2 : p ++ y :: m ++ x :: q = (z :: pre') ++ x :: post := by
      rw [← hdecomp, h]
    cases p with
    | nil =>
      simp only [List.nil_append, List.cons_append] at h2
      have hyz : y = z := (List.cons.inj h2).1
      rw [hyz]
      exact List.mem_cons_self
    | cons w p' =>
      simp only [List.cons_append] at h2
      have hwz : w = z := (List.cons.inj h2).1
      have htail : p' ++ y :: m ++ x :: q = pre' ++ x :: post :=
        (List.cons.inj h2).2
      have hnd' : (pre' ++ x :: post).Nodup := by
        have hl : l = z :: (pre' ++ x :: post) := h
        rw [hl] at hnd
        exact (List.nodup_cons.mp hnd).2
      have hmem : y ∈ pre' :=
        ih hnd' rfl ⟨p', m, q, htail.symm⟩
      exact List.mem_cons_of_mem _ hmem

/-- Every id strictly before the stopping id in the chain
has an invisible creator at the snapshot. -/
theorem walkChain_skipped_invisible
    {status : List (TxId × TxStatus)} {snap : Nat} {self : TxId}
    {f : P1.Facts} {ids : List Nat} {id : Nat} {vis : Bool}
    (hnd : ids.Nodup)
    (h : P1.walkChain status snap self f ids = some (id, vis))
    {id₀ : Nat} (hbefore : BeforeIn id₀ id ids) :
    Model.creatorVisible status snap self (P1.creOf f id₀)
      = false := by
  obtain ⟨pre, post, hdecomp, hskip, _hstop⟩ := walkChain_stop h
  have hmem : id₀ ∈ pre :=
    beforeIn_mem_prefix hnd hdecomp hbefore
  exact (hskip id₀ hmem).2

/-! ### Edge destructors -/

/-- An adjacent-pair hit splits the list at the pair. -/
theorem anyAdjPair_some {p : TxId → TxId → Bool}
    {l : List (Nat × TxId)} (h : P1.anyAdjPair p l = true) :
    ∃ pre x y post, l = pre ++ x :: y :: post ∧ p x.2 y.2 = true := by
  induction l using P1.anyAdjPair.induct with
  | case1 => cases h
  | case2 e => cases h
  | case3 e1 e2 rest ih =>
    have hstep : P1.anyAdjPair p (e1 :: e2 :: rest)
        = (p e1.2 e2.2 || P1.anyAdjPair p (e2 :: rest)) := rfl
    rw [hstep] at h
    have h' : p e1.2 e2.2 = true ∨ P1.anyAdjPair p (e2 :: rest)
        = true := by
      cases h1 : p e1.2 e2.2 <;>
        cases h2 : P1.anyAdjPair p (e2 :: rest) <;> simp_all
    rcases h' with hp | hp
    · exact ⟨[], e1, e2, rest, rfl, hp⟩
    · obtain ⟨pre, x, y, post, hdecomp, hpp⟩ := ih hp
      exact ⟨e1 :: pre, x, y, post, by simp [hdecomp], hpp⟩

/-- A `firstCommittedIn` hit splits the list at the first
entry whose creator is a vertex. -/
theorem firstCommittedIn_some {f : P1.Facts}
    {l : List (Nat × TxId)} {b : TxId}
    (h : P1.firstCommittedIn f l = some b) :
    ∃ pre e post, l = pre ++ e :: post ∧ e.2 = b ∧
      b ∈ P1.committedList f ∧
      ∀ e' ∈ pre, e'.2 ∉ P1.committedList f := by
  induction l with
  | nil => cases h
  | cons e rest ih =>
    obtain ⟨i, c⟩ := e
    by_cases hc : c ∈ P1.committedList f
    · have hstep : P1.firstCommittedIn f ((i, c) :: rest)
          = some c := by
        simp [P1.firstCommittedIn, hc]
      rw [hstep] at h
      have hbc : c = b := Option.some.inj h
      exact ⟨[], (i, c), rest, rfl, hbc, hbc ▸ hc, fun e' he' => by
        cases he'⟩
    · have hstep : P1.firstCommittedIn f ((i, c) :: rest)
          = P1.firstCommittedIn f rest := by
        simp [P1.firstCommittedIn, hc]
      rw [hstep] at h
      obtain ⟨pre, e, post, hdecomp, heb, hb, hpre⟩ := ih h
      refine ⟨(i, c) :: pre, e, post, ?_, heb, hb, ?_⟩
      · simp [hdecomp]
      · intro e' he'
        rcases List.mem_cons.mp he' with hcase | he'
        · have : e'.2 = c := by rw [hcase]
          rw [this]
          exact hc
        · exact hpre e' he'

/-- A `nextAfterIn` hit: after the target entry, the first
committed entry is `b`'s. -/
theorem nextAfterIn_some {f : P1.Facts} {target : Nat}
    {l : List (Nat × TxId)} {b : TxId}
    (h : P1.nextAfterIn f target l = some b) :
    ∃ pre a₀ mid e post,
      l = pre ++ (target, a₀) :: mid ++ e :: post ∧ e.2 = b ∧
      b ∈ P1.committedList f ∧
      ∀ e' ∈ mid, e'.2 ∉ P1.committedList f := by
  induction l with
  | nil => cases h
  | cons e rest ih =>
    obtain ⟨i, c⟩ := e
    by_cases hi : i = target
    · have hstep : P1.nextAfterIn f target ((i, c) :: rest)
          = P1.firstCommittedIn f rest := by
        simp [P1.nextAfterIn, hi]
      rw [hstep] at h
      obtain ⟨pre, e, post, hdecomp, heb, hb, hpre⟩ :=
        firstCommittedIn_some h
      exact ⟨[], c, pre, e, post, by simp [hdecomp, hi], heb, hb,
        hpre⟩
    · have hstep : P1.nextAfterIn f target ((i, c) :: rest)
          = P1.nextAfterIn f target rest := by
        simp [P1.nextAfterIn, hi]
      rw [hstep] at h
      obtain ⟨pre, a₀, mid, e, post, hdecomp, heb, hb, hmid⟩ := ih h
      refine ⟨(i, c) :: pre, a₀, mid, e, post, ?_, heb, hb, hmid⟩
      simp [hdecomp]

/-- A `firstAfterCsnIn` hit is a committed creator whose csn
exceeds the bound — this is the definitional core of the
never-visible and scan arms of the rw edge. -/
theorem firstAfterCsnIn_some {f : P1.Facts} {snap : Nat}
    {l : List (Nat × TxId)} {b : TxId}
    (h : P1.firstAfterCsnIn f snap l = some b) :
    ∃ e ∈ l, e.2 = b ∧ b ∈ P1.committedList f ∧
      P1.csnOf f b > snap := by
  induction l with
  | nil => cases h
  | cons e rest ih =>
    obtain ⟨i, c⟩ := e
    by_cases hc : c ∈ P1.committedList f ∧ P1.csnOf f c > snap
    · have hstep : P1.firstAfterCsnIn f snap ((i, c) :: rest)
          = some c := by
        simp [P1.firstAfterCsnIn, hc.1, hc.2]
      rw [hstep] at h
      have hbc : c = b := Option.some.inj h
      exact ⟨(i, c), List.mem_cons_self, hbc, hbc ▸ hc.1,
        hbc ▸ hc.2⟩
    · have hstep : P1.firstAfterCsnIn f snap ((i, c) :: rest)
          = P1.firstAfterCsnIn f snap rest := by
        by_cases h1 : c ∈ P1.committedList f
        · have h2 : ¬ P1.csnOf f c > snap := fun hh => hc ⟨h1, hh⟩
          simp [P1.firstAfterCsnIn, h1, h2]
        · simp [P1.firstAfterCsnIn, h1]
      rw [hstep] at h
      obtain ⟨e, he, heb, hb, hcsn⟩ := ih h
      exact ⟨e, List.mem_cons_of_mem _ he, heb, hb, hcsn⟩

/-- `keyCreations` membership is a creations entry for that
key. -/
theorem keyCreations_mem {f : P1.Facts} {k : Key}
    {e : Nat × TxId} (h : e ∈ P1.keyCreations f k) :
    (e.1, k, e.2) ∈ f.creations := by
  rw [P1.keyCreations, List.mem_map] at h
  obtain ⟨e', he', hee⟩ := h
  rw [List.mem_filter] at he'
  obtain ⟨i, kk, c⟩ := e'
  have hkk : kk = k := by
    have h2 : (kk == k) = true := he'.2
    simpa using h2
  have hee2 : (i, c) = e := hee
  have h1 : e.1 = i := by rw [← hee2]
  have h2 : e.2 = c := by rw [← hee2]
  rw [h1, h2]
  exact hkk ▸ he'.1

/-- A creations entry for `k` appears in `keyCreations`. -/
theorem mem_keyCreations {f : P1.Facts} {id : Nat} {k : Key}
    {c : TxId} (h : (id, k, c) ∈ f.creations) :
    (id, c) ∈ P1.keyCreations f k := by
  rw [P1.keyCreations, List.mem_map]
  refine ⟨(id, k, c), ?_, rfl⟩
  rw [List.mem_filter]
  exact ⟨h, by simp⟩

/-- Position in a filter+map list comes from position in the
source list. -/
theorem beforeIn_filter_map {α β : Type} {p : α → Bool}
    {g : α → β} {l : List α} {x y : β}
    (h : BeforeIn x y ((l.filter p).map g)) :
    ∃ x' y', x = g x' ∧ y = g y' ∧ p x' = true ∧ p y' = true ∧
      BeforeIn x' y' l := by
  induction l with
  | nil =>
    obtain ⟨pre, mid, post, hdecomp⟩ := h
    have hlen : (pre ++ x :: mid ++ y :: post).length = 0 := by
      rw [← hdecomp]; rfl
    simp at hlen
  | cons e rest ih =>
    by_cases hpe : p e = true
    · have hstep : ((e :: rest).filter p).map g
          = g e :: ((rest.filter p).map g) := by
        simp [hpe]
      rw [hstep] at h
      obtain ⟨pre, mid, post, hdecomp⟩ := h
      cases pre with
      | nil =>
        simp only [List.nil_append] at hdecomp
        have hx : g e = x := by injection hdecomp
        have htail : ((rest.filter p).map g) = mid ++ y :: post := by
          injection hdecomp
        -- y is in the tail's map: split it out.
        have hymem : y ∈ (rest.filter p).map g := by
          rw [htail]
          simp
        rw [List.mem_map] at hymem
        obtain ⟨y', hy', hgy⟩ := hymem
        rw [List.mem_filter] at hy'
        refine ⟨e, y', hx.symm, hgy.symm, hpe, hy'.2, ?_⟩
        exact beforeIn_cons_head hy'.1
      | cons e₀ pre' =>
        simp only [List.cons_append] at hdecomp
        have htail : ((rest.filter p).map g)
            = pre' ++ x :: mid ++ y :: post := by
          injection hdecomp
        have h' : BeforeIn x y ((rest.filter p).map g) :=
          ⟨pre', mid, post, htail⟩
        obtain ⟨x', y', hx, hy, hpx, hpy, hbefore⟩ := ih h'
        refine ⟨x', y', hx, hy, hpx, hpy, ?_⟩
        obtain ⟨p₂, m₂, q₂, hd₂⟩ := hbefore
        exact ⟨e :: p₂, m₂, q₂, by simp [hd₂]⟩
    · have hstep : ((e :: rest).filter p).map g
          = ((rest.filter p).map g) := by
        simp [hpe]
      rw [hstep] at h
      obtain ⟨x', y', hx, hy, hpx, hpy, hbefore⟩ := ih h
      refine ⟨x', y', hx, hy, hpx, hpy, ?_⟩
      obtain ⟨p₂, m₂, q₂, hd₂⟩ := hbefore
      exact ⟨e :: p₂, m₂, q₂, by simp [hd₂]⟩

/-- Position in `keyCreations` comes from position in
`creations`. -/
theorem keyCreations_beforeIn {f : P1.Facts} {k : Key}
    {x y : Nat × TxId} (h : BeforeIn x y (P1.keyCreations f k)) :
    BeforeIn (x.1, k, x.2) (y.1, k, y.2) f.creations := by
  rw [P1.keyCreations] at h
  obtain ⟨x', y', hx, hy, hpx, hpy, hbefore⟩ :=
    beforeIn_filter_map h
  obtain ⟨ix, kx, cx⟩ := x'
  obtain ⟨iy, ky, cy⟩ := y'
  have hkx : kx = k := by simpa using hpx
  have hky : ky = k := by simpa using hpy
  have hx' : (x.1, k, x.2) = (ix, kx, cx) := by
    rw [hx]; simp [hkx]
  have hy' : (y.1, k, y.2) = (iy, ky, cy) := by
    rw [hy]; simp [hky]
  obtain ⟨p₂, m₂, q₂, hd₂⟩ := hbefore
  exact ⟨p₂, m₂, q₂, by rw [hx', hy']; exact hd₂⟩

/-! ### The lockstep trace -/

/-- `runFrom` and `P1.traceFacts` in lockstep: the successor
state, the id chains, and the accumulated facts. -/
def traceFrom : State → List (Key × List Nat) → P1.Facts →
    List Label → Option (State × List (Key × List Nat) × P1.Facts)
  | s, ids, f, [] => some (s, ids, f)
  | s, ids, f, l :: ls =>
    match nextState s l with
    | none => none
    | some s' =>
      let (ids', f') := P1.stepFacts s ids f l
      traceFrom s' ids' f' ls

theorem traceFrom_run {s : State} {ids : List (Key × List Nat)}
    {f : P1.Facts} {ls : List Label} {s' : State}
    {ids' : List (Key × List Nat)} {f' : P1.Facts}
    (h : traceFrom s ids f ls = some (s', ids', f')) :
    runFrom s ls = some s' := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    rfl
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      have : traceFrom s ids f (l :: ls) = none := by
        simp [traceFrom, hns]
      rw [this] at h
      cases h
    | some s₁ =>
      have htf : traceFrom s ids f (l :: ls)
          = traceFrom s₁ (P1.stepFacts s ids f l).1
              (P1.stepFacts s ids f l).2 ls := by
        simp [traceFrom, hns]
      rw [htf] at h
      have hr := ih h
      simp [runFrom, hns, hr]

theorem traceFrom_facts {s : State} {ids : List (Key × List Nat)}
    {f : P1.Facts} {ls : List Label} {s' : State}
    {ids' : List (Key × List Nat)} {f' : P1.Facts}
    (h : traceFrom s ids f ls = some (s', ids', f')) :
    P1.traceFacts s ids f ls = f' := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    rfl
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      have : traceFrom s ids f (l :: ls) = none := by
        simp [traceFrom, hns]
      rw [this] at h
      cases h
    | some s₁ =>
      have htf : traceFrom s ids f (l :: ls)
          = traceFrom s₁ (P1.stepFacts s ids f l).1
              (P1.stepFacts s ids f l).2 ls := by
        simp [traceFrom, hns]
      rw [htf] at h
      have hr := ih h
      simp [P1.traceFacts, hns, hr]

/-- A completed run has a lockstep trace. -/
theorem traceFrom_complete {s : State}
    {ids : List (Key × List Nat)} {f : P1.Facts}
    {ls : List Label} {s' : State}
    (h : runFrom s ls = some s') :
    ∃ ids' f', traceFrom s ids f ls = some (s', ids', f') ∧
      P1.traceFacts s ids f ls = f' := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    exact ⟨ids, f, rfl, rfl⟩
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      simp [runFrom, hns] at h
    | some s₁ =>
      have hr : runFrom s (l :: ls) = runFrom s₁ ls := by
        simp [runFrom, hns]
      rw [hr] at h
      obtain ⟨ids', f', htr, htf⟩ := ih h
      have htf2 : traceFrom s ids f (l :: ls)
          = traceFrom s₁ (P1.stepFacts s ids f l).1
              (P1.stepFacts s ids f l).2 ls := by
        simp [traceFrom, hns]
      have htf3 : P1.traceFacts s ids f (l :: ls)
          = P1.traceFacts s₁ (P1.stepFacts s ids f l).1
              (P1.stepFacts s ids f l).2 ls := by
        simp [P1.traceFacts, hns]
      exact ⟨ids', f', by rw [htf2]; exact htr, by rw [htf3]; exact htf⟩

/-- The facts of any label list are the facts of its longest
enabled prefix, which is an execution. -/
theorem factsOf_prefix (ls : List Label) :
    ∃ ls₀ s, (∃ rest, ls = ls₀ ++ rest) ∧ Execution ls₀ s ∧
      P1.factsOf ls = P1.factsOf ls₀ := by
  have key : ∀ (s : State) (ids : List (Key × List Nat))
      (f : P1.Facts) (ls : List Label),
      ∃ ls₀ s', (∃ rest, ls = ls₀ ++ rest) ∧
        runFrom s ls₀ = some s' ∧
        P1.traceFacts s ids f ls = P1.traceFacts s ids f ls₀ := by
    intro s ids f ls
    induction ls generalizing s ids f with
    | nil => exact ⟨[], s, ⟨[], rfl⟩, rfl, rfl⟩
    | cons l ls ih =>
      cases hns : nextState s l with
      | none =>
        refine ⟨[], s, ⟨l :: ls, rfl⟩, rfl, ?_⟩
        simp [P1.traceFacts, hns]
      | some s₁ =>
        obtain ⟨ls₀, s', hrest, hrun, htr⟩ :=
          ih (s := s₁) (ids := (P1.stepFacts s ids f l).1)
            (f := (P1.stepFacts s ids f l).2)
        refine ⟨l :: ls₀, s', ?_, ?_, ?_⟩
        · obtain ⟨rest, hrest⟩ := hrest
          exact ⟨rest, by rw [hrest]; rfl⟩
        · simp [runFrom, hns, hrun]
        · have h1 : P1.traceFacts s ids f (l :: ls)
              = P1.traceFacts s₁ (P1.stepFacts s ids f l).1
                  (P1.stepFacts s ids f l).2 ls := by
            simp [P1.traceFacts, hns]
          have h2 : P1.traceFacts s ids f (l :: ls₀)
              = P1.traceFacts s₁ (P1.stepFacts s ids f l).1
                  (P1.stepFacts s ids f l).2 ls₀ := by
            simp [P1.traceFacts, hns]
          rw [h1, h2, htr]
  obtain ⟨ls₀, s, hrest, hrun, htr⟩ :=
    key initialState [] P1.emptyFacts ls
  exact ⟨ls₀, s, hrest, hrun, htr⟩

/-! ### The trace invariant -/

/-- Descending all-pairs order on id chains (newest first,
ids strictly decrease). -/
def DescPairs (l : List Nat) : Prop :=
  ∀ x y, BeforeIn x y l → y < x

/-- The mirror between the replay state `(ids, f)` and the
model state `s`, for some valuation of the version values
(the values themselves are invisible to every edge
definition; only creators and deleters matter). -/
def Mirror (s : State) (ids : List (Key × List Nat))
    (f : P1.Facts) : Prop :=
  ∃ vals : Nat → Value,
    (∀ k, chainOf s k
      = (P1.chainIds ids k).map (versionOfId f vals)) ∧
    (∀ k id, id ∈ P1.chainIds ids k →
      (id, k, P1.creOf f id) ∈ f.creations ∧ id < f.nextId) ∧
    (∀ e ∈ f.creations, e.1 < f.nextId ∧
      P1.creOf f e.1 = e.2.2 ∧ P1.keyOfId f e.1 = some e.2.1) ∧
    (∀ p ∈ f.marks, p.2 ≠ 0 ∧ ∃ k, p.1 ∈ P1.chainIds ids k) ∧
    (∀ e ∈ f.creations, e.1 ∈ P1.chainIds ids e.2.1 ∨
      statusOf s e.2.2 = .aborted ∨
      (e.2.2 ∉ akeys s.status ∧
        e.2.2 ∉ P1.committedList f)) ∧
    (∀ k, (P1.chainIds ids k).Pairwise (fun x y => y < x)) ∧
    f.creations.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) ∧
    (∀ e ∈ f.creations, e.2.2 ≠ 0 ∧ e.2.2 ∈ s.burned) ∧
    (f.creations.map Prod.fst).Nodup ∧
    (∀ k, (P1.chainIds ids k).Nodup)

/-- Coherence between the replay's recorded commits and
snapshots and the state's status table. The `C4` component
is the dropped-outcome arm: a commit entry whose status was
dropped was dropped under the horizon guard, so its csn is
below every live snapshot. -/
def Coherent (s : State) (f : P1.Facts) : Prop :=
  (akeys f.commits).Nodup ∧ (akeys f.snaps).Nodup ∧
  (akeys f.marks).Nodup ∧
  (∀ T c, statusOf s T = .committed c →
    alookup f.commits T = some c) ∧
  (∀ T c, alookup f.commits T = some c →
    statusOf s T = .committed c ∨ T ∉ akeys s.status) ∧
  (∀ T c, alookup f.commits T = some c → T ∉ akeys s.status →
    c ≤ s.commitSeq ∧
    ∀ U, isActive s U = true → c ≤ snapshotOf s U) ∧
  (∀ T n, alookup f.snaps T = some n → n ≤ s.commitSeq ∧
    (T ∈ akeys s.infos → snapshotOf s T = n) ∧ T ∈ s.burned) ∧
  (∀ T, isActive s T = true →
    alookup f.snaps T = some (snapshotOf s T)) ∧
  (∀ T, statusOf s T = .aborted →
    T ∉ P1.committedList f) ∧
  (∀ T c, alookup f.commits T = some c → c ≤ s.commitSeq) ∧
  (∀ T c, alookup f.commits T = some c → T ∈ s.burned)

/-- The earlier-creator fact: of two creations for one key
by different transactions, the earlier creator has either
committed (its entry is recorded) or is finished without a
commit entry — it can never commit later, because its
episode ended before the later creation (the lock passed
hands). -/
def Dd (s : State) (f : P1.Facts) : Prop :=
  ∀ e₂ ∈ f.creations, ∀ e₁ ∈ f.creations,
    e₁.2.1 = e₂.2.1 → e₁.1 < e₂.1 → e₁.2.2 ≠ e₂.2.2 →
    (∃ c, alookup f.commits e₁.2.2 = some c) ∨
    (e₁.2.2 ∉ P1.committedList f ∧
      statusOf s e₁.2.2 ≠ .active ∧ e₁.2.2 ∈ s.burned)

/-- The invariant of the lockstep trace. -/
def TraceInv (s : State) (ids : List (Key × List Nat))
    (f : P1.Facts) : Prop :=
  WellFormed s ∧ LockInv s ∧ Mirror s ids f ∧
  Coherent s f ∧ Dd s f

/-- The invariant holds at the start of the trace. -/
theorem traceInv_initial :
    TraceInv initialState [] P1.emptyFacts := by
  have hWF : WellFormed initialState :=
    wf_of_execution (ls := []) (s := initialState) rfl
  refine ⟨hWF, ?_, ?_, ?_, ?_⟩
  · -- LockInv: no content, no committed statuses.
    constructor
    · intro e he
      cases he
    · intro x c hx
      have : statusOf initialState x = .unknown := rfl
      rw [this] at hx
      cases hx
  · refine ⟨fun _ => ⟨#[]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      rfl
    · intro k id hid
      simp [P1.chainIds, alookup] at hid
    · intro e he
      cases he
    · intro p hp
      cases hp
    · intro e he
      cases he
    · intro k
      show ([] : List Nat).Pairwise _
      exact List.Pairwise.nil
    · show ([] : List (Nat × Key × TxId)).Pairwise _
      exact List.Pairwise.nil
    · intro e he
      cases he
    · show ([] : List Nat).Nodup
      exact List.nodup_nil
    · intro k
      simp [P1.chainIds, alookup]
  · refine ⟨by show ([] : List TxId).Nodup; exact List.nodup_nil,
      by show ([] : List TxId).Nodup; exact List.nodup_nil,
      by show ([] : List Nat).Nodup; exact List.nodup_nil,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro T c hx
      have : statusOf initialState T = .unknown := rfl
      rw [this] at hx
      cases hx
    · intro T c hx
      cases hx
    · intro T c hx
      cases hx
    · intro T n hx
      cases hx
    · intro T hT
      rw [isActive_iff] at hT
      have : statusOf initialState T = .unknown := rfl
      rw [this] at hT
      cases hT
    · intro T hx
      have : statusOf initialState T = .unknown := rfl
      rw [this] at hx
      cases hx
    · intro T c hx
      cases hx
    · intro T c hx
      cases hx
  · intro e₂ he₂
    cases he₂

/-! ### Frame lemmas for the preservation proof -/

/-- Pairwise relations see `BeforeIn` pairs. -/
theorem pairwise_beforeIn {α : Type} {R : α → α → Prop}
    {l : List α} (h : l.Pairwise R) {x y : α}
    (hb : BeforeIn x y l) : R x y := by
  induction l with
  | nil =>
    obtain ⟨pre, mid, post, hdecomp⟩ := hb
    cases pre <;> cases hdecomp
  | cons a rest ih =>
    rw [List.pairwise_cons] at h
    obtain ⟨pre, mid, post, hdecomp⟩ := hb
    cases pre with
    | nil =>
      simp only [List.nil_append] at hdecomp
      have hax := (List.cons.inj hdecomp).1
      have htail := (List.cons.inj hdecomp).2
      have hymem : y ∈ rest := by
        rw [htail]
        simp
      rw [← hax]
      exact h.1 y hymem
    | cons z pre' =>
      simp only [List.cons_append] at hdecomp
      have htail := (List.cons.inj hdecomp).2
      exact ih h.2 ⟨pre', mid, post, htail⟩

/-- Appending a maximal element preserves pairwise order. -/
theorem pairwise_append_singleton {α : Type} {R : α → α → Prop}
    {l : List α} (h : l.Pairwise R) {x : α}
    (hmax : ∀ e ∈ l, R e x) : (l ++ [x]).Pairwise R := by
  induction l with
  | nil =>
    exact List.Pairwise.cons (fun b hb => by cases hb)
      List.Pairwise.nil
  | cons a rest ih =>
    rw [List.pairwise_cons] at h
    have ih' := ih h.2 (fun e he => hmax e (List.mem_cons_of_mem a he))
    rw [List.cons_append, List.pairwise_cons]
    constructor
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact h.1 b hb
      · have : b = x := by
          cases hb with
          | head => rfl
          | tail _ hb2 => cases hb2
        rw [this]
        exact hmax a List.mem_cons_self
    · exact ih'

/-- `BeforeIn` in a filtered list comes from the original. -/
theorem beforeIn_of_filter {α : Type} {p : α → Bool} {l : List α}
    {x y : α} (h : BeforeIn x y (l.filter p)) : BeforeIn x y l := by
  induction l with
  | nil =>
    obtain ⟨pre, mid, post, hdecomp⟩ := h
    cases pre <;> cases hdecomp
  | cons a rest ih =>
    by_cases hpa : p a = true
    · have hstep : (a :: rest).filter p = a :: rest.filter p := by
        simp [hpa]
      rw [hstep] at h
      obtain ⟨pre, mid, post, hdecomp⟩ := h
      cases pre with
      | nil =>
        simp only [List.nil_append] at hdecomp
        have hax := (List.cons.inj hdecomp).1
        have htail := (List.cons.inj hdecomp).2
        have hymem : y ∈ rest := by
          have : y ∈ rest.filter p := by
            rw [htail]
            simp
          exact (List.mem_filter.mp this).1
        rw [← hax]
        exact beforeIn_cons_head hymem
      | cons z pre' =>
        simp only [List.cons_append] at hdecomp
        have htail := (List.cons.inj hdecomp).2
        have h' : BeforeIn x y (rest.filter p) :=
          ⟨pre', mid, post, htail⟩
        obtain ⟨p₂, m₂, q₂, hd₂⟩ := ih h'
        exact ⟨a :: p₂, m₂, q₂, by simp [hd₂]⟩
    · have hpa' : p a = false := by
        cases hh : p a with
        | true => exact absurd hh hpa
        | false => rfl
      have hstep : (a :: rest).filter p = rest.filter p := by
        simp [hpa']
      rw [hstep] at h
      obtain ⟨p₂, m₂, q₂, hd₂⟩ := ih h
      exact ⟨a :: p₂, m₂, q₂, by simp [hd₂]⟩

/-- `alookup` over an assoc list whose values were mapped. -/
theorem alookup_map_snd {α β γ : Type} [DecidableEq α]
    (g : β → γ) (l : List (α × β)) (k : α) :
    alookup (l.map (fun p => (p.1, g p.2))) k
      = (alookup l k).map g := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    rw [List.map_cons]
    by_cases hak : a = k
    · subst hak
      simp [alookup]
    · have h1 : alookup ((a, g b) :: rest.map (fun p => (p.1, g p.2))) k
          = alookup (rest.map (fun p => (p.1, g p.2))) k := by
        simp [alookup, hak]
      have h2 : alookup ((a, b) :: rest) k = alookup rest k := by
        simp [alookup, hak]
      rw [h1, ih, h2]

/-- The id chains after an abort's fact erasure are the
filtered chains. -/
theorem chainIds_eraseFacts (ids : List (Key × List Nat))
    (f : P1.Facts) (T : TxId) (k : Key) :
    P1.chainIds (P1.eraseFacts ids f T).1 k
      = (P1.chainIds ids k).filter (fun id => P1.creOf f id != T) := by
  show (alookup (ids.map (fun p => (p.1, p.2.filter
      (fun id => P1.creOf f id != T)))) k).getD []
    = ((alookup ids k).getD []).filter
      (fun id => P1.creOf f id != T)
  rw [alookup_map_snd]
  cases alookup ids k with
  | none => rfl
  | some ch => rfl

/-- Lookup in a content list whose entries were mapped
through a possibly-dropping chain transform (the
`eraseTxEffects` shape), read through `getD []`. -/
theorem alookup_filterMap_content {l : List (Key × List Version)}
    (hnd : (akeys l).Nodup)
    {φ : (Key × List Version) → Option (Key × List Version)}
    {g : List Version → List Version}
    (Hφ : ∀ p, φ p = if g p.2 = [] then none
      else some (p.1, g p.2)) (hg0 : g [] = []) (k : Key) :
    (alookup (l.filterMap φ) k).getD []
      = g ((alookup l k).getD []) := by
  have hnotmem : ∀ (l' : List (Key × List Version)),
      (∀ p ∈ l', p.1 ≠ k) →
      (alookup (l'.filterMap φ) k).getD [] = [] := by
    intro l' hl'
    induction l' with
    | nil => rfl
    | cons p' rest' ih' =>
      obtain ⟨k₁, ch₁⟩ := p'
      have hk1 : k₁ ≠ k := hl' _ List.mem_cons_self
      have hrest : ∀ p ∈ rest', p.1 ≠ k :=
        fun p hp => hl' p (List.mem_cons_of_mem _ hp)
      cases hgc : g ch₁ with
      | nil =>
        have hφ : φ (k₁, ch₁) = none := by simp [Hφ, hgc]
        rw [List.filterMap_cons_none hφ]
        exact ih' hrest
      | cons v vs =>
        have hφ : φ (k₁, ch₁) = some (k₁, g ch₁) := by
          simpa [hgc] using Hφ (k₁, ch₁)
        rw [List.filterMap_cons_some hφ]
        have h1 : alookup ((k₁, g ch₁) :: rest'.filterMap φ) k
            = alookup (rest'.filterMap φ) k := by
          simp [alookup, hk1]
        rw [h1]
        exact ih' hrest
  induction l with
  | nil =>
    show ([] : List Version) = g []
    rw [hg0]
  | cons p rest ih =>
    obtain ⟨k₀, ch₀⟩ := p
    have hnd' : (akeys rest).Nodup ∧ k₀ ∉ akeys rest := by
      have h2 := hnd
      simp only [akeys, List.map_cons, List.nodup_cons] at h2
      exact ⟨h2.2, h2.1⟩
    by_cases hk : k₀ = k
    · cases hgc : g ch₀ with
      | nil =>
        have hφ : φ (k₀, ch₀) = none := by simp [Hφ, hgc]
        rw [List.filterMap_cons_none hφ]
        have hnone : (alookup (rest.filterMap φ) k).getD []
            = [] := by
          apply hnotmem
          intro p hp
          have hmem : p.1 ∈ akeys rest := mem_akeys_of_mem hp
          intro hh
          rw [hh, ← hk] at hmem
          exact hnd'.2 hmem
        rw [hnone]
        have h1 : (alookup ((k₀, ch₀) :: rest) k).getD []
            = ch₀ := by
          simp [alookup, hk]
        rw [h1, hgc]
      | cons v vs =>
        have hφ : φ (k₀, ch₀) = some (k₀, g ch₀) := by
          simpa [hgc] using Hφ (k₀, ch₀)
        rw [List.filterMap_cons_some hφ]
        have h1 : alookup ((k₀, g ch₀) :: rest.filterMap φ) k
            = some (g ch₀) := by
          simp [alookup, hk]
        have h2 : (alookup ((k₀, ch₀) :: rest) k).getD []
            = ch₀ := by
          simp [alookup, hk]
        simp [h1, h2]
    · cases hgc : g ch₀ with
      | nil =>
        have hφ : φ (k₀, ch₀) = none := by simp [Hφ, hgc]
        rw [List.filterMap_cons_none hφ]
        have h1 : (alookup ((k₀, ch₀) :: rest) k).getD []
            = (alookup rest k).getD [] := by
          simp [alookup, hk]
        rw [h1]
        exact ih hnd'.1
      | cons v vs =>
        have hφ : φ (k₀, ch₀) = some (k₀, g ch₀) := by
          simpa [hgc] using Hφ (k₀, ch₀)
        rw [List.filterMap_cons_some hφ]
        have h1 : alookup ((k₀, g ch₀) :: rest.filterMap φ) k
            = alookup (rest.filterMap φ) k := by
          simp [alookup, hk]
        have h2 : (alookup ((k₀, ch₀) :: rest) k).getD []
            = (alookup rest k).getD [] := by
          simp [alookup, hk]
        rw [h1, h2]
        exact ih hnd'.1

/-- `chainOf` after `eraseTxEffects` is the filtered chain
with the aborting transaction's deleter marks cleared. -/
theorem chainOf_eraseTxEffects (s : State)
    (hnd : (akeys s.content).Nodup) (T : TxId) (k : Key) :
    chainOf (eraseTxEffects s T) k
      = (chainOf s k).filterMap (fun v =>
          if v.creator = T then none
          else some (if v.deleter = T then { v with deleter := 0 }
            else v)) := by
  have Hφ : ∀ p : Key × List Version,
      (fun (k, ch) =>
        let ch' := ch.filterMap (fun v =>
          if v.creator = T then none
          else some (if v.deleter = T then { v with deleter := 0 }
            else v))
        if ch'.isEmpty then none else some (k, ch')) p
      = if p.2.filterMap (fun v =>
          if v.creator = T then none
          else some (if v.deleter = T then { v with deleter := 0 }
            else v)) = [] then none
        else some (p.1, p.2.filterMap (fun v =>
          if v.creator = T then none
          else some (if v.deleter = T then { v with deleter := 0 }
            else v))) := by
    intro p
    obtain ⟨k₀, ch₀⟩ := p
    cases hgc : ch₀.filterMap (fun v =>
        if v.creator = T then none
        else some (if v.deleter = T then { v with deleter := 0 }
          else v)) with
    | nil => simp [hgc]
    | cons v vs => simp [hgc]
  have key := alookup_filterMap_content hnd Hφ (g := fun ch =>
    ch.filterMap (fun v =>
      if v.creator = T then none
      else some (if v.deleter = T then { v with deleter := 0 }
        else v))) (by rfl) k
  exact key

/-- Pointwise map/filterMap commutation. -/
theorem map_filterMap_comm {L : List Nat} {g : Version → Option Version}
    {h h' : Nat → Version} {p : Nat → Bool}
    (H : ∀ id, g (h id) = if p id then some (h' id) else none) :
    (L.map h).filterMap g = (L.filter p).map h' := by
  induction L with
  | nil => rfl
  | cons x rest ih =>
    by_cases hpx : p x = true
    · have hg : g (h x) = some (h' x) := by rw [H x, if_pos hpx]
      show ((h x :: rest.map h)).filterMap g
        = ((x :: rest).filter p).map h'
      rw [List.filterMap_cons_some hg]
      have h2 : ((x :: rest).filter p).map h'
          = h' x :: (rest.filter p).map h' := by
        simp [hpx]
      rw [h2, ih]
    · have hpx' : p x = false := by
        cases hh : p x with
        | true => exact absurd hh hpx
        | false => rfl
      have hg : g (h x) = none := by
        rw [H x, if_neg (by simpa using hpx)]
      show ((h x :: rest.map h)).filterMap g
        = ((x :: rest).filter p).map h'
      rw [List.filterMap_cons_none hg]
      have h2 : ((x :: rest).filter p).map h'
          = (rest.filter p).map h' := by
        simp [hpx']
      rw [h2, ih]

/-- Nodup keys survive filtering an assoc list. -/
theorem akeys_filter_nodup {α β : Type} [DecidableEq α]
    {l : List (α × β)} (hnd : (akeys l).Nodup) (p : (α × β) → Bool) :
    (akeys (l.filter p)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons e rest ih =>
    obtain ⟨a, b⟩ := e
    have hnd' : (akeys rest).Nodup ∧ a ∉ akeys rest := by
      have h2 := hnd
      simp only [akeys, List.map_cons, List.nodup_cons] at h2
      exact ⟨h2.2, h2.1⟩
    by_cases hp : p (a, b) = true
    · have hstep : ((a, b) :: rest).filter p
          = (a, b) :: rest.filter p := by
        simp [hp]
      rw [hstep]
      have h1 : akeys ((a, b) :: rest.filter p)
          = a :: akeys (rest.filter p) := rfl
      rw [h1]
      rw [List.nodup_cons]
      constructor
      · intro hmem
        apply hnd'.2
        obtain ⟨b', he'⟩ := exists_of_mem_akeys hmem
        exact mem_akeys_of_mem (List.mem_filter.mp he').1
      · exact ih hnd'.1
    · have hp' : p (a, b) = false := by
        cases hh : p (a, b) with
        | true => exact absurd hh hp
        | false => rfl
      have hstep : ((a, b) :: rest).filter p = rest.filter p := by
        simp [hp']
      rw [hstep]
      exact ih hnd'.1

/-- The deleter reading after an abort's fact erasure. -/
theorem delOf_eraseFacts (f : P1.Facts)
    (hnd : (akeys f.marks).Nodup) (T : TxId) (id : Nat) :
    P1.delOf (P1.eraseFacts [] f T).2 id
      = if P1.creOf f id = T ∨ P1.delOf f id = T then 0
        else P1.delOf f id := by
  show (alookup (f.marks.filter
      (fun p => p.2 != T && P1.creOf f p.1 != T)) id).getD 0 = _
  cases hlk : alookup f.marks id with
  | none =>
    have hnone : alookup (f.marks.filter
        (fun p => p.2 != T && P1.creOf f p.1 != T)) id = none := by
      cases h2 : alookup (f.marks.filter
          (fun p => p.2 != T && P1.creOf f p.1 != T)) id with
      | none => rfl
      | some d =>
        exfalso
        have hmem : (id, d) ∈ f.marks.filter
            (fun p => p.2 != T && P1.creOf f p.1 != T) :=
          mem_of_alookup h2
        have hmem2 : (id, d) ∈ f.marks :=
          (List.mem_filter.mp hmem).1
        rw [alookup_of_mem hnd hmem2] at hlk
        cases hlk
    rw [hnone]
    have hd : P1.delOf f id = 0 := by
      show (alookup f.marks id).getD 0 = 0
      rw [hlk]; rfl
    rw [hd]
    split <;> rfl
  | some d =>
    have hmem : (id, d) ∈ f.marks := mem_of_alookup hlk
    have hd : P1.delOf f id = d := by
      show (alookup f.marks id).getD 0 = d
      rw [hlk]; rfl
    by_cases hcond : (d != T && P1.creOf f id != T) = true
    · have hmem2 : (id, d) ∈ f.marks.filter
          (fun p => p.2 != T && P1.creOf f p.1 != T) := by
        rw [List.mem_filter]
        exact ⟨hmem, hcond⟩
      have hlk2 : alookup (f.marks.filter
          (fun p => p.2 != T && P1.creOf f p.1 != T)) id
          = some d := by
        have hnd2 : (akeys (f.marks.filter
            (fun p => p.2 != T && P1.creOf f p.1 != T))).Nodup :=
          akeys_filter_nodup hnd _
        exact alookup_of_mem hnd2 hmem2
      have hne : ¬ (P1.creOf f id = T ∨ P1.delOf f id = T) := by
        rw [hd]
        simp at hcond
        obtain ⟨h1, h2⟩ := hcond
        intro h
        rcases h with hh | hh
        · exact h2 hh
        · exact h1 hh
      rw [hlk2, if_neg hne]
      exact hd.symm
    · have hmem2 : (id, d) ∉ f.marks.filter
          (fun p => p.2 != T && P1.creOf f p.1 != T) := by
        intro hm
        rw [List.mem_filter] at hm
        exact hcond hm.2
      have hnone : alookup (f.marks.filter
          (fun p => p.2 != T && P1.creOf f p.1 != T)) id
          = none := by
        cases h2 : alookup (f.marks.filter
            (fun p => p.2 != T && P1.creOf f p.1 != T)) id with
        | none => rfl
        | some d' =>
          exfalso
          have hm : (id, d') ∈ f.marks.filter
              (fun p => p.2 != T && P1.creOf f p.1 != T) :=
            mem_of_alookup h2
          have hm2 : (id, d') ∈ f.marks := (List.mem_filter.mp hm).1
          rw [alookup_of_mem hnd hm2] at hlk
          have hd' : d' = d := Option.some.inj hlk
          subst hd'
          exact hmem2 hm
      rw [hnone]
      have hdisj : P1.creOf f id = T ∨ d = T := by
        cases hb1 : (d != T) with
        | false =>
          right
          have hb : (d == T) = true := by
            cases hb' : (d == T) with
            | true => rfl
            | false =>
              have h2 : (d != T) = !(d == T) := rfl
              rw [h2, hb'] at hb1
              cases hb1
          simpa using hb
        | true =>
          left
          cases hb2 : (P1.creOf f id != T) with
          | true =>
            have htrue : (d != T && P1.creOf f id != T)
                = true := by
              simp [hb1, hb2]
            exact absurd htrue hcond
          | false =>
            have hb : (P1.creOf f id == T) = true := by
              cases hb' : (P1.creOf f id == T) with
              | true => rfl
              | false =>
                have h2 : (P1.creOf f id != T)
                    = !(P1.creOf f id == T) := rfl
                rw [h2, hb'] at hb2
                cases hb2
            simpa using hb
      rw [hd]
      simp [hdisj]

/-- No lookup hit when every key differs. -/
theorem alookup_eq_none_of_forall_ne {α β : Type} [DecidableEq α]
    {l : List (α × β)} {k : α}
    (h : ∀ p ∈ l, p.1 ≠ k) : alookup l k = none := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    have ha : a ≠ k := h _ List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 ≠ k :=
      fun p hp => h p (List.mem_cons_of_mem _ hp)
    have : alookup ((a, b) :: rest) k = alookup rest k := by
      simp [alookup, ha]
    rw [this]
    exact ih hrest

/-- `chainIds` at the updated key. -/
theorem chainIds_aset_self (ids : List (Key × List Nat))
    (k : Key) (v : List Nat) :
    P1.chainIds (aset ids k v) k = v := by
  show (alookup (aset ids k v) k).getD [] = v
  simp [alookup_aset_self]

/-- `chainIds` at another key. -/
theorem chainIds_aset_of_ne (ids : List (Key × List Nat))
    (k : Key) (v : List Nat) {k' : Key} (h : k' ≠ k) :
    P1.chainIds (aset ids k v) k' = P1.chainIds ids k' := by
  show (alookup (aset ids k v) k').getD []
    = (alookup ids k').getD []
  rw [alookup_aset_of_ne ids v h]

/-- `keyOfId` after appending a creation, at an older id. -/
theorem keyOfId_go_append_of_mem {l : List (Nat × Key × TxId)}
    {id : Nat} (h : ∃ k c, (id, k, c) ∈ l) (e : Nat × Key × TxId) :
    P1.keyOfId.go id (l ++ [e]) = P1.keyOfId.go id l := by
  induction l with
  | nil =>
    obtain ⟨k, c, h⟩ := h
    cases h
  | cons e' rest ih =>
    obtain ⟨i, kk, cc⟩ := e'
    by_cases hid : i = id
    · subst hid
      simp [P1.keyOfId.go]
    · have hrest : ∃ k c, (id, k, c) ∈ rest := by
        obtain ⟨k, c, h⟩ := h
        rcases List.mem_cons.mp h with h | h
        · exfalso
          exact hid (Prod.mk.inj h).1.symm
        · exact ⟨k, c, h⟩
      have h1 : P1.keyOfId.go id ((i, kk, cc) :: (rest ++ [e]))
          = P1.keyOfId.go id (rest ++ [e]) := by
        simp [P1.keyOfId.go, hid]
      have h2 : P1.keyOfId.go id ((i, kk, cc) :: rest)
          = P1.keyOfId.go id rest := by
        simp [P1.keyOfId.go, hid]
      rw [List.cons_append, h1, h2]
      exact ih hrest

/-- `keyOfId` after appending the creation of a fresh id. -/
theorem keyOfId_go_append_new {l : List (Nat × Key × TxId)}
    {id : Nat} {k : Key} {c : TxId}
    (h : ∀ e ∈ l, e.1 ≠ id) :
    P1.keyOfId.go id (l ++ [(id, k, c)]) = some k := by
  induction l with
  | nil => simp [P1.keyOfId.go]
  | cons e rest ih =>
    obtain ⟨i, kk, cc⟩ := e
    have hid : i ≠ id := h _ List.mem_cons_self
    have hrest : ∀ e ∈ rest, e.1 ≠ id :=
      fun e he => h e (List.mem_cons_of_mem _ he)
    have h1 : P1.keyOfId.go id ((i, kk, cc) :: (rest ++ [(id, k, c)]))
        = P1.keyOfId.go id (rest ++ [(id, k, c)]) := by
      simp [P1.keyOfId.go, hid]
    rw [List.cons_append, h1]
    exact ih hrest

/-! ### Preservation of the trace invariant -/

/-- Pointwise-equal functions give equal maps. -/
theorem map_congr_local {α β : Type} {f g : α → β} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.map_cons, List.map_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- The frame transfer: a step that changes neither the
chains, the statuses, the snapshots, the commit sequence,
nor the burned set, and whose fact update touches only
reads/scans, preserves the invariant. This covers `stage`,
`stageDelete`, `acquire`, `get`, `scan`, and the collection
bookkeeping labels. -/
theorem traceInv_frame {s s' : State}
    {ids ids' : List (Key × List Nat)} {f f' : P1.Facts}
    (hI : TraceInv s ids f) {l : Label}
    (hstep : nextState s l = some s')
    (hids : ids' = ids)
    (hcre : f'.creations = f.creations)
    (hmarks : f'.marks = f.marks)
    (hcom : f'.commits = f.commits)
    (hsnaps : f'.snaps = f.snaps)
    (hnext : f'.nextId = f.nextId)
    (hchain : ∀ k, chainOf s' k = chainOf s k)
    (hstatuslist : s'.status = s.status)
    (hsnap : ∀ x, snapshotOf s' x = snapshotOf s x)
    (hseq : s'.commitSeq = s.commitSeq)
    (hburned : s'.burned = s.burned)
    (hinfos : ∀ x, x ∈ akeys s'.infos ↔ x ∈ akeys s.infos) :
    TraceInv s' ids' f' := by
  obtain ⟨hWF, hLock, hMirror, hCoh, hDd⟩ := hI
  have hstatus : ∀ x, statusOf s' x = statusOf s x := by
    intro x
    show (alookup s'.status x).getD .unknown
      = (alookup s.status x).getD .unknown
    rw [hstatuslist]
  have hWF' : WellFormed s' := wf_step_any hWF l hstep
  have hLock' : LockInv s' := lockInv_step hWF hLock l hstep
  have hcreOf : P1.creOf f' = P1.creOf f := by
    funext id
    show P1.creOf.go id f'.creations = P1.creOf.go id f.creations
    rw [hcre]
  have hkeyOf : P1.keyOfId f' = P1.keyOfId f := by
    funext id
    show P1.keyOfId.go id f'.creations = P1.keyOfId.go id f.creations
    rw [hcre]
  have hdelOf : P1.delOf f' = P1.delOf f := by
    funext id
    show (alookup f'.marks id).getD 0 = (alookup f.marks id).getD 0
    rw [hmarks]
  have hcommList : P1.committedList f' = P1.committedList f := by
    show f'.commits.map Prod.fst = f.commits.map Prod.fst
    rw [hcom]
  have hchainIds : ∀ k, P1.chainIds ids' k = P1.chainIds ids k := by
    intro k
    rw [hids]
  have hisActive : ∀ x, isActive s' x = isActive s x := by
    intro x
    have h2 : statusOf s' x = statusOf s x := hstatus x
    have h3 : (isActive s' x = true) ↔ (isActive s x = true) := by
      rw [isActive_iff, isActive_iff, h2]
    by_cases h : isActive s' x = true
    · rw [h, h3.mp h]
    · have hf : isActive s' x = false := by
        cases hh : isActive s' x with
        | true => exact absurd hh h
        | false => rfl
      have hf2 : isActive s x = false := by
        cases hh : isActive s x with
        | true => exact absurd hh (fun hh2 => h (h3.mpr hh2))
        | false => rfl
      rw [hf, hf2]
  refine ⟨hWF', hLock', ?_, ?_, ?_⟩
  · obtain ⟨vals, M1, M2, M3, M4, M6, M7, M8, M9, Mnd, M10⟩ :=
      hMirror
    refine ⟨vals, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      have hver : ∀ id, versionOfId f' vals id
          = versionOfId f vals id := by
        intro id
        show (⟨P1.creOf f' id, P1.delOf f' id, vals id⟩ : Version)
          = ⟨P1.creOf f id, P1.delOf f id, vals id⟩
        rw [hcreOf, hdelOf]
      rw [hchain k, hchainIds k, M1 k]
      exact map_congr_local (fun id _ => (hver id).symm)
    · intro k id hid
      rw [hchainIds k] at hid
      obtain ⟨hmem, hlt⟩ := M2 k id hid
      have hmem' : (id, k, P1.creOf f id) ∈ f'.creations :=
        hcre.symm ▸ hmem
      exact ⟨by rw [hcreOf]; exact hmem', by rw [hnext]; exact hlt⟩
    · intro e he
      rw [hcre] at he
      obtain ⟨h1, h2, h3⟩ := M3 e he
      exact ⟨by rw [hnext]; exact h1, by rw [hcreOf]; exact h2,
        by rw [hkeyOf]; exact h3⟩
    · intro p hp
      rw [hmarks] at hp
      obtain ⟨h1, k, hk⟩ := M4 p hp
      exact ⟨h1, k, by rw [hchainIds k]; exact hk⟩
    · intro e he
      rw [hcre] at he
      rcases M6 e he with h | h | h
      · exact Or.inl (by rw [hchainIds]; exact h)
      · exact Or.inr (Or.inl (by rw [hstatus]; exact h))
      · refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · intro hmem
          exact h.1 (by rw [hstatuslist] at hmem; exact hmem)
        · rw [hcommList]; exact h.2
    · intro k
      rw [hchainIds k]
      exact M7 k
    · rw [hcre]
      exact M8
    · intro e he
      rw [hcre] at he
      obtain ⟨h1, h2⟩ := M9 e he
      exact ⟨h1, by rw [hburned]; exact h2⟩
    · rw [hcre]
      exact Mnd
    · intro k
      rw [hchainIds k]
      exact M10 k
  · obtain ⟨KndC, KndS, KndM, C2, C3, C4, C5, C6, C7, C8, C10⟩ :=
      hCoh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcom]; exact KndC
    · rw [hsnaps]; exact KndS
    · rw [hmarks]; exact KndM
    · intro T c hx
      rw [hstatus] at hx
      have := C2 T c hx
      rw [← hcom] at this
      exact this
    · intro T c hx
      rw [hcom] at hx
      rcases C3 T c hx with h | h
      · exact Or.inl (by rw [hstatus]; exact h)
      · refine Or.inr ?_
        intro hmem
        exact h (by rw [hstatuslist] at hmem; exact hmem)
    · intro T c hx hx2
      rw [hcom] at hx
      have hx2' : T ∉ akeys s.status := fun hmem =>
        hx2 (by rw [hstatuslist]; exact hmem)
      obtain ⟨h1, h2⟩ := C4 T c hx hx2'
      refine ⟨by rw [hseq]; exact h1, ?_⟩
      intro U hU
      rw [hisActive] at hU
      have := h2 U hU
      rw [hsnap]
      exact this
    · intro T n hx
      rw [hsnaps] at hx
      obtain ⟨h1, h2, h3⟩ := C5 T n hx
      refine ⟨by rw [hseq]; exact h1, ?_, by rw [hburned]; exact h3⟩
      intro hmem
      have := h2 ((hinfos T).mp hmem)
      rw [hsnap]
      exact this
    · intro T hT
      rw [hisActive] at hT
      have := C6 T hT
      rw [← hsnaps] at this
      rw [hsnap]
      exact this
    · intro T hx
      rw [hstatus] at hx
      have := C7 T hx
      rw [← hcommList] at this
      exact this
    · intro T c hx
      rw [hcom] at hx
      have := C8 T c hx
      rw [hseq]
      exact this
    · intro T c hx
      rw [hcom] at hx
      have := C10 T c hx
      rw [hburned]
      exact this
  · intro e₂ he₂ e₁ he₁ hk hlt hne
    rw [hcre] at he₂ he₁
    rcases hDd e₂ he₂ e₁ he₁ hk hlt hne with h | h
    · exact Or.inl (by
        obtain ⟨c, hc⟩ := h
        exact ⟨c, by rw [hcom]; exact hc⟩)
    · exact Or.inr ⟨by rw [hcommList]; exact h.1,
        by rw [hstatus]; exact h.2.1, by rw [hburned]; exact h.2.2⟩

/-! ### Active transactions have infos -/

/-- The `updateInfo` finisher: membership in the updated
info list, for a transaction active after the update. -/
theorem mem_infos_updateInfo {s : State} (hWF : WellFormed s)
    (hP : ∀ U, isActive s U = true → U ∈ akeys s.infos)
    (U : TxId) (g : TxInfo → TxInfo) {x : TxId}
    (hx : isActive (updateInfo s U g) x = true) :
    x ∈ akeys (updateInfo s U g).infos := by
  have hxact : isActive s x = true := by
    rw [isActive_iff] at hx ⊢
    rwa [statusOf_updateInfo] at hx
  show x ∈ akeys (aset s.infos U (g (infoOf s U)))
  by_cases hxU : x = U
  · subst hxU
    exact mem_akeys_of_mem (by
      rw [mem_aset hWF.infosNodup]
      exact Or.inl ⟨rfl, rfl⟩)
  · obtain ⟨i, hi⟩ := exists_of_mem_akeys (hP x hxact)
    exact mem_akeys_of_mem (by
      rw [mem_aset hWF.infosNodup]
      exact Or.inr ⟨hi, hxU⟩)

/-- One step: a transaction active after the step has an
info entry after the step, provided the property held
before the step. -/
theorem active_mem_infos_step {s : State} (hWF : WellFormed s)
    (hP : ∀ U, isActive s U = true → U ∈ akeys s.infos)
    {l : Label} {s' : State} (hstep : nextState s l = some s')
    {T : TxId} (hact : isActive s' T = true) :
    T ∈ akeys s'.infos := by
  have hact' : statusOf s' T = .active := isActive_iff.mp hact
  cases l with
  | begin U =>
    simp only [nextState] at hstep
    have hstep0 := hstep
    by_cases hcond : U ≠ 0 ∧ U ∉ s.burned ∧ U ∉ akeys s.status
        ∧ U ∉ akeys s.infos ∧ U ∉ s.registry
        ∧ s.registry.length < 1000
    · rw [if_pos hcond] at hstep
      have hs' : s' = setInfo
          (setStatus { { s with registry := U :: s.registry } with
            burned := U :: s.burned } U .active)
          U ⟨s.commitSeq, [], 0, 0, 0⟩ := (Option.some.inj hstep).symm
      subst hs'
      show T ∈ akeys (aset s.infos U ⟨s.commitSeq, [], 0, 0, 0⟩)
      by_cases hTU : T = U
      · subst hTU
        exact mem_akeys_of_mem (by
          rw [mem_aset hWF.infosNodup]
          exact Or.inl ⟨rfl, rfl⟩)
      · have hact0 : isActive s T = true := by
          rw [isActive_iff]
          rw [statusOf_setInfo, statusOf_setStatus, if_neg hTU,
            statusOf_registry_burned_update] at hact'
          exact hact'
        obtain ⟨i, hi⟩ := exists_of_mem_akeys (hP T hact0)
        exact mem_akeys_of_mem (by
          rw [mem_aset hWF.infosNodup]
          exact Or.inr ⟨hi, hTU⟩)
    · rw [if_neg hcond] at hstep; cases hstep
  | get U k v =>
    simp only [nextState] at hstep
    have hstep0 := hstep
    by_cases hcond : (isActive s U && !isWaiting s U &&
        decide (v = readKey s U k)) = true
    · rw [if_pos hcond] at hstep
      have hs' : s' = updateInfo s U
          (fun i => { i with opCount := i.opCount + 1 }) :=
        (Option.some.inj hstep).symm
      subst hs'
      exact mem_infos_updateInfo hWF hP U _ hact
    · rw [if_neg hcond] at hstep; cases hstep
  | scan U lo hi result =>
    simp only [nextState] at hstep
    have hstep0 := hstep
    by_cases hcond : (isActive s U && !isWaiting s U &&
        decide (result = scanResult s U lo hi)) = true
    · rw [if_pos hcond] at hstep
      have hs' : s' = updateInfo s U
          (fun i => { i with opCount := i.opCount + 1 }) :=
        (Option.some.inj hstep).symm
      subst hs'
      exact mem_infos_updateInfo hWF hP U _ hact
    · rw [if_neg hcond] at hstep; cases hstep
  | stage U k v =>
    simp only [nextState] at hstep
    have hstep0 := hstep
    by_cases hcond : (isActive s U && !isWaiting s U &&
        decide (lockHolder s k = some U)) = true
    · rw [if_pos hcond] at hstep
      have hs' : s' = updateInfo s U (fun i => { i with
          staged := aset i.staged k (some v),
          opCount := i.opCount + 1 }) := (Option.some.inj hstep).symm
      subst hs'
      exact mem_infos_updateInfo hWF hP U _ hact
    · rw [if_neg hcond] at hstep; cases hstep
  | stageDelete U k =>
    simp only [nextState] at hstep
    have hstep0 := hstep
    by_cases hcond : (isActive s U && !isWaiting s U &&
        decide (lockHolder s k = some U)) = true
    · rw [if_pos hcond] at hstep
      have hs' : s' = updateInfo s U (fun i => { i with
          staged := aset i.staged k none,
          opCount := i.opCount + 1 }) := (Option.some.inj hstep).symm
      subst hs'
      exact mem_infos_updateInfo hWF hP U _ hact
    · rw [if_neg hcond] at hstep; cases hstep
  | acquire U k =>
    simp only [nextState] at hstep
    have hstep0 := hstep
    split at hstep
    · cases hstep
    · split at hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · have hs' : s' = grantLock s U k false :=
              (Option.some.inj hstep).symm
            subst hs'
            have hact0 : isActive s T = true := by
              rw [isActive_iff]
              rwa [statusOf_grantLock] at hact'
            exact hP T hact0
          · split at hstep
            · have hs' : s' = grantLock s U k false :=
                (Option.some.inj hstep).symm
              subst hs'
              have hact0 : isActive s T = true := by
                rw [isActive_iff]
                rwa [statusOf_grantLock] at hact'
              exact hP T hact0
            · cases hstep
      · split at hstep
        · have hs' : s' = grantLock s U k true :=
            (Option.some.inj hstep).symm
          subst hs'
          have h1 : (grantLock s U k true).infos
              = (updateInfo s U
                (fun i => { i with lockCount := i.lockCount + 1 })).infos := rfl
          rw [h1]
          apply mem_infos_updateInfo hWF hP U _
          rw [isActive_iff] at hact ⊢
          rw [statusOf_updateInfo, ← statusOf_grantLock]
          exact hact'
        · split at hstep
          · have hs' : s' = s := (Option.some.inj hstep).symm
            subst hs'
            exact hP T hact
          · have hs' : s' = { s with waiting := aset s.waiting U k } :=
              (Option.some.inj hstep).symm
            subst hs'
            exact hP T hact
  | applyWrite U k =>
    simp only [nextState] at hstep
    have hstep0 := hstep
    by_cases hcond1 : (!isActive s U || isWaiting s U) = true
    · rw [if_pos hcond1] at hstep; cases hstep
    rw [if_neg hcond1] at hstep
    cases hst : alookup (infoOf s U).staged k with
    | none => simp only [hst] at hstep; cases hstep
    | some sv =>
      simp only [hst] at hstep
      by_cases hcond2 : lockHolder s k ≠ some U
      · rw [if_pos hcond2] at hstep; cases hstep
      rw [if_neg hcond2] at hstep
      by_cases hcond3 : (!fcwCreatorOk s U (chainOf s k)) = true
      · rw [if_pos hcond3] at hstep; cases hstep
      rw [if_neg hcond3] at hstep
      cases sv with
      | some v =>
        dsimp only at hstep
        by_cases hcond4 : (!fcwDeleterOk s U (chainOf s k)) = true
        · rw [if_pos hcond4] at hstep; cases hstep
        · rw [if_neg hcond4] at hstep
          have hs' : s' = consumeStaged
              (setChain s k (⟨U, 0, v⟩ :: chainOf s k)) U k :=
            (Option.some.inj hstep).symm
          subst hs'
          have h1 : (consumeStaged
              (setChain s k (⟨U, 0, v⟩ :: chainOf s k)) U k).infos
              = (updateInfo s U (fun i => { i with
                  staged := aremove i.staged k,
                  opCount := i.opCount + 1,
                  updateCount := i.updateCount + 1 })).infos := by
            show aset s.infos U
                ((fun i => { i with
                  staged := aremove i.staged k,
                  opCount := i.opCount + 1,
                  updateCount := i.updateCount + 1 })
                (infoOf (setChain s k (⟨U, 0, v⟩ :: chainOf s k)) U))
              = aset s.infos U
                ((fun i => { i with
                  staged := aremove i.staged k,
                  opCount := i.opCount + 1,
                  updateCount := i.updateCount + 1 })
                (infoOf s U))
            rw [infoOf_setChain]
          rw [h1]
          apply mem_infos_updateInfo hWF hP U _
          rw [isActive_iff] at hact ⊢
          rw [statusOf_updateInfo]
          rw [statusOf_consumeStaged, statusOf_setChain] at hact'
          exact hact'
      | none =>
        dsimp only at hstep
        cases hch : chainOf s k with
        | nil =>
          simp only [hch] at hstep
          have hs' : s' = consumeStaged s U k :=
            (Option.some.inj hstep).symm
          subst hs'
          have h1 : (consumeStaged s U k).infos
              = (updateInfo s U (fun i => { i with
                  staged := aremove i.staged k,
                  opCount := i.opCount + 1,
                  updateCount := i.updateCount + 1 })).infos := rfl
          rw [h1]
          apply mem_infos_updateInfo hWF hP U _
          rw [isActive_iff] at hact ⊢
          rw [statusOf_updateInfo]
          rw [statusOf_consumeStaged] at hact'
          exact hact'
        | cons v rest =>
          simp only [hch] at hstep
          by_cases hcond4 : v.deleter ≠ 0 ∧ v.deleter ≠ U
          · rw [if_pos hcond4] at hstep; cases hstep
          · rw [if_neg hcond4] at hstep
            have hs' : s' = consumeStaged
                (setChain s k ({ v with deleter := U } :: rest)) U k :=
              (Option.some.inj hstep).symm
            subst hs'
            have h1 : (consumeStaged
                (setChain s k ({ v with deleter := U } :: rest)) U k).infos
                = (updateInfo s U (fun i => { i with
                    staged := aremove i.staged k,
                    opCount := i.opCount + 1,
                    updateCount := i.updateCount + 1 })).infos := by
              show aset s.infos U
                  ((fun i => { i with
                    staged := aremove i.staged k,
                    opCount := i.opCount + 1,
                    updateCount := i.updateCount + 1 })
                  (infoOf (setChain s k ({ v with deleter := U } :: rest)) U))
                = aset s.infos U
                  ((fun i => { i with
                    staged := aremove i.staged k,
                    opCount := i.opCount + 1,
                    updateCount := i.updateCount + 1 })
                  (infoOf s U))
              rw [infoOf_setChain]
            rw [h1]
            apply mem_infos_updateInfo hWF hP U _
            rw [isActive_iff] at hact ⊢
            rw [statusOf_updateInfo]
            rw [statusOf_consumeStaged, statusOf_setChain] at hact'
            exact hact'
  | commit U =>
    simp only [nextState] at hstep
    have hstep0 := hstep
    by_cases hcond1 : (!isActive s U || isWaiting s U) = true
    · rw [if_pos hcond1] at hstep; cases hstep
    rw [if_neg hcond1] at hstep
    by_cases hcond2 : (!(infoOf s U).staged.isEmpty) = true
    · rw [if_pos hcond2] at hstep; cases hstep
    rw [if_neg hcond2] at hstep
    have hs' : s' = terminate { s with commitSeq := s.commitSeq + 1 } U
        (.committed (s.commitSeq + 1)) := (Option.some.inj hstep).symm
    subst hs'
    have hTU : T ≠ U := by
      intro hh
      rw [isActive_iff] at hact
      have h2 : statusOf (terminate { s with commitSeq := s.commitSeq + 1 } U
          (.committed (s.commitSeq + 1))) T = .committed (s.commitSeq + 1) := by
        rw [statusOf_terminate, if_pos hh]
      rw [h2] at hact'
      cases hact'
    have hact0 : isActive s T = true := by
      rw [isActive_iff]
      rw [statusOf_terminate, if_neg hTU,
        statusOf_commitSeq_update] at hact'
      exact hact'
    have hmem : T ∈ akeys s.infos := hP T hact0
    show T ∈ akeys (aremove s.infos U)
    exact (mem_akeys_aremove).mpr ⟨hmem, hTU⟩
  | abort U =>
    simp only [nextState] at hstep
    have hstep0 := hstep
    by_cases hcond : (!isActive s U) = true
    · rw [if_pos hcond] at hstep; cases hstep
    rw [if_neg hcond] at hstep
    have hs' : s' = abortEffect s U := (Option.some.inj hstep).symm
    subst hs'
    have hTU : T ≠ U := by
      intro hh
      have h2 : statusOf (abortEffect s U) T = .aborted := by
        show statusOf (terminate (eraseTxEffects s U) U .aborted) T
          = .aborted
        rw [statusOf_terminate, if_pos hh]
      rw [h2] at hact'
      cases hact'
    have hact0 : isActive s T = true := by
      rw [isActive_iff]
      have h3 : statusOf (abortEffect s U) T = statusOf s T := by
        show statusOf (terminate (eraseTxEffects s U) U .aborted) T
          = statusOf s T
        rw [statusOf_terminate, if_neg hTU, statusOf_eraseTxEffects]
      rw [h3] at hact'
      exact hact'
    have hmem : T ∈ akeys s.infos := hP T hact0
    show T ∈ akeys (aremove s.infos U)
    exact (mem_akeys_aremove).mpr ⟨hmem, hTU⟩
  | timeoutAbort U =>
    simp only [nextState] at hstep
    have hstep0 := hstep
    by_cases hcond : (!isActive s U || !isWaiting s U) = true
    · rw [if_pos hcond] at hstep; cases hstep
    rw [if_neg hcond] at hstep
    have hs' : s' = abortEffect s U := (Option.some.inj hstep).symm
    subst hs'
    have hTU : T ≠ U := by
      intro hh
      have h2 : statusOf (abortEffect s U) T = .aborted := by
        show statusOf (terminate (eraseTxEffects s U) U .aborted) T
          = .aborted
        rw [statusOf_terminate, if_pos hh]
      rw [h2] at hact'
      cases hact'
    have hact0 : isActive s T = true := by
      rw [isActive_iff]
      have h3 : statusOf (abortEffect s U) T = statusOf s T := by
        show statusOf (terminate (eraseTxEffects s U) U .aborted) T
          = statusOf s T
        rw [statusOf_terminate, if_neg hTU, statusOf_eraseTxEffects]
      rw [h3] at hact'
      exact hact'
    have hmem : T ∈ akeys s.infos := hP T hact0
    show T ∈ akeys (aremove s.infos U)
    exact (mem_akeys_aremove).mpr ⟨hmem, hTU⟩
  | deadlockAbort U =>
    simp only [nextState] at hstep
    have hstep0 := hstep
    by_cases hcond : (!isActive s U || !victimOk s U) = true
    · rw [if_pos hcond] at hstep; cases hstep
    rw [if_neg hcond] at hstep
    have hs' : s' = abortEffect s U := (Option.some.inj hstep).symm
    subst hs'
    have hTU : T ≠ U := by
      intro hh
      have h2 : statusOf (abortEffect s U) T = .aborted := by
        show statusOf (terminate (eraseTxEffects s U) U .aborted) T
          = .aborted
        rw [statusOf_terminate, if_pos hh]
      rw [h2] at hact'
      cases hact'
    have hact0 : isActive s T = true := by
      rw [isActive_iff]
      have h3 : statusOf (abortEffect s U) T = statusOf s T := by
        show statusOf (terminate (eraseTxEffects s U) U .aborted) T
          = statusOf s T
        rw [statusOf_terminate, if_neg hTU, statusOf_eraseTxEffects]
      rw [h3] at hact'
      exact hact'
    have hmem : T ∈ akeys s.infos := hP T hact0
    show T ∈ akeys (aremove s.infos U)
    exact (mem_akeys_aremove).mpr ⟨hmem, hTU⟩
  | dropOutcome U =>
    simp only [nextState] at hstep
    have hstep0 := hstep
    split at hstep
    · split at hstep
      · have hs' : s' = clearStatus s U := (Option.some.inj hstep).symm
        subst hs'
        have hTU : T ≠ U := by
          intro hh
          rw [statusOf_clearStatus, if_pos hh] at hact'
          cases hact'
        have hact0 : isActive s T = true := by
          rw [isActive_iff]
          rwa [statusOf_clearStatus, if_neg hTU] at hact'
        exact hP T hact0
      · cases hstep
    · split at hstep
      · have hs' : s' = clearStatus s U := (Option.some.inj hstep).symm
        subst hs'
        have hTU : T ≠ U := by
          intro hh
          rw [statusOf_clearStatus, if_pos hh] at hact'
          cases hact'
        have hact0 : isActive s T = true := by
          rw [isActive_iff]
          rwa [statusOf_clearStatus, if_neg hTU] at hact'
        exact hP T hact0
      · cases hstep
    · cases hstep
  | beginCollectionRound =>
    simp only [nextState] at hstep
    have hstep0 := hstep
    have hs' : s' = { s with
        roundAborted := (akeys s.status).filter (fun x =>
          match statusOf s x with
          | .aborted => true
          | _ => false),
        passComplete := false } := (Option.some.inj hstep).symm
    subst hs'
    exact hP T hact
  | completeCollectionPass =>
    simp only [nextState] at hstep
    have hstep0 := hstep
    have hs' : s' = { s with passComplete := true } :=
      (Option.some.inj hstep).symm
    subst hs'
    exact hP T hact
  | recordDeferral U n =>
    simp only [nextState] at hstep
    have hstep0 := hstep
    split at hstep
    · have hs' : s' = { s with deferrals := s.deferrals ++ [(U, n)] } :=
        (Option.some.inj hstep).symm
      subst hs'
      exact hP T hact
    · cases hstep
  | issueTicket n =>
    simp only [nextState] at hstep
    have hstep0 := hstep
    split at hstep
    · have hs' : s' = { s with tickets := n :: s.tickets } :=
        (Option.some.inj hstep).symm
      subst hs'
      exact hP T hact
    · cases hstep
  | retireTicket n =>
    simp only [nextState] at hstep
    have hstep0 := hstep
    split at hstep
    · have hs' : s' = { s with
          tickets := s.tickets.filter (fun m => m != n) } :=
        (Option.some.inj hstep).symm
      subst hs'
      exact hP T hact
    · cases hstep

/-- In every reachable state, an active transaction has an
info entry. -/
theorem active_mem_infos {s : State} (hreach : Reachable s)
    {T : TxId} (hact : isActive s T = true) :
    T ∈ akeys s.infos := by
  obtain ⟨ls, h⟩ := hreach
  have key : ∀ (ls : List Label) (s₀ s : State),
      runFrom s₀ ls = some s → WellFormed s₀ →
      (∀ U, isActive s₀ U = true → U ∈ akeys s₀.infos) →
      ∀ U, isActive s U = true → U ∈ akeys s.infos := by
    intro ls
    induction ls with
    | nil =>
      intro s₀ s h hWF hP U hactU
      cases h
      exact hP U hactU
    | cons l ls ih =>
      intro s₀ s h hWF hP U hactU
      obtain ⟨s₁, hstep, hrun⟩ : ∃ s₁, nextState s₀ l = some s₁
          ∧ runFrom s₁ ls = some s := by
        by_cases hnl : ∃ s₁, nextState s₀ l = some s₁
        · obtain ⟨s₁, hstep⟩ := hnl
          have hr : runFrom s₀ (l :: ls) = runFrom s₁ ls := by
            simp [runFrom, hstep]
          rw [hr] at h
          exact ⟨s₁, hstep, h⟩
        · have hnone : nextState s₀ l = none := by
            cases h2 : nextState s₀ l with
            | none => rfl
            | some s₁ => exact absurd ⟨s₁, h2⟩ hnl
          simp [runFrom, hnone] at h
      have hP₁ : ∀ U, isActive s₁ U = true → U ∈ akeys s₁.infos :=
        fun U hactU => active_mem_infos_step hWF hP hstep hactU
      exact ih s₁ s hrun (wf_step_any hWF l hstep) hP₁ U hactU
  exact key ls initialState s h wellFormed_initial
    (fun U hactU => by
      rw [isActive_iff] at hactU
      have h0 : statusOf initialState U = .unknown := rfl
      rw [h0] at hactU
      cases hactU) T hact

/-! ### Group lemmas for the step preservation -/

/-- Steps of the form `s' = updateInfo s U g` with unchanged
facts (`get` with a staged value, `stage`, `stageDelete`,
and the counter-only part of `get`/`scan` is NOT here —
those append reads and are separate). -/
theorem traceInv_step_updateInfo {s : State} {ids : List (Key × List Nat)}
    {f : P1.Facts} (hI : TraceInv s ids f) (hreach : Reachable s)
    {l : Label} {s₁ : State} (hstep : nextState s l = some s₁)
    {U : TxId} {g : TxInfo → TxInfo} (hs₁ : s₁ = updateInfo s U g)
    (hgsnap : ∀ i, (g i).snapshot = i.snapshot)
    (hU : isActive s U = true)
    (hsf : P1.stepFacts s ids f l = (ids, f)) :
    TraceInv s₁ ids f := by
  subst hs₁
  have hUmem : U ∈ akeys s.infos := active_mem_infos hreach hU
  apply traceInv_frame hI hstep rfl rfl rfl rfl rfl rfl
  · intro k
    rfl
  · rfl
  · intro x
    exact snapshotOf_updateInfo s U g hgsnap x
  · rfl
  · rfl
  · intro x
    constructor
    · intro hx
      obtain ⟨i', hi'⟩ := exists_of_mem_akeys hx
      have hi'2 : (x, i') ∈ aset s.infos U (g (infoOf s U)) := hi'
      rw [mem_aset hI.1.infosNodup] at hi'2
      cases hi'2 with
      | inl h =>
        obtain ⟨rfl, -⟩ := h
        exact hUmem
      | inr h => exact mem_akeys_of_mem h.1
    · intro hx
      obtain ⟨i, hi⟩ := exists_of_mem_akeys hx
      by_cases hxU : x = U
      · subst hxU
        exact mem_akeys_of_mem (by
          show (x, g (infoOf s x)) ∈ aset s.infos x (g (infoOf s x))
          rw [mem_aset hI.1.infosNodup]
          exact Or.inl ⟨rfl, rfl⟩)
      · exact mem_akeys_of_mem (by
          show (x, i) ∈ aset s.infos U (g (infoOf s U))
          rw [mem_aset hI.1.infosNodup]
          exact Or.inr ⟨hi, hxU⟩)

/-- A `get` step that records a read: the state changes by
`updateInfo` only, and the facts gain one `mkRead` entry.
All invariant components are unaffected except the ones
mentioning `f.reads`, which no component does; the frame
lemma applies with the new facts record, whose relevant
fields agree with the old. -/
theorem traceInv_step_getNone {s : State} {ids : List (Key × List Nat)}
    {f : P1.Facts} (hI : TraceInv s ids f) (hreach : Reachable s)
    {l : Label} {s₁ : State} (hstep : nextState s l = some s₁)
    {U : TxId} {k : Key} {v : Value}
    (hs₁ : s₁ = updateInfo s U
      (fun i => { i with opCount := i.opCount + 1 }))
    (hU : isActive s U = true)
    (hsf : P1.stepFacts s ids f l
      = (ids, { f with reads := f.reads ++ [P1.mkRead s ids f U k] })) :
    TraceInv s₁ ids
      { f with reads := f.reads ++ [P1.mkRead s ids f U k] } := by
  subst hs₁
  have hUmem : U ∈ akeys s.infos := active_mem_infos hreach hU
  have hframe := traceInv_frame (s := s) (ids := ids) (f := f)
    (s' := updateInfo s U (fun i => { i with opCount := i.opCount + 1 }))
    (f' := { f with reads := f.reads ++ [P1.mkRead s ids f U k] })
    (ids' := ids) hI hstep rfl rfl rfl rfl rfl rfl
    (fun k => rfl) rfl
    (fun x => snapshotOf_updateInfo s U
      (fun i => { i with opCount := i.opCount + 1 }) (fun i => rfl) x) rfl rfl
    (fun x => by
      constructor
      · intro hx
        obtain ⟨i', hi'⟩ := exists_of_mem_akeys hx
        have hi'2 : (x, i') ∈ aset s.infos U
            ((fun i => { i with opCount := i.opCount + 1 }) (infoOf s U)) :=
          hi'
        rw [mem_aset hI.1.infosNodup] at hi'2
        cases hi'2 with
        | inl h =>
          obtain ⟨rfl, -⟩ := h
          exact hUmem
        | inr h => exact mem_akeys_of_mem h.1
      · intro hx
        obtain ⟨i, hi⟩ := exists_of_mem_akeys hx
        by_cases hxU : x = U
        · subst hxU
          exact mem_akeys_of_mem (by
            show (x, (fun i => { i with opCount := i.opCount + 1 })
                (infoOf s x))
              ∈ aset s.infos x
                ((fun i => { i with opCount := i.opCount + 1 })
                  (infoOf s x))
            rw [mem_aset hI.1.infosNodup]
            exact Or.inl ⟨rfl, rfl⟩)
        · exact mem_akeys_of_mem (by
            show (x, i) ∈ aset s.infos U
              ((fun i => { i with opCount := i.opCount + 1 }) (infoOf s U))
            rw [mem_aset hI.1.infosNodup]
            exact Or.inr ⟨hi, hxU⟩))
  exact hframe

/-- A `scan` step: state changes by `updateInfo` only; the
facts gain the filtered read entries and one scan record.
No invariant component mentions `reads` or `scans`. -/
theorem traceInv_step_scan {s : State} {ids : List (Key × List Nat)}
    {f : P1.Facts} (hI : TraceInv s ids f) (hreach : Reachable s)
    {l : Label} {s₁ : State} (hstep : nextState s l = some s₁)
    {U : TxId} {lo hi : Key} {result : List (Key × Value)}
    (hs₁ : s₁ = updateInfo s U
      (fun i => { i with opCount := i.opCount + 1 }))
    (hU : isActive s U = true)
    {f' : P1.Facts}
    (hf'cre : f'.creations = f.creations)
    (hf'marks : f'.marks = f.marks)
    (hf'com : f'.commits = f.commits)
    (hf'snaps : f'.snaps = f.snaps)
    (hf'next : f'.nextId = f.nextId)
    (hsf : P1.stepFacts s ids f l = (ids, f')) :
    TraceInv s₁ ids f' := by
  subst hs₁
  have hUmem : U ∈ akeys s.infos := active_mem_infos hreach hU
  apply traceInv_frame hI hstep rfl hf'cre hf'marks hf'com hf'snaps hf'next
  · intro k
    rfl
  · rfl
  · intro x
    exact snapshotOf_updateInfo s U
      (fun i => { i with opCount := i.opCount + 1 }) (fun i => rfl) x
  · rfl
  · rfl
  · intro x
    constructor
    · intro hx
      obtain ⟨i', hi'⟩ := exists_of_mem_akeys hx
      have hi'2 : (x, i') ∈ aset s.infos U
          ((fun i => { i with opCount := i.opCount + 1 }) (infoOf s U)) :=
        hi'
      rw [mem_aset hI.1.infosNodup] at hi'2
      cases hi'2 with
      | inl h =>
        obtain ⟨rfl, -⟩ := h
        exact hUmem
      | inr h => exact mem_akeys_of_mem h.1
    · intro hx
      obtain ⟨i, hi⟩ := exists_of_mem_akeys hx
      by_cases hxU : x = U
      · subst hxU
        exact mem_akeys_of_mem (by
          show (x, (fun i => { i with opCount := i.opCount + 1 })
              (infoOf s x))
            ∈ aset s.infos x
              ((fun i => { i with opCount := i.opCount + 1 }) (infoOf s x))
          rw [mem_aset hI.1.infosNodup]
          exact Or.inl ⟨rfl, rfl⟩)
      · exact mem_akeys_of_mem (by
          show (x, i) ∈ aset s.infos U
            ((fun i => { i with opCount := i.opCount + 1 }) (infoOf s U))
          rw [mem_aset hI.1.infosNodup]
          exact Or.inr ⟨hi, hxU⟩)

/-- The `begin` step: a fresh transaction (never begun
before, by the burned guard) becomes active, records its
snapshot, and touches nothing else. -/
theorem traceInv_step_begin {s : State} {ids : List (Key × List Nat)}
    {f : P1.Facts} (hI : TraceInv s ids f)
    {l : Label} {s₁ : State} (hstep : nextState s l = some s₁)
    {U : TxId}
    (hs₁ : s₁ = setInfo
      (setStatus { { s with registry := U :: s.registry } with
        burned := U :: s.burned } U .active)
      U ⟨s.commitSeq, [], 0, 0, 0⟩)
    (hnb : U ∉ s.burned) (hns : U ∉ akeys s.status)
    (hsf : P1.stepFacts s ids f l
      = (ids, { f with snaps := aset f.snaps U s.commitSeq })) :
    TraceInv s₁ ids
      { f with snaps := aset f.snaps U s.commitSeq } := by
  obtain ⟨hWF, hLock, hMirror, hCoh, hDd⟩ := hI
  obtain ⟨vals, hM1, hM2, hM3, hM4, hM5, hM6, hM7, hM8, hM9, hM10⟩ :=
    hMirror
  obtain ⟨hkndC, hkndS, hkndM, hC2, hC3, hC4, hC5, hC6, hC7, hC8,
    hC10⟩ := hCoh
  have hst : ∀ x, statusOf s₁ x
      = if x = U then .active else statusOf s x := by
    intro x
    rw [hs₁, statusOf_setInfo, statusOf_setStatus,
      statusOf_registry_burned_update]
  have hsnap : ∀ x, snapshotOf s₁ x
      = if x = U then s.commitSeq else snapshotOf s x := by
    intro x
    by_cases hx : x = U
    · rw [if_pos hx]
      show (infoOf s₁ x).snapshot = s.commitSeq
      rw [hs₁, infoOf_setInfo, if_pos hx]
    · rw [if_neg hx]
      show (infoOf s₁ x).snapshot = (infoOf s x).snapshot
      congr 1
      rw [hs₁, infoOf_setInfo, if_neg hx]
      rfl
  have hseq : s₁.commitSeq = s.commitSeq := by rw [hs₁]; rfl
  have hburned : ∀ x, x ∈ s₁.burned ↔ x = U ∨ x ∈ s.burned := by
    intro x
    rw [hs₁]
    exact List.mem_cons
  have hstatusmem : ∀ x, x ∈ akeys s₁.status
      ↔ x = U ∨ x ∈ akeys s.status := by
    intro x
    rw [hs₁]
    show x ∈ akeys (aset s.status U .active) ↔ _
    constructor
    · intro hx
      obtain ⟨st, hst'⟩ := exists_of_mem_akeys hx
      rw [mem_aset hWF.statusNodup] at hst'
      cases hst' with
      | inl h => exact Or.inl h.1
      | inr h => exact Or.inr (mem_akeys_of_mem h.1)
    · intro hx
      cases hx with
      | inl h =>
        subst h
        exact mem_akeys_of_mem (by
          rw [mem_aset hWF.statusNodup]
          exact Or.inl ⟨rfl, rfl⟩)
      | inr h =>
        obtain ⟨st, hst'⟩ := exists_of_mem_akeys h
        exact mem_akeys_of_mem (by
          rw [mem_aset hWF.statusNodup]
          exact Or.inr ⟨hst', fun hh => by
            rw [hh] at hst'
            exact hns (mem_akeys_of_mem hst')⟩)
  refine ⟨wf_step_any hWF l hstep, lockInv_step hWF hLock l hstep,
    ⟨vals, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨hkndC, nodup_akeys_aset _ hkndS, hkndM, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩, ?_⟩
  · -- M1: chains unchanged.
    intro k
    rw [hs₁]
    show chainOf s k = (P1.chainIds ids k).map (versionOfId f vals)
    exact hM1 k
  · -- M2: id bounds unchanged.
    intro k id hid
    exact hM2 k id hid
  · -- M3: creation records unchanged.
    intro e he
    exact hM3 e he
  · -- M4: marks unchanged.
    intro p hp
    exact hM4 p hp
  · -- M5: the beginner has no creations (burned guard).
    intro e he
    have haU : e.2.2 ≠ U := fun hh =>
      hnb (hh ▸ (hM8 e he).2)
    cases hM5 e he with
    | inl h => exact Or.inl h
    | inr h =>
      cases h with
      | inl h =>
        refine Or.inr (Or.inl ?_)
        rw [hst, if_neg haU]
        exact h
      | inr h =>
        refine Or.inr (Or.inr ⟨?_, h.2⟩)
        intro hm
        cases (hstatusmem e.2.2).mp hm with
        | inl h' => exact haU h'
        | inr h' => exact h.1 h'
  · -- M6: descending chains unchanged.
    exact hM6
  · -- M7: creation order unchanged.
    exact hM7
  · -- M8: creators are burned in the new list too.
    intro e he
    obtain ⟨h1, h2⟩ := hM8 e he
    exact ⟨h1, (hburned e.2.2).mpr (Or.inr h2)⟩
  · -- M9: id uniqueness unchanged.
    exact hM9
  · -- M10: chain nodup unchanged.
    exact hM10
  · -- C2: committed statuses are the old ones.
    intro T c h
    rw [hst] at h
    by_cases hTU : T = U
    · rw [if_pos hTU] at h
      cases h
    · rw [if_neg hTU] at h
      exact hC2 T c h
  · -- C3: entries still match statuses.
    intro T c h
    by_cases hTU : T = U
    · exact (hnb (hTU ▸ hC10 T c h)).elim
    · cases hC3 T c h with
      | inl h =>
        refine Or.inl ?_
        rw [hst, if_neg hTU]
        exact h
      | inr h =>
        refine Or.inr ?_
        intro hm
        cases (hstatusmem T).mp hm with
        | inl h' => exact hTU h'
        | inr h' => exact h h'
  · -- C4: dropped entries stay below every live snapshot.
    intro T c h hna
    have hTU : T ≠ U := fun hh =>
      hna (by rw [hh]; exact (hstatusmem U).mpr (Or.inl rfl))
    have hna' : T ∉ akeys s.status := fun hm =>
      hna ((hstatusmem T).mpr (Or.inr hm))
    obtain ⟨h1, h2⟩ := hC4 T c h hna'
    refine ⟨by rwa [hseq], ?_⟩
    intro W hW
    rw [isActive_iff, hst] at hW
    by_cases hWU : W = U
    · subst hWU
      rw [hsnap, if_pos rfl]
      exact h1
    · rw [if_neg hWU] at hW
      rw [hsnap, if_neg hWU]
      exact h2 W (isActive_iff.mpr hW)
  · -- C5: snapshot entries.
    intro T n h
    have h : alookup (aset f.snaps U s.commitSeq) T = some n := h
    by_cases hTU : T = U
    · rw [← hTU] at h
      rw [alookup_aset_self] at h
      have hn : n = s.commitSeq := (Option.some.inj h).symm
      refine ⟨?_, ?_, (hburned T).mpr (Or.inl hTU)⟩
      · exact Nat.le_of_eq (by rw [hn, hseq])
      · intro _
        rw [hsnap, if_pos hTU, hn]
    · have h' : alookup f.snaps T = some n := by
        rwa [alookup_aset_of_ne _ _ hTU] at h
      obtain ⟨h1, h2, h3⟩ := hC5 T n h'
      refine ⟨by rwa [hseq], ?_,
        (hburned T).mpr (Or.inr h3)⟩
      intro hm
      have hm' : T ∈ akeys s.infos := by
        rw [hs₁] at hm
        obtain ⟨i, hi⟩ := exists_of_mem_akeys hm
        have hi2 : (T, i) ∈ aset s.infos U
            ⟨s.commitSeq, [], 0, 0, 0⟩ := hi
        rw [mem_aset hWF.infosNodup] at hi2
        cases hi2 with
        | inl h => exact absurd h.1 hTU
        | inr h => exact mem_akeys_of_mem h.1
      rw [hsnap, if_neg hTU]
      exact h2 hm'
  · -- C6: active transactions have their snapshot recorded.
    intro T hact
    rw [isActive_iff, hst] at hact
    by_cases hTU : T = U
    · have h2 : alookup (aset f.snaps U s.commitSeq) T
          = some s.commitSeq := by
        rw [hTU]
        exact alookup_aset_self _ _ _
      show alookup (aset f.snaps U s.commitSeq) T
        = some (snapshotOf s₁ T)
      rw [hsnap, if_pos hTU]
      exact h2
    · rw [if_neg hTU] at hact
      have h' := hC6 T (isActive_iff.mpr hact)
      show alookup (aset f.snaps U s.commitSeq) T
        = some (snapshotOf s₁ T)
      rw [alookup_aset_of_ne _ _ hTU, hsnap, if_neg hTU]
      exact h'
  · -- C7: aborted statuses have no commit entry.
    intro T h
    rw [hst] at h
    by_cases hTU : T = U
    · rw [if_pos hTU] at h
      cases h
    · rw [if_neg hTU] at h
      exact hC7 T h
  · -- C8: entries are bounded by the new commit sequence.
    intro T c h
    have h' := hC8 T c h
    rwa [hseq]
  · -- C10: entry owners are burned in the new list too.
    intro T c h
    exact (hburned T).mpr (Or.inr (hC10 T c h))
  · -- Dd: earlier creators stay finished.
    intro e₂ he₂ e₁ he₁ hkey hlt hne
    have haU : e₁.2.2 ≠ U := fun hh =>
      hnb (hh ▸ (hM8 e₁ he₁).2)
    cases hDd e₂ he₂ e₁ he₁ hkey hlt hne with
    | inl h => exact Or.inl h
    | inr h =>
      refine Or.inr ⟨h.1, ?_, (hburned e₁.2.2).mpr (Or.inr h.2.2)⟩
      rw [hst, if_neg haU]
      exact h.2.1

/-- The `commit` step: the committer's status becomes
`.committed (commitSeq + 1)`, its commit entry is recorded
with that csn, and it leaves the info table. -/
theorem traceInv_step_commit {s : State} {ids : List (Key × List Nat)}
    {f : P1.Facts} (hI : TraceInv s ids f)
    {l : Label} {s₁ : State} (hstep : nextState s l = some s₁)
    {U : TxId}
    (hs₁ : s₁ = terminate { s with commitSeq := s.commitSeq + 1 } U
      (.committed (s.commitSeq + 1)))
    (hact : isActive s U = true)
    (hsf : P1.stepFacts s ids f l
      = (ids, { f with commits := aset f.commits U (s.commitSeq + 1) })) :
    TraceInv s₁ ids
      { f with commits := aset f.commits U (s.commitSeq + 1) } := by
  obtain ⟨hWF, hLock, hMirror, hCoh, hDd⟩ := hI
  obtain ⟨vals, hM1, hM2, hM3, hM4, hM5, hM6, hM7, hM8, hM9, hM10⟩ :=
    hMirror
  obtain ⟨hkndC, hkndS, hkndM, hC2, hC3, hC4, hC5, hC6, hC7, hC8,
    hC10⟩ := hCoh
  have hUst : statusOf s U = .active := isActive_iff.mp hact
  have hUmem : U ∈ akeys s.status := by
    by_cases hm : U ∈ akeys s.status
    · exact hm
    · exfalso
      have hnone : alookup s.status U = none := by
        apply alookup_eq_none_of_forall_ne
        intro p hp hpu
        exact hm (hpu ▸ mem_akeys_of_mem hp)
      have hunk : statusOf s U = .unknown := by
        show (alookup s.status U).getD .unknown = .unknown
        rw [hnone]
        rfl
      rw [hunk] at hUst
      cases hUst
  have hst : ∀ x, statusOf s₁ x
      = if x = U then .committed (s.commitSeq + 1)
        else statusOf s x := by
    intro x
    rw [hs₁, statusOf_terminate, statusOf_commitSeq_update]
  have hsnap : ∀ x, x ≠ U → snapshotOf s₁ x = snapshotOf s x := by
    intro x hx
    show (infoOf s₁ x).snapshot = (infoOf s x).snapshot
    congr 1
    rw [hs₁]
    exact infoOf_terminate_of_ne _ _ _ hx
  have hseq : s₁.commitSeq = s.commitSeq + 1 := by rw [hs₁]; rfl
  have hburned : s₁.burned = s.burned := by rw [hs₁]; rfl
  have hstatusmem : ∀ x, x ∈ akeys s₁.status
      ↔ x ∈ akeys s.status := by
    intro x
    constructor
    · intro hx
      rw [hs₁] at hx
      obtain ⟨st, hst'⟩ := exists_of_mem_akeys hx
      have hst'2 : (x, st) ∈ aset s.status U
          (.committed (s.commitSeq + 1)) := hst'
      rw [mem_aset hWF.statusNodup] at hst'2
      cases hst'2 with
      | inl h =>
        obtain ⟨rfl, -⟩ := h
        exact hUmem
      | inr h => exact mem_akeys_of_mem h.1
    · intro hx
      rw [hs₁]
      obtain ⟨st, hst'⟩ := exists_of_mem_akeys hx
      by_cases hxU : x = U
      · exact mem_akeys_of_mem (by
          show (x, .committed (s.commitSeq + 1))
            ∈ aset s.status U (.committed (s.commitSeq + 1))
          rw [mem_aset hWF.statusNodup]
          exact Or.inl ⟨hxU, rfl⟩)
      · exact mem_akeys_of_mem (by
          show (x, st) ∈ aset s.status U
            (.committed (s.commitSeq + 1))
          rw [mem_aset hWF.statusNodup]
          exact Or.inr ⟨hst', hxU⟩)
  have hcomlist : ∀ a, a ∈ P1.committedList
        { f with commits := aset f.commits U (s.commitSeq + 1) }
      ↔ a = U ∨ a ∈ P1.committedList f := by
    intro a
    show a ∈ (aset f.commits U (s.commitSeq + 1)).map Prod.fst
      ↔ a = U ∨ a ∈ f.commits.map Prod.fst
    rw [List.mem_map, List.mem_map]
    constructor
    · intro h
      obtain ⟨⟨a', b⟩, hp, hpa⟩ := h
      rw [mem_aset hkndC] at hp
      cases hp with
      | inl h =>
        obtain ⟨h1, -⟩ := h
        exact Or.inl (hpa.symm.trans h1)
      | inr h =>
        exact Or.inr ⟨⟨a', b⟩, h.1, hpa⟩
    · intro h
      cases h with
      | inl h =>
        exact ⟨⟨U, s.commitSeq + 1⟩, by
          rw [mem_aset hkndC]
          exact Or.inl ⟨rfl, rfl⟩, h.symm⟩
      | inr h =>
        obtain ⟨⟨a', b⟩, hp, hpa⟩ := h
        refine ⟨⟨a', b⟩, ?_, hpa⟩
        rw [mem_aset hkndC]
        refine Or.inr ⟨hp, fun hh => ?_⟩
        have hlook : alookup f.commits U = some b := by
          have h1 : alookup f.commits a' = some b :=
            alookup_of_mem hkndC hp
          rwa [hh] at h1
        cases hC3 U b hlook with
        | inl h => rw [hUst] at h; cases h
        | inr h => exact h hUmem
  refine ⟨wf_step_any hWF l hstep, lockInv_step hWF hLock l hstep,
    ⟨vals, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨nodup_akeys_aset _ hkndC, hkndS, hkndM, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩, ?_⟩
  · -- M1: chains unchanged.
    intro k
    rw [hs₁]
    show chainOf s k = (P1.chainIds ids k).map (versionOfId f vals)
    exact hM1 k
  · -- M2.
    intro k id hid
    exact hM2 k id hid
  · -- M3.
    intro e he
    exact hM3 e he
  · -- M4.
    intro p hp
    exact hM4 p hp
  · -- M5: the committer's versions are in their chains.
    intro e he
    have hst' : ∀ x, x ≠ U → statusOf s₁ x = statusOf s x := by
      intro x hx
      rw [hst, if_neg hx]
    cases hM5 e he with
    | inl h => exact Or.inl h
    | inr h =>
      cases h with
      | inl h =>
        have haU : e.2.2 ≠ U := by
          intro hh
          rw [hh, hUst] at h
          cases h
        refine Or.inr (Or.inl ?_)
        rw [hst' e.2.2 haU]
        exact h
      | inr h =>
        have haU : e.2.2 ≠ U := by
          intro hh
          exact h.1 (hh ▸ hUmem)
        refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · intro hm
          exact h.1 ((hstatusmem e.2.2).mp hm)
        · intro hm
          cases (hcomlist e.2.2).mp hm with
          | inl h' => exact haU h'
          | inr h' => exact h.2 h'
  · exact hM6
  · exact hM7
  · -- M8: burned list unchanged.
    intro e he
    obtain ⟨h1, h2⟩ := hM8 e he
    exact ⟨h1, hburned ▸ h2⟩
  · exact hM9
  · exact hM10
  · -- C2.
    intro T c h
    rw [hst] at h
    by_cases hTU : T = U
    · rw [if_pos hTU] at h
      have hc : s.commitSeq + 1 = c := by injection h
      subst hc
      show alookup (aset f.commits U (s.commitSeq + 1)) T
        = some (s.commitSeq + 1)
      rw [← hTU]
      exact alookup_aset_self _ _ _
    · rw [if_neg hTU] at h
      have h' := hC2 T c h
      show alookup (aset f.commits U (s.commitSeq + 1)) T = some c
      rwa [alookup_aset_of_ne _ _ hTU]
  · -- C3.
    intro T c h
    have h : alookup (aset f.commits U (s.commitSeq + 1)) T
      = some c := h
    by_cases hTU : T = U
    · rw [← hTU, alookup_aset_self] at h
      have hc : s.commitSeq + 1 = c := Option.some.inj h
      subst hc
      refine Or.inl ?_
      rw [hst, if_pos hTU]
    · have h' : alookup f.commits T = some c := by
        rwa [alookup_aset_of_ne _ _ hTU] at h
      cases hC3 T c h' with
      | inl h =>
        refine Or.inl ?_
        rw [hst, if_neg hTU]
        exact h
      | inr h =>
        refine Or.inr ?_
        intro hm
        exact h ((hstatusmem T).mp hm)
  · -- C4.
    intro T c h hna
    have h : alookup (aset f.commits U (s.commitSeq + 1)) T
      = some c := h
    have hTU : T ≠ U := fun hh =>
      hna (by rw [hh]; exact (hstatusmem U).mpr hUmem)
    have h' : alookup f.commits T = some c := by
      rwa [alookup_aset_of_ne _ _ hTU] at h
    have hna' : T ∉ akeys s.status := fun hm =>
      hna ((hstatusmem T).mpr hm)
    obtain ⟨h1, h2⟩ := hC4 T c h' hna'
    refine ⟨by rw [hseq]; exact Nat.le_succ_of_le h1, ?_⟩
    intro W hW
    rw [isActive_iff, hst] at hW
    have hWU : W ≠ U := by
      intro hh
      rw [hh, if_pos rfl] at hW
      cases hW
    rw [if_neg hWU] at hW
    rw [hsnap W hWU]
    exact h2 W (isActive_iff.mpr hW)
  · -- C5.
    intro T n h
    obtain ⟨h1, h2, h3⟩ := hC5 T n h
    refine ⟨by rw [hseq]; exact Nat.le_succ_of_le h1, ?_,
      hburned ▸ h3⟩
    intro hm
    rw [hs₁] at hm
    have hm2 : T ∈ akeys s.infos ∧ T ≠ U := by
      have hm3 : T ∈ akeys (aremove s.infos U) := hm
      exact (mem_akeys_aremove).mp hm3
    rw [hsnap T hm2.2]
    exact h2 hm2.1
  · -- C6.
    intro T hact
    rw [isActive_iff, hst] at hact
    have hTU : T ≠ U := by
      intro hh
      rw [hh, if_pos rfl] at hact
      cases hact
    rw [if_neg hTU] at hact
    have h' := hC6 T (isActive_iff.mpr hact)
    rw [hsnap T hTU]
    exact h'
  · -- C7.
    intro T h
    rw [hst] at h
    by_cases hTU : T = U
    · rw [if_pos hTU] at h
      cases h
    · rw [if_neg hTU] at h
      have h' := hC7 T h
      intro hm
      cases (hcomlist T).mp hm with
      | inl h'' => exact hTU h''
      | inr h'' => exact h' h''
  · -- C8.
    intro T c h
    have h : alookup (aset f.commits U (s.commitSeq + 1)) T
      = some c := h
    by_cases hTU : T = U
    · rw [← hTU, alookup_aset_self] at h
      have hc : s.commitSeq + 1 = c := Option.some.inj h
      exact Nat.le_of_eq (by rw [hseq, ← hc])
    · have h' : alookup f.commits T = some c := by
        rwa [alookup_aset_of_ne _ _ hTU] at h
      have h'' := hC8 T c h'
      rw [hseq]
      exact Nat.le_succ_of_le h''
  · -- C10.
    intro T c h
    have h : alookup (aset f.commits U (s.commitSeq + 1)) T
      = some c := h
    by_cases hTU : T = U
    · subst hTU
      exact hburned ▸ mem_burned_of_active hWF hact
    · have h' : alookup f.commits T = some c := by
        rwa [alookup_aset_of_ne _ _ hTU] at h
      exact hburned ▸ hC10 T c h'
  · -- Dd.
    intro e₂ he₂ e₁ he₁ hkey hlt hne
    by_cases haU : e₁.2.2 = U
    · refine Or.inl ⟨s.commitSeq + 1, ?_⟩
      show alookup (aset f.commits U (s.commitSeq + 1)) e₁.2.2
        = some (s.commitSeq + 1)
      rw [haU]
      exact alookup_aset_self _ _ _
    · cases hDd e₂ he₂ e₁ he₁ hkey hlt hne with
      | inl h =>
        obtain ⟨c, hc⟩ := h
        refine Or.inl ⟨c, ?_⟩
        show alookup (aset f.commits U (s.commitSeq + 1)) e₁.2.2
          = some c
        rwa [alookup_aset_of_ne _ _ haU]
      | inr h =>
        refine Or.inr ⟨?_, ?_, hburned ▸ h.2.2⟩
        · intro hm
          cases (hcomlist e₁.2.2).mp hm with
          | inl h' => exact haU h'
          | inr h' => exact h.1 h'
        · rw [hst, if_neg haU]
          exact h.2.1

/-- The keys of a filtered association list are a sublist
of the keys of the original list. -/
theorem akeys_filter_sublist {α β : Type} (q : α × β → Bool)
    (l : List (α × β)) :
    (akeys (l.filter q)).Sublist (akeys l) := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons p t ih =>
    rw [List.filter_cons]
    by_cases hq : q p = true
    · rw [if_pos hq]
      show (p.1 :: akeys (t.filter q)).Sublist (p.1 :: akeys t)
      exact List.Sublist.cons_cons _ ih
    · rw [if_neg hq]
      show (akeys (t.filter q)).Sublist (p.1 :: akeys t)
      exact List.Sublist.cons _ ih

/-- Pointwise: filtering a chain by the abort filterMap
(the creator's versions drop, its deleter marks clear)
corresponds to filtering the id list by creator and
re-reading versions in the erased facts. -/
theorem filterMap_versionOfId_erase {f : P1.Facts}
    (hnd : (akeys f.marks).Nodup) (U : TxId)
    (vals : Nat → Value) (l : List Nat) :
    (l.map (versionOfId f vals)).filterMap (fun v =>
        if v.creator = U then none
        else some (if v.deleter = U then { v with deleter := 0 }
          else v))
    = (l.filter (fun id => P1.creOf f id != U)).map
        (versionOfId (P1.eraseFacts [] f U).2 vals) := by
  have hcre : ∀ id, P1.creOf (P1.eraseFacts [] f U).2 id
      = P1.creOf f id := fun id => rfl
  have hvid : ∀ id, versionOfId (P1.eraseFacts [] f U).2 vals id
      = ⟨P1.creOf f id, P1.delOf (P1.eraseFacts [] f U).2 id,
        vals id⟩ := fun id => rfl
  induction l with
  | nil => rfl
  | cons id l ih =>
    rw [List.map_cons, List.filterMap_cons, List.filter_cons, ih]
    by_cases hc : P1.creOf f id = U
    · have hc' : (versionOfId f vals id).creator = U := hc
      have hf : (P1.creOf f id != U) = false := by simp [hc]
      rw [if_pos hc', hf]
      rfl
    · have hc' : ¬ (versionOfId f vals id).creator = U := hc
      have hf : (P1.creOf f id != U) = true := by simp [hc]
      by_cases hd : P1.delOf f id = U
      · have hd' : (versionOfId f vals id).deleter = U := hd
        have hdel : P1.delOf (P1.eraseFacts [] f U).2 id = 0 := by
          rw [delOf_eraseFacts f hnd]
          exact if_pos (Or.inr hd)
        rw [if_neg hc', if_pos hd', hf, if_pos rfl, List.map_cons,
          hvid, hdel]
        rfl
      · have hd' : ¬ (versionOfId f vals id).deleter = U := hd
        have hdel : P1.delOf (P1.eraseFacts [] f U).2 id
            = P1.delOf f id := by
          rw [delOf_eraseFacts f hnd]
          exact if_neg (fun h => Or.elim h hc hd)
        rw [if_neg hc', if_neg hd', hf, if_pos rfl, List.map_cons,
          hvid, hdel]
        rfl

/-- The abort steps (`abort`, `timeoutAbort`,
`deadlockAbort`): the aborting transaction's versions are
erased from the chains and the id mirror, its marks are
dropped, and its status becomes `.aborted`. -/
theorem traceInv_step_abort {s : State} {ids : List (Key × List Nat)}
    {f : P1.Facts} (hI : TraceInv s ids f)
    {l : Label} {s₁ : State} (hstep : nextState s l = some s₁)
    {U : TxId}
    (hs₁ : s₁ = abortEffect s U)
    (hact : isActive s U = true)
    (hsf : P1.stepFacts s ids f l = P1.eraseFacts ids f U) :
    TraceInv s₁ (P1.eraseFacts ids f U).1
      (P1.eraseFacts ids f U).2 := by
  obtain ⟨hWF, hLock, hMirror, hCoh, hDd⟩ := hI
  obtain ⟨vals, hM1, hM2, hM3, hM4, hM5, hM6, hM7, hM8, hM9, hM10⟩ :=
    hMirror
  obtain ⟨hkndC, hkndS, hkndM, hC2, hC3, hC4, hC5, hC6, hC7, hC8,
    hC10⟩ := hCoh
  have hUst : statusOf s U = .active := isActive_iff.mp hact
  have hUmem : U ∈ akeys s.status := by
    by_cases hm : U ∈ akeys s.status
    · exact hm
    · exfalso
      have hnone : alookup s.status U = none := by
        apply alookup_eq_none_of_forall_ne
        intro p hp hpu
        exact hm (hpu ▸ mem_akeys_of_mem hp)
      have hunk : statusOf s U = .unknown := by
        show (alookup s.status U).getD .unknown = .unknown
        rw [hnone]
        rfl
      rw [hunk] at hUst
      cases hUst
  have hst : ∀ x, statusOf s₁ x
      = if x = U then .aborted else statusOf s x := by
    intro x
    rw [hs₁]
    show statusOf (terminate (eraseTxEffects s U) U .aborted) x
      = if x = U then .aborted else statusOf s x
    rw [statusOf_terminate, statusOf_eraseTxEffects]
  have hsnap : ∀ x, x ≠ U → snapshotOf s₁ x = snapshotOf s x := by
    intro x hx
    show (infoOf s₁ x).snapshot = (infoOf s x).snapshot
    congr 1
    rw [hs₁]
    show infoOf (terminate (eraseTxEffects s U) U .aborted) x
      = infoOf s x
    rw [infoOf_terminate_of_ne _ _ _ hx, infoOf_eraseTxEffects]
  have hseq : s₁.commitSeq = s.commitSeq := by
    rw [hs₁]
    rfl
  have hburned : s₁.burned = s.burned := by
    rw [hs₁]
    rfl
  have hstatusmem : ∀ x, x ∈ akeys s₁.status
      ↔ x = U ∨ x ∈ akeys s.status := by
    intro x
    rw [hs₁]
    show x ∈ akeys (aset s.status U .aborted)
      ↔ x = U ∨ x ∈ akeys s.status
    constructor
    · intro hx
      obtain ⟨st, hst'⟩ := exists_of_mem_akeys hx
      rw [mem_aset hWF.statusNodup] at hst'
      cases hst' with
      | inl h => exact Or.inl h.1
      | inr h => exact Or.inr (mem_akeys_of_mem h.1)
    · intro hx
      cases hx with
      | inl h =>
        subst h
        exact mem_akeys_of_mem (by
          rw [mem_aset hWF.statusNodup]
          exact Or.inl ⟨rfl, rfl⟩)
      | inr h =>
        obtain ⟨st, hst'⟩ := exists_of_mem_akeys h
        by_cases hxU : x = U
        · subst hxU
          exact mem_akeys_of_mem (by
            rw [mem_aset hWF.statusNodup]
            exact Or.inl ⟨rfl, rfl⟩)
        · exact mem_akeys_of_mem (by
            rw [mem_aset hWF.statusNodup]
            exact Or.inr ⟨hst', hxU⟩)
  have hfeq : (P1.eraseFacts ids f U).2 = (P1.eraseFacts [] f U).2 :=
    rfl
  refine ⟨wf_step_any hWF l hstep, lockInv_step hWF hLock l hstep,
    ⟨vals, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨hkndC, hkndS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- M1: chains are the abort-filtered chains.
    intro k
    rw [hs₁]
    show chainOf (abortEffect s U) k
      = (P1.chainIds (P1.eraseFacts ids f U).1 k).map
          (versionOfId (P1.eraseFacts ids f U).2 vals)
    have e1 : chainOf (abortEffect s U) k
        = (chainOf s k).filterMap (fun v =>
            if v.creator = U then none
            else some (if v.deleter = U then { v with deleter := 0 }
              else v)) := by
      show chainOf (eraseTxEffects s U) k = _
      exact chainOf_eraseTxEffects s hWF.contentNodup U k
    rw [e1, hM1 k, filterMap_versionOfId_erase hkndM,
      chainIds_eraseFacts, hfeq]
  · -- M2: remaining ids keep their creation records.
    intro k id hid
    rw [chainIds_eraseFacts] at hid
    have hid2 : id ∈ P1.chainIds ids k ∧ (P1.creOf f id != U) = true :=
      List.mem_filter.mp hid
    have h := hM2 k id hid2.1
    refine ⟨?_, h.2⟩
    have hcre : P1.creOf (P1.eraseFacts ids f U).2 id
        = P1.creOf f id := rfl
    rw [hcre]
    exact h.1
  · -- M3: creations unchanged.
    intro e he
    exact hM3 e he
  · -- M4: surviving marks still point into the chains.
    intro p hp
    have hp2 : p ∈ (P1.eraseFacts ids f U).2.marks := hp
    have hpf : p ∈ f.marks.filter
        (fun p => p.2 != U && P1.creOf f p.1 != U) := hp2
    obtain ⟨hpm, hcond⟩ := List.mem_filter.mp hpf
    have h4 := hM4 p hpm
    refine ⟨h4.1, ?_⟩
    obtain ⟨k, hk⟩ := h4.2
    refine ⟨k, ?_⟩
    rw [chainIds_eraseFacts]
    refine List.mem_filter.mpr ⟨hk, ?_⟩
    have h2 : (p.2 != U) = true ∧ (P1.creOf f p.1 != U) = true := by
      simpa using hcond
    exact h2.2
  · -- M5.
    intro e he
    have hcre : P1.creOf f e.1 = e.2.2 := (hM3 e he).2.1
    by_cases heU : e.2.2 = U
    · refine Or.inr (Or.inl ?_)
      rw [hst, if_pos heU]
    · cases hM5 e he with
      | inl h =>
        refine Or.inl ?_
        rw [chainIds_eraseFacts]
        refine List.mem_filter.mpr ⟨h, ?_⟩
        rw [hcre]
        simp [heU]
      | inr h =>
        cases h with
        | inl h =>
          refine Or.inr (Or.inl ?_)
          rw [hst, if_neg heU]
          exact h
        | inr h =>
          refine Or.inr (Or.inr ⟨?_, h.2⟩)
          intro hm
          cases (hstatusmem e.2.2).mp hm with
          | inl h' => exact heU h'
          | inr h' => exact h.1 h'
  · -- M6: filtered chains stay descending.
    intro k
    rw [chainIds_eraseFacts]
    exact List.Pairwise.filter _ (hM6 k)
  · exact hM7
  · -- M8.
    intro e he
    obtain ⟨h1, h2⟩ := hM8 e he
    exact ⟨h1, hburned ▸ h2⟩
  · exact hM9
  · -- M10: filtered chains stay nodup.
    intro k
    rw [chainIds_eraseFacts]
    exact (hM10 k).sublist List.filter_sublist
  · -- kndM: marks nodup after filtering.
    show (akeys (f.marks.filter
      (fun p => p.2 != U && P1.creOf f p.1 != U))).Nodup
    exact hkndM.sublist (akeys_filter_sublist _ _)
  · -- C2.
    intro T c h
    rw [hst] at h
    by_cases hTU : T = U
    · rw [if_pos hTU] at h
      cases h
    · rw [if_neg hTU] at h
      exact hC2 T c h
  · -- C3.
    intro T c h
    by_cases hTU : T = U
    · exfalso
      cases hC3 T c h with
      | inl h => rw [hTU, hUst] at h; cases h
      | inr h => exact h (hTU.symm ▸ hUmem)
    · cases hC3 T c h with
      | inl h =>
        refine Or.inl ?_
        rw [hst, if_neg hTU]
        exact h
      | inr h =>
        refine Or.inr ?_
        intro hm
        cases (hstatusmem T).mp hm with
        | inl h' => exact hTU h'
        | inr h' => exact h h'
  · -- C4.
    intro T c h hna
    have hTU : T ≠ U := fun hh =>
      hna ((hstatusmem T).mpr (Or.inl hh))
    have hna' : T ∉ akeys s.status := fun hm =>
      hna ((hstatusmem T).mpr (Or.inr hm))
    obtain ⟨h1, h2⟩ := hC4 T c h hna'
    refine ⟨by rwa [hseq], ?_⟩
    intro W hW
    rw [isActive_iff, hst] at hW
    have hWU : W ≠ U := by
      intro hh
      rw [hh, if_pos rfl] at hW
      cases hW
    rw [if_neg hWU] at hW
    rw [hsnap W hWU]
    exact h2 W (isActive_iff.mpr hW)
  · -- C5.
    intro T n h
    obtain ⟨h1, h2, h3⟩ := hC5 T n h
    refine ⟨by rwa [hseq], ?_, hburned ▸ h3⟩
    intro hm
    rw [hs₁] at hm
    have hm2 : T ∈ akeys s.infos ∧ T ≠ U := by
      have hm3 : T ∈ akeys (aremove s.infos U) := hm
      exact (mem_akeys_aremove).mp hm3
    rw [hsnap T hm2.2]
    exact h2 hm2.1
  · -- C6.
    intro T hact
    rw [isActive_iff, hst] at hact
    have hTU : T ≠ U := by
      intro hh
      rw [hh, if_pos rfl] at hact
      cases hact
    rw [if_neg hTU] at hact
    have h' := hC6 T (isActive_iff.mpr hact)
    rw [hsnap T hTU]
    exact h'
  · -- C7.
    intro T h
    by_cases hTU : T = U
    · intro hm
      obtain ⟨c, hc⟩ : ∃ c, (T, c) ∈ f.commits :=
        mem_committedList.mp hm
      have hc : alookup f.commits T = some c :=
        alookup_of_mem hkndC hc
      cases hC3 T c hc with
      | inl h' => rw [hTU, hUst] at h'; cases h'
      | inr h' => exact h' (hTU.symm ▸ hUmem)
    · rw [hst, if_neg hTU] at h
      exact hC7 T h
  · -- C8.
    intro T c h
    have h' := hC8 T c h
    rwa [hseq]
  · -- C10.
    intro T c h
    exact hburned ▸ hC10 T c h
  · -- Dd.
    intro e₂ he₂ e₁ he₁ hkey hlt hne
    cases hDd e₂ he₂ e₁ he₁ hkey hlt hne with
    | inl h => exact Or.inl h
    | inr h =>
      refine Or.inr ⟨h.1, ?_, hburned ▸ h.2.2⟩
      by_cases haU : e₁.2.2 = U
      · rw [hst, if_pos haU]
        intro hh
        cases hh
      · rw [hst, if_neg haU]
        exact h.2.1

/-- The horizon never exceeds the commit sequence. -/
theorem horizon_le_commitSeq (s : State) : horizon s ≤ s.commitSeq := by
  show s.registry.foldl (fun acc T => min acc (snapshotOf s T))
    s.commitSeq ≤ s.commitSeq
  have key : ∀ (l : List TxId) (init : Nat),
      l.foldl (fun acc T => min acc (snapshotOf s T)) init ≤ init := by
    intro l
    induction l with
    | nil => intro init; exact Nat.le_refl _
    | cons T t ih =>
      intro init
      show (t.foldl (fun acc T => min acc (snapshotOf s T))
        (min init (snapshotOf s T))) ≤ init
      exact Nat.le_trans (ih _) (Nat.min_le_left _ _)
  exact key _ _

/-- The `dropOutcome` step: a finished transaction's status
is cleared.  For a committed transaction this is only
enabled under the horizon guard, which is exactly what the
dropped arm of the coherence invariant records. -/
theorem traceInv_step_dropOutcome {s : State}
    {ids : List (Key × List Nat)} {f : P1.Facts}
    (hI : TraceInv s ids f)
    {l : Label} {s₁ : State} (hstep : nextState s l = some s₁)
    {U : TxId}
    (hs₁ : s₁ = clearStatus s U)
    (hguard : ∀ c, statusOf s U = .committed c → c ≤ horizon s)
    (hsf : P1.stepFacts s ids f l = (ids, f)) :
    TraceInv s₁ ids f := by
  obtain ⟨hWF, hLock, hMirror, hCoh, hDd⟩ := hI
  obtain ⟨vals, hM1, hM2, hM3, hM4, hM5, hM6, hM7, hM8, hM9, hM10⟩ :=
    hMirror
  obtain ⟨hkndC, hkndS, hkndM, hC2, hC3, hC4, hC5, hC6, hC7, hC8,
    hC10⟩ := hCoh
  have hst : ∀ x, statusOf s₁ x
      = if x = U then .unknown else statusOf s x := by
    intro x
    rw [hs₁]
    exact statusOf_clearStatus s U x
  have hsnap : ∀ x, snapshotOf s₁ x = snapshotOf s x := by
    intro x
    rw [hs₁]
    rfl
  have hseq : s₁.commitSeq = s.commitSeq := by rw [hs₁]; rfl
  have hburned : s₁.burned = s.burned := by rw [hs₁]; rfl
  have hstatusmem : ∀ x, x ∈ akeys s₁.status
      ↔ x ∈ akeys s.status ∧ x ≠ U := by
    intro x
    rw [hs₁]
    show x ∈ akeys (aremove s.status U) ↔ _
    exact mem_akeys_aremove
  refine ⟨wf_step_any hWF l hstep, lockInv_step hWF hLock l hstep,
    ⟨vals, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨hkndC, hkndS, hkndM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k
    rw [hs₁]
    show chainOf s k = (P1.chainIds ids k).map (versionOfId f vals)
    exact hM1 k
  · intro k id hid
    exact hM2 k id hid
  · intro e he
    exact hM3 e he
  · intro p hp
    exact hM4 p hp
  · -- M5.
    intro e he
    cases hM5 e he with
    | inl h => exact Or.inl h
    | inr h =>
      cases h with
      | inl h =>
        by_cases haU : e.2.2 = U
        · refine Or.inr (Or.inr ⟨?_, hC7 e.2.2 h⟩)
          intro hm
          exact ((hstatusmem e.2.2).mp hm).2 haU
        · refine Or.inr (Or.inl ?_)
          rw [hst, if_neg haU]
          exact h
      | inr h =>
        refine Or.inr (Or.inr ⟨?_, h.2⟩)
        intro hm
        exact h.1 ((hstatusmem e.2.2).mp hm).1
  · exact hM6
  · exact hM7
  · intro e he
    obtain ⟨h1, h2⟩ := hM8 e he
    exact ⟨h1, hburned ▸ h2⟩
  · exact hM9
  · exact hM10
  · -- C2.
    intro T c h
    rw [hst] at h
    by_cases hTU : T = U
    · rw [if_pos hTU] at h
      cases h
    · rw [if_neg hTU] at h
      exact hC2 T c h
  · -- C3.
    intro T c h
    cases hC3 T c h with
    | inl h =>
      by_cases hTU : T = U
      · refine Or.inr ?_
        intro hm
        exact ((hstatusmem T).mp hm).2 hTU
      · refine Or.inl ?_
        rw [hst, if_neg hTU]
        exact h
    | inr h =>
      refine Or.inr ?_
      intro hm
      exact h ((hstatusmem T).mp hm).1
  · -- C4: the dropped transaction itself is the new case.
    intro T c h hna
    by_cases hTU : T = U
    · have hentry : alookup f.commits U = some c := hTU ▸ h
      have key : ∀ W, isActive s₁ W = true → W ≠ U ∧
          isActive s W = true := by
        intro W hW
        rw [isActive_iff, hst] at hW
        have hWU : W ≠ U := by
          intro hh
          rw [hh, if_pos rfl] at hW
          cases hW
        exact ⟨hWU, isActive_iff.mpr (by
          rwa [if_neg hWU] at hW)⟩
      cases hC3 U c hentry with
      | inl h =>
        have hc := hguard c h
        refine ⟨by
          rw [hseq]
          exact Nat.le_trans hc (horizon_le_commitSeq s), ?_⟩
        intro W hW
        obtain ⟨hWU, hWs⟩ := key W hW
        rw [hsnap]
        exact Nat.le_trans hc
          (horizon_le_snapshotOf ((hWF.registryActive W).mpr hWs))
      | inr h =>
        obtain ⟨h1, h2⟩ := hC4 U c hentry h
        refine ⟨by rwa [hseq], ?_⟩
        intro W hW
        obtain ⟨hWU, hWs⟩ := key W hW
        rw [hsnap]
        exact h2 W hWs
    · have hna' : T ∉ akeys s.status := fun hm =>
        hna ((hstatusmem T).mpr ⟨hm, hTU⟩)
      obtain ⟨h1, h2⟩ := hC4 T c h hna'
      refine ⟨by rwa [hseq], ?_⟩
      intro W hW
      rw [isActive_iff, hst] at hW
      have hWU : W ≠ U := by
        intro hh
        rw [hh, if_pos rfl] at hW
        cases hW
      rw [if_neg hWU] at hW
      rw [hsnap]
      exact h2 W (isActive_iff.mpr hW)
  · -- C5.
    intro T n h
    obtain ⟨h1, h2, h3⟩ := hC5 T n h
    refine ⟨by rwa [hseq], ?_, hburned ▸ h3⟩
    intro hm
    rw [hs₁] at hm
    rw [hsnap]
    exact h2 hm
  · -- C6.
    intro T hact
    rw [isActive_iff, hst] at hact
    have hTU : T ≠ U := by
      intro hh
      rw [hh, if_pos rfl] at hact
      cases hact
    rw [if_neg hTU] at hact
    have h' := hC6 T (isActive_iff.mpr hact)
    rw [hsnap]
    exact h'
  · -- C7.
    intro T h
    rw [hst] at h
    by_cases hTU : T = U
    · rw [if_pos hTU] at h
      cases h
    · rw [if_neg hTU] at h
      exact hC7 T h
  · -- C8.
    intro T c h
    have h' := hC8 T c h
    rwa [hseq]
  · -- C10.
    intro T c h
    exact hburned ▸ hC10 T c h
  · -- Dd.
    intro e₂ he₂ e₁ he₁ hkey hlt hne
    cases hDd e₂ he₂ e₁ he₁ hkey hlt hne with
    | inl h => exact Or.inl h
    | inr h =>
      refine Or.inr ⟨h.1, ?_, hburned ▸ h.2.2⟩
      by_cases haU : e₁.2.2 = U
      · rw [hst, if_pos haU]
        intro hh
        cases hh
      · rw [hst, if_neg haU]
        exact h.2.1

/-- The `applyWrite` put step: a fresh version id is
allocated, the new version becomes the chain head, the
creation is recorded, and `nextId` advances.  The FCW
guard has already run at this point (it is part of
`nextState` enabling the step); the invariant content here
is the mirror/coherence transport plus the earlier-creator
fact for the new creation, which goes through the lock:
the writer holds the key's lock, so every earlier creator
of the key has finished. -/
theorem traceInv_step_applyWritePut {s : State}
    {ids : List (Key × List Nat)} {f : P1.Facts}
    (hI : TraceInv s ids f) (hreach : Reachable s)
    {l : Label} {s₁ : State} (hstep : nextState s l = some s₁)
    {U : TxId} {k : Key} {v : Value}
    (hs₁ : s₁ = consumeStaged
      (setChain s k (⟨U, 0, v⟩ :: chainOf s k)) U k)
    (hU : isActive s U = true)
    (hlock : lockHolder s k = some U)
    (hsf : P1.stepFacts s ids f l
      = (aset ids k (f.nextId :: P1.chainIds ids k),
        { f with
          creations := f.creations ++ [(f.nextId, k, U)],
          nextId := f.nextId + 1 })) :
    TraceInv s₁ (aset ids k (f.nextId :: P1.chainIds ids k))
      { f with
        creations := f.creations ++ [(f.nextId, k, U)],
        nextId := f.nextId + 1 } := by
  obtain ⟨hWF, hLock, hMirror, hCoh, hDd⟩ := hI
  obtain ⟨vals, hM1, hM2, hM3, hM4, hM5, hM6, hM7, hM8, hM9, hM10⟩ :=
    hMirror
  obtain ⟨hkndC, hkndS, hkndM, hC2, hC3, hC4, hC5, hC6, hC7, hC8,
    hC10⟩ := hCoh
  have hUst : statusOf s U = .active := isActive_iff.mp hU
  have hUmem : U ∈ akeys s.status := by
    by_cases hm : U ∈ akeys s.status
    · exact hm
    · exfalso
      have hnone : alookup s.status U = none := by
        apply alookup_eq_none_of_forall_ne
        intro p hp hpu
        exact hm (hpu ▸ mem_akeys_of_mem hp)
      have hunk : statusOf s U = .unknown := by
        show (alookup s.status U).getD .unknown = .unknown
        rw [hnone]
        rfl
      rw [hunk] at hUst
      cases hUst
  have hUmemI : U ∈ akeys s.infos := active_mem_infos hreach hU
  have hst : ∀ x, statusOf s₁ x = statusOf s x := by
    intro x
    rw [hs₁, statusOf_consumeStaged, statusOf_setChain]
  have hstat : s₁.status = s.status := by rw [hs₁]; rfl
  have hsnap : ∀ x, snapshotOf s₁ x = snapshotOf s x := by
    intro x
    show (infoOf s₁ x).snapshot = (infoOf s x).snapshot
    rw [hs₁]
    show (infoOf (updateInfo (setChain s k (⟨U, 0, v⟩ :: chainOf s k)) U
        (fun i => { i with
          staged := aremove i.staged k,
          opCount := i.opCount + 1,
          updateCount := i.updateCount + 1 })) x).snapshot
      = (infoOf s x).snapshot
    rw [infoOf_updateInfo]
    by_cases hx : x = U
    · rw [← hx, if_pos rfl, infoOf_setChain]
    · rw [if_neg hx, infoOf_setChain]
  have hseq : s₁.commitSeq = s.commitSeq := by rw [hs₁]; rfl
  have hburned : s₁.burned = s.burned := by rw [hs₁]; rfl
  have hinfosmem : ∀ x, x ∈ akeys s₁.infos ↔ x ∈ akeys s.infos := by
    intro x
    constructor
    · intro hx
      rw [hs₁] at hx
      obtain ⟨i, hi⟩ := exists_of_mem_akeys hx
      have hi2 : (x, i) ∈ aset s.infos U
          ((fun i => { i with
            staged := aremove i.staged k,
            opCount := i.opCount + 1,
            updateCount := i.updateCount + 1 }) (infoOf s U)) := hi
      rw [mem_aset hWF.infosNodup] at hi2
      cases hi2 with
      | inl h =>
        obtain ⟨rfl, -⟩ := h
        exact hUmemI
      | inr h => exact mem_akeys_of_mem h.1
    · intro hx
      obtain ⟨i, hi⟩ := exists_of_mem_akeys hx
      rw [hs₁]
      by_cases hxU : x = U
      · exact mem_akeys_of_mem (by
          show (x, (fun i => { i with
              staged := aremove i.staged k,
              opCount := i.opCount + 1,
              updateCount := i.updateCount + 1 }) (infoOf s U))
            ∈ aset s.infos U
              ((fun i => { i with
                staged := aremove i.staged k,
                opCount := i.opCount + 1,
                updateCount := i.updateCount + 1 }) (infoOf s U))
          rw [mem_aset hWF.infosNodup]
          exact Or.inl ⟨hxU, rfl⟩)
      · exact mem_akeys_of_mem (by
          show (x, i) ∈ aset s.infos U
            ((fun i => { i with
              staged := aremove i.staged k,
              opCount := i.opCount + 1,
              updateCount := i.updateCount + 1 }) (infoOf s U))
          rw [mem_aset hWF.infosNodup]
          exact Or.inr ⟨hi, hxU⟩)
  have hcre_old : ∀ {id : Nat} {k' : Key} {c : TxId},
      (id, k', c) ∈ f.creations →
      P1.creOf { f with
          creations := f.creations ++ [(f.nextId, k, U)],
          nextId := f.nextId + 1 } id = c := by
    intro id k' c h
    show P1.creOf.go id (f.creations ++ [(f.nextId, k, U)]) = c
    rw [creOf_go_append_of_mem ⟨k', c, h⟩]
    exact creOf_eq_of_mem hM9 h
  have hcre_new : P1.creOf { f with
        creations := f.creations ++ [(f.nextId, k, U)],
        nextId := f.nextId + 1 } f.nextId = U := by
    show P1.creOf.go f.nextId (f.creations ++ [(f.nextId, k, U)]) = U
    exact creOf_go_append_new
      (fun e he => Nat.ne_of_lt (hM3 e he).1)
  have hkey_old : ∀ {id : Nat} {k' : Key} {c : TxId},
      (id, k', c) ∈ f.creations →
      P1.keyOfId { f with
          creations := f.creations ++ [(f.nextId, k, U)],
          nextId := f.nextId + 1 } id = some k' := by
    intro id k' c h
    show P1.keyOfId.go id (f.creations ++ [(f.nextId, k, U)])
      = some k'
    rw [keyOfId_go_append_of_mem ⟨k', c, h⟩]
    exact keyOfId_eq_of_mem hM9 h
  have hkey_new : P1.keyOfId { f with
        creations := f.creations ++ [(f.nextId, k, U)],
        nextId := f.nextId + 1 } f.nextId = some k := by
    show P1.keyOfId.go f.nextId (f.creations ++ [(f.nextId, k, U)])
      = some k
    exact keyOfId_go_append_new
      (fun e he => Nat.ne_of_lt (hM3 e he).1)
  have hdel_new : P1.delOf { f with
        creations := f.creations ++ [(f.nextId, k, U)],
        nextId := f.nextId + 1 } f.nextId = 0 := by
    show (alookup f.marks f.nextId).getD 0 = 0
    cases hlk : alookup f.marks f.nextId with
    | none => rfl
    | some d =>
      exfalso
      have hmem : (f.nextId, d) ∈ f.marks := mem_of_alookup hlk
      obtain ⟨k', hk'⟩ := (hM4 _ hmem).2
      have h2 := (hM2 k' f.nextId hk').2
      exact Nat.lt_irrefl _ h2
  have hpt : ∀ {k' : Key} {id : Nat}, id ∈ P1.chainIds ids k' →
      versionOfId { f with
          creations := f.creations ++ [(f.nextId, k, U)],
          nextId := f.nextId + 1 }
        (fun n => if n = f.nextId then v else vals n) id
      = versionOfId f vals id := by
    intro k' id hid
    have h2 := hM2 k' id hid
    have e : versionOfId { f with
          creations := f.creations ++ [(f.nextId, k, U)],
          nextId := f.nextId + 1 }
        (fun n => if n = f.nextId then v else vals n) id
      = Version.mk (P1.creOf { f with
          creations := f.creations ++ [(f.nextId, k, U)],
          nextId := f.nextId + 1 } id)
        (P1.delOf { f with
          creations := f.creations ++ [(f.nextId, k, U)],
          nextId := f.nextId + 1 } id)
        ((fun n => if n = f.nextId then v else vals n) id) := rfl
    rw [e, hcre_old h2.1]
    dsimp only
    rw [if_neg (Nat.ne_of_lt h2.2)]
    rfl
  refine ⟨wf_step_any hWF l hstep, lockInv_step hWF hLock l hstep,
    ⟨fun n => if n = f.nextId then v else vals n,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨hkndC, hkndS, hkndM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- M1.
    intro k'
    by_cases hk' : k' = k
    · rw [hk']
      have e1 : chainOf s₁ k = ⟨U, 0, v⟩ :: chainOf s k := by
        rw [hs₁]
        show chainOf (setChain s k (⟨U, 0, v⟩ :: chainOf s k)) k
          = ⟨U, 0, v⟩ :: chainOf s k
        exact chainOf_setChain s k _
      rw [e1, hM1 k, chainIds_aset_self, List.map_cons]
      congr 1
      · have e : versionOfId { f with
              creations := f.creations ++ [(f.nextId, k, U)],
              nextId := f.nextId + 1 }
            (fun n => if n = f.nextId then v else vals n) f.nextId
          = Version.mk (P1.creOf { f with
              creations := f.creations ++ [(f.nextId, k, U)],
              nextId := f.nextId + 1 } f.nextId)
            (P1.delOf { f with
              creations := f.creations ++ [(f.nextId, k, U)],
              nextId := f.nextId + 1 } f.nextId)
            ((fun n => if n = f.nextId then v else vals n)
              f.nextId) := rfl
        rw [e, hcre_new, hdel_new]
        dsimp only
        rw [if_pos rfl]
      · exact map_congr_local (fun id hid => (hpt hid).symm)
    · have e1 : chainOf s₁ k' = chainOf s k' := by
        rw [hs₁]
        show chainOf (setChain s k (⟨U, 0, v⟩ :: chainOf s k)) k'
          = chainOf s k'
        exact chainOf_setChain_of_ne s _ hk'
      rw [e1, hM1 k', chainIds_aset_of_ne _ _ _ hk']
      exact map_congr_local (fun id hid => (hpt hid).symm)
  · -- M2.
    intro k' id hid
    by_cases hk' : k' = k
    · rw [hk', chainIds_aset_self] at hid
      rw [hk']
      cases hid with
      | head =>
        refine ⟨?_, by
          show f.nextId < f.nextId + 1
          exact Nat.lt_succ_self _⟩
        show (f.nextId, k, P1.creOf { f with
            creations := f.creations ++ [(f.nextId, k, U)],
            nextId := f.nextId + 1 } f.nextId)
          ∈ f.creations ++ [(f.nextId, k, U)]
        rw [hcre_new]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      | tail _elem h =>
        have h2 := hM2 k id h
        refine ⟨?_, Nat.lt_trans h2.2 (Nat.lt_succ_self _)⟩
        show (id, k, P1.creOf { f with
            creations := f.creations ++ [(f.nextId, k, U)],
            nextId := f.nextId + 1 } id)
          ∈ f.creations ++ [(f.nextId, k, U)]
        rw [hcre_old h2.1]
        exact List.mem_append_left _ h2.1
    · rw [chainIds_aset_of_ne _ _ _ hk'] at hid
      have h2 := hM2 k' id hid
      refine ⟨?_, Nat.lt_trans h2.2 (Nat.lt_succ_self _)⟩
      show (id, k', P1.creOf { f with
          creations := f.creations ++ [(f.nextId, k, U)],
          nextId := f.nextId + 1 } id)
        ∈ f.creations ++ [(f.nextId, k, U)]
      rw [hcre_old h2.1]
      exact List.mem_append_left _ h2.1
  · -- M3.
    intro e he
    have he2 : e ∈ f.creations ++ [(f.nextId, k, U)] := he
    rw [List.mem_append] at he2
    cases he2 with
    | inl h =>
      have h3 := hM3 e h
      refine ⟨Nat.lt_trans h3.1 (Nat.lt_succ_self _),
        hcre_old h, hkey_old h⟩
    | inr h =>
      have heq : e = (f.nextId, k, U) := List.mem_singleton.mp h
      subst heq
      refine ⟨by
        show f.nextId < f.nextId + 1
        exact Nat.lt_succ_self _, hcre_new, hkey_new⟩
  · -- M4.
    intro p hp
    have hp2 : p ∈ f.marks := hp
    obtain ⟨h1, k', hk'⟩ := hM4 p hp2
    refine ⟨h1, k', ?_⟩
    by_cases hk'' : k' = k
    · rw [hk''] at hk' ⊢
      rw [chainIds_aset_self]
      exact List.mem_cons_of_mem _ hk'
    · rw [chainIds_aset_of_ne _ _ _ hk'']
      exact hk'
  · -- M5.
    intro e he
    have he2 : e ∈ f.creations ++ [(f.nextId, k, U)] := he
    rw [List.mem_append] at he2
    cases he2 with
    | inl h =>
      cases hM5 e h with
      | inl h =>
        refine Or.inl ?_
        by_cases hk' : e.2.1 = k
        · rw [hk'] at h ⊢
          rw [chainIds_aset_self]
          exact List.mem_cons_of_mem _ h
        · rw [chainIds_aset_of_ne _ _ _ hk']
          exact h
      | inr h =>
        cases h with
        | inl h =>
          refine Or.inr (Or.inl ?_)
          rw [hst]
          exact h
        | inr h =>
          refine Or.inr (Or.inr ⟨?_, h.2⟩)
          rw [hstat]
          exact h.1
    | inr h =>
      have heq : e = (f.nextId, k, U) := List.mem_singleton.mp h
      subst heq
      refine Or.inl ?_
      show (f.nextId, k, U).1 ∈ P1.chainIds
        (aset ids k (f.nextId :: P1.chainIds ids k)) (f.nextId, k, U).2.1
      rw [chainIds_aset_self]
      exact List.mem_cons_self
  · -- M6.
    intro k'
    by_cases hk' : k' = k
    · rw [hk']
      rw [chainIds_aset_self]
      refine List.Pairwise.cons ?_ (hM6 k)
      intro y hy
      exact (hM2 k y hy).2
    · rw [chainIds_aset_of_ne _ _ _ hk']
      exact hM6 k'
  · -- M7.
    exact pairwise_append_singleton hM7
      (fun e he => (hM3 e he).1)
  · -- M8.
    intro e he
    have he2 : e ∈ f.creations ++ [(f.nextId, k, U)] := he
    rw [List.mem_append] at he2
    cases he2 with
    | inl h =>
      obtain ⟨h1, h2⟩ := hM8 e h
      exact ⟨h1, hburned ▸ h2⟩
    | inr h =>
      have heq : e = (f.nextId, k, U) := List.mem_singleton.mp h
      subst heq
      refine ⟨?_, hburned ▸ mem_burned_of_active hWF hU⟩
      show U ≠ 0
      intro hh
      rw [hh] at hUst
      exact hWF.zeroNotActive hUst
  · -- M9.
    show ((f.creations ++ [(f.nextId, k, U)]).map Prod.fst).Nodup
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨hM9,
      List.Pairwise.cons (fun x hx => (List.not_mem_nil hx).elim)
        List.Pairwise.nil, ?_⟩
    intro a ha b hb hab
    obtain ⟨e₀, he₀, h10⟩ := List.mem_map.mp ha
    obtain ⟨e₁, he₁, h11⟩ := List.mem_map.mp hb
    have e₁eq : e₁ = (f.nextId, k, U) := List.mem_singleton.mp he₁
    have h1' : e₀.1 = a := h10
    have h2' : e₁.1 = b := h11
    rw [e₁eq] at h2'
    have hlt : e₀.1 < f.nextId := (hM3 e₀ he₀).1
    rw [h1'.trans (hab.trans h2'.symm)] at hlt
    exact Nat.lt_irrefl _ hlt
  · -- M10.
    intro k'
    by_cases hk' : k' = k
    · rw [hk']
      rw [chainIds_aset_self]
      refine List.Pairwise.cons ?_ (hM10 k)
      intro y hy hyx
      exact Nat.ne_of_lt (hM2 k y hy).2 hyx.symm
    · rw [chainIds_aset_of_ne _ _ _ hk']
      exact hM10 k'
  · -- C2.
    intro T c h
    rw [hst] at h
    exact hC2 T c h
  · -- C3.
    intro T c h
    cases hC3 T c h with
    | inl h =>
      refine Or.inl ?_
      rw [hst]
      exact h
    | inr h =>
      refine Or.inr ?_
      rw [hstat]
      exact h
  · -- C4.
    intro T c h hna
    have hna' : T ∉ akeys s.status := by rwa [hstat] at hna
    obtain ⟨h1, h2⟩ := hC4 T c h hna'
    refine ⟨by rwa [hseq], ?_⟩
    intro W hW
    have hWs : isActive s W = true :=
      isActive_iff.mpr (by
        rw [← hst]
        exact isActive_iff.mp hW)
    rw [hsnap]
    exact h2 W hWs
  · -- C5.
    intro T n h
    obtain ⟨h1, h2, h3⟩ := hC5 T n h
    refine ⟨by rwa [hseq], ?_, hburned ▸ h3⟩
    intro hm
    rw [hsnap]
    exact h2 ((hinfosmem T).mp hm)
  · -- C6.
    intro T hact
    have hacts : isActive s T = true :=
      isActive_iff.mpr (by
        rw [← hst]
        exact isActive_iff.mp hact)
    have h' := hC6 T hacts
    rw [hsnap]
    exact h'
  · -- C7.
    intro T h
    rw [hst] at h
    exact hC7 T h
  · -- C8.
    intro T c h
    rw [hseq]
    exact hC8 T c h
  · -- C10.
    intro T c h
    exact hburned ▸ hC10 T c h
  · -- Dd.
    intro e₂ he₂ e₁ he₁ hkey hlt hne
    have he₂' : e₂ ∈ f.creations ++ [(f.nextId, k, U)] := he₂
    have he₁' : e₁ ∈ f.creations ++ [(f.nextId, k, U)] := he₁
    rw [List.mem_append] at he₂' he₁'
    cases he₁' with
    | inr h =>
      have heq : e₁ = (f.nextId, k, U) := List.mem_singleton.mp h
      cases he₂' with
      | inl h =>
        have h2 := (hM3 e₂ h).1
        rw [heq] at hlt
        exact (Nat.lt_irrefl _ (Nat.lt_trans h2 hlt)).elim
      | inr h =>
        have heq2 : e₂ = (f.nextId, k, U) := List.mem_singleton.mp h
        rw [heq, heq2] at hne
        exact (hne rfl).elim
    | inl h₁ =>
      cases he₂' with
      | inl h₂ =>
        cases hDd e₂ h₂ e₁ h₁ hkey hlt hne with
        | inl h => exact Or.inl h
        | inr h =>
          refine Or.inr ⟨h.1, ?_, hburned ▸ h.2.2⟩
          rw [hst]
          exact h.2.1
      | inr h₂ =>
        have heq : e₂ = (f.nextId, k, U) := List.mem_singleton.mp h₂
        have hkey' : e₁.2.1 = k := by
          rw [heq] at hkey
          exact hkey
        by_cases hcom : e₁.2.2 ∈ P1.committedList f
        · obtain ⟨c, hc⟩ : ∃ c, (e₁.2.2, c) ∈ f.commits :=
            mem_committedList.mp hcom
          exact Or.inl ⟨c, alookup_of_mem hkndC hc⟩
        · have hburned₁ : e₁.2.2 ∈ s₁.burned := by
            rw [hburned]
            exact (hM8 e₁ h₁).2
          refine Or.inr ⟨hcom, ?_, hburned₁⟩
          rw [hst]
          intro hacta
          by_cases hchain : e₁.1 ∈ P1.chainIds ids e₁.2.1
          · have hvin : versionOfId f vals e₁.1 ∈ chainOf s k := by
              rw [hM1 k]
              rw [hkey'] at hchain
              exact List.mem_map_of_mem hchain
            have hkmem : (k, chainOf s k) ∈ s.content := by
              cases hlk : alookup s.content k with
              | none =>
                exfalso
                have hch : chainOf s k = [] := by
                  show (alookup s.content k).getD [] = []
                  rw [hlk]
                  rfl
                rw [hch] at hvin
                cases hvin
              | some ch =>
                have hch : chainOf s k = ch := by
                  show (alookup s.content k).getD [] = ch
                  rw [hlk]
                  rfl
                rw [hch] at hvin ⊢
                exact mem_of_alookup hlk
            have hc3 : (versionOfId f vals e₁.1).creator
                = e₁.2.2 := (hM3 e₁ h₁).2.1
            have hlocka : lockHolder s k = some e₁.2.2 := by
              have hraw := hWF.creatorHoldsLock _ hkmem _ hvin (by
                show isActive s (versionOfId f vals e₁.1).creator
                  = true
                rw [hc3]
                exact isActive_iff.mpr hacta)
              rw [hc3] at hraw
              exact hraw
            rw [hlock] at hlocka
            have hUU : U = e₁.2.2 := Option.some.inj hlocka
            exact hne (show e₁.2.2 = e₂.2.2 from by
              rw [heq]
              exact hUU.symm)
          · cases hM5 e₁ h₁ with
            | inl h => exact hchain h
            | inr h =>
              cases h with
              | inl h =>
                rw [h] at hacta
                cases hacta
              | inr h =>
                have hunk : statusOf s e₁.2.2 = .unknown := by
                  cases hlk : alookup s.status e₁.2.2 with
                  | none =>
                    show (alookup s.status e₁.2.2).getD .unknown
                      = .unknown
                    rw [hlk]
                    rfl
                  | some st =>
                    exfalso
                    exact h.1 (mem_akeys_of_mem (mem_of_alookup hlk))
                rw [hunk] at hacta
                cases hacta

/-- applyWrite, delete arm on a nonempty chain: the head version
gains deleter `U`, the fact layer records the mark. -/
theorem traceInv_step_applyWriteDelete
    (hI : TraceInv s ids f) (hreach : Reachable s)
    (hstep : nextState s l = some s₁)
    {U : TxId} {k : Key} {hd : Version} {rest : List Version}
    {headId : Nat} {restIds : List Nat}
    (hchain : chainOf s k = hd :: rest)
    (hids : P1.chainIds ids k = headId :: restIds)
    (hs₁ : s₁ = consumeStaged
      (setChain s k ({hd with deleter := U} :: rest)) U k)
    (hU : isActive s U = true)
    (hsf : P1.stepFacts s ids f l
      = (ids, { f with marks := aset f.marks headId U })) :
    TraceInv s₁ ids { f with marks := aset f.marks headId U } := by
  obtain ⟨hWF, hLock, hMirror, hCoh, hDd⟩ := hI
  obtain ⟨vals, hM1, hM2, hM3, hM4, hM5, hM6, hM7, hM8, hM9, hM10⟩ :=
    hMirror
  obtain ⟨hkndC, hkndS, hkndM, hC2, hC3, hC4, hC5, hC6, hC7, hC8,
    hC10⟩ := hCoh
  have hUst : statusOf s U = .active := isActive_iff.mp hU
  have hUmemI : U ∈ akeys s.infos := active_mem_infos hreach hU
  have hU0 : U ≠ 0 := by
    intro hh
    rw [hh] at hUst
    exact hWF.zeroNotActive hUst
  have hst : ∀ x, statusOf s₁ x = statusOf s x := by
    intro x
    rw [hs₁, statusOf_consumeStaged, statusOf_setChain]
  have hstat : s₁.status = s.status := by rw [hs₁]; rfl
  have hsnap : ∀ x, snapshotOf s₁ x = snapshotOf s x := by
    intro x
    rw [hs₁]
    show snapshotOf (updateInfo
      (setChain s k ({hd with deleter := U} :: rest)) U
      (fun i => { i with
        staged := aremove i.staged k,
        opCount := i.opCount + 1,
        updateCount := i.updateCount + 1 })) x
      = snapshotOf s x
    rw [snapshotOf_updateInfo _ _ _ (by
      intro i
      rfl) x, snapshotOf_setChain]
  have hseq : s₁.commitSeq = s.commitSeq := by rw [hs₁]; rfl
  have hburned : s₁.burned = s.burned := by rw [hs₁]; rfl
  have hinfosmem : ∀ x, x ∈ akeys s₁.infos ↔ x ∈ akeys s.infos := by
    have e : akeys s₁.infos = akeys s.infos := by
      rw [hs₁]
      show akeys (aset (setChain s k
          ({hd with deleter := U} :: rest)).infos U
        ((fun i => { i with
          staged := aremove i.staged k,
          opCount := i.opCount + 1,
          updateCount := i.updateCount + 1 })
          (infoOf (setChain s k
            ({hd with deleter := U} :: rest)) U)))
        = akeys s.infos
      exact akeys_aset_of_mem _ hUmemI
    intro x
    rw [e]
  have hdel' : P1.delOf { f with marks := aset f.marks headId U }
      headId = U := by
    show (alookup (aset f.marks headId U) headId).getD 0 = U
    rw [alookup_aset_self]
    rfl
  have hpt : ∀ id, id ≠ headId →
      versionOfId { f with marks := aset f.marks headId U } vals id
        = versionOfId f vals id := by
    intro id hidne
    have hd2 : P1.delOf { f with marks := aset f.marks headId U } id
        = P1.delOf f id := by
      show (alookup (aset f.marks headId U) id).getD 0
        = (alookup f.marks id).getD 0
      rw [alookup_aset_of_ne f.marks U hidne]
    have e : versionOfId { f with marks := aset f.marks headId U }
        vals id
      = ⟨P1.creOf f id,
          P1.delOf { f with marks := aset f.marks headId U } id,
          vals id⟩ := rfl
    rw [e, hd2]
    rfl
  have hne_of_ne_key : ∀ {k' : Key} (id : Nat),
      k' ≠ k → id ∈ P1.chainIds ids k' → id ≠ headId := by
    intro k' id hk' hid hh
    subst hh
    have h2a := hM2 k' id hid
    have h2b := hM2 k id (by
      rw [hids]
      exact List.mem_cons_self)
    have e1 : P1.keyOfId f id = some k' :=
      keyOfId_eq_of_mem hM9 h2a.1
    have e2 : P1.keyOfId f id = some k :=
      keyOfId_eq_of_mem hM9 h2b.1
    rw [e1] at e2
    exact hk' (Option.some.inj e2)
  refine ⟨wf_step_any hWF l hstep, lockInv_step hWF hLock l hstep,
    ?_, ?_, ?_⟩
  · -- Mirror, same vals.
    refine ⟨vals, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- M1.
      intro k'
      by_cases hk' : k' = k
      · rw [hk']
        have e1 : chainOf s₁ k
            = {hd with deleter := U} :: rest := by
          rw [hs₁]
          show chainOf (setChain s k
              ({hd with deleter := U} :: rest)) k
            = {hd with deleter := U} :: rest
          exact chainOf_setChain s k _
        obtain ⟨hhd, hrest⟩ : hd = versionOfId f vals headId
            ∧ rest = restIds.map (versionOfId f vals) := by
          have h := hM1 k
          rw [hchain, hids, List.map_cons] at h
          exact List.cons.inj h
        rw [e1, hrest, hids, List.map_cons]
        congr 1
        · rw [hhd]
          have e : ({ versionOfId f vals headId with
                deleter := U } : Version)
              = ⟨P1.creOf f headId, U, vals headId⟩ := rfl
          rw [e]
          have e2 : versionOfId
              { f with marks := aset f.marks headId U } vals headId
            = ⟨P1.creOf f headId,
                P1.delOf { f with marks := aset f.marks headId U }
                  headId, vals headId⟩ := rfl
          rw [e2, hdel']
        · exact map_congr_local (fun id hid => (hpt id (by
            have hnd : (headId :: restIds).Nodup := by
              have h := hM10 k
              rw [hids] at h
              exact h
            exact fun hh => (List.nodup_cons.mp hnd).1
              (hh ▸ hid))).symm)
      · have e1 : chainOf s₁ k' = chainOf s k' := by
          rw [hs₁]
          show chainOf (setChain s k
              ({hd with deleter := U} :: rest)) k'
            = chainOf s k'
          exact chainOf_setChain_of_ne s _ hk'
        rw [e1, hM1 k']
        exact map_congr_local (fun id hid =>
          (hpt id (hne_of_ne_key id hk' hid)).symm)
    · -- M2.
      intro k' id hid
      exact hM2 k' id hid
    · -- M3.
      intro e he
      exact hM3 e he
    · -- M4.
      intro p hp
      rw [mem_aset hkndM] at hp
      cases hp with
      | inl hp =>
        refine ⟨?_, k, ?_⟩
        · rw [hp.2]
          exact hU0
        · rw [hp.1, hids]
          exact List.mem_cons_self
      | inr hp => exact hM4 p hp.1
    · -- M5.
      intro e he
      cases hM5 e he with
      | inl h => exact Or.inl h
      | inr h =>
        cases h with
        | inl hab =>
          refine Or.inr (Or.inl ?_)
          rw [hst]
          exact hab
        | inr h2 =>
          refine Or.inr (Or.inr ⟨?_, h2.2⟩)
          rw [hstat]
          exact h2.1
    · -- M6.
      intro k'
      exact hM6 k'
    · -- M7.
      exact hM7
    · -- M8.
      intro e he
      refine ⟨(hM8 e he).1, ?_⟩
      rw [hburned]
      exact (hM8 e he).2
    · -- M9.
      exact hM9
    · -- M10.
      intro k'
      exact hM10 k'
  · -- Coherent.
    refine ⟨hkndC, hkndS, nodup_akeys_aset U hkndM, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · -- C2.
      intro T c h
      rw [hst] at h
      exact hC2 T c h
    · -- C3.
      intro T c h
      cases hC3 T c h with
      | inl h =>
        refine Or.inl ?_
        rw [hst]
        exact h
      | inr h =>
        refine Or.inr ?_
        rw [hstat]
        exact h
    · -- C4.
      intro T c h hna
      have hna' : T ∉ akeys s.status := by rwa [hstat] at hna
      obtain ⟨h1, h2⟩ := hC4 T c h hna'
      refine ⟨by rw [hseq]; exact h1, ?_⟩
      intro W hW
      rw [hsnap]
      refine h2 W ?_
      have hWs : statusOf s W = .active := by
        rw [← hst W]
        exact isActive_iff.mp hW
      exact isActive_iff.mpr hWs
    · -- C5.
      intro T n h
      obtain ⟨h1, h2, h3⟩ := hC5 T n h
      refine ⟨by rw [hseq]; exact h1, ?_, by rw [hburned]; exact h3⟩
      intro hi
      rw [hsnap]
      exact h2 ((hinfosmem T).mp hi)
    · -- C6.
      intro T hact
      have hact' : isActive s T = true := by
        have hTs : statusOf s T = .active := by
          rw [← hst T]
          exact isActive_iff.mp hact
        exact isActive_iff.mpr hTs
      rw [hsnap]
      exact hC6 T hact'
    · -- C7.
      intro T hab
      exact hC7 T ((hst T) ▸ hab)
    · -- C8.
      intro T c h
      rw [hseq]
      exact hC8 T c h
    · -- C10.
      intro T c h
      rw [hburned]
      exact hC10 T c h
  · -- Dd.
    intro e₂ h₂ e₁ h₁ hkey hlt hne
    cases hDd e₂ h₂ e₁ h₁ hkey hlt hne with
    | inl h => exact Or.inl h
    | inr h =>
      refine Or.inr ⟨h.1, fun hh => h.2.1 ((hst _) ▸ hh), ?_⟩
      rw [hburned]
      exact h.2.2

/-- applyWrite, delete arm on an empty chain: only the staged
entry is consumed. -/
theorem traceInv_step_applyWriteDeleteEmpty
    (hI : TraceInv s ids f) (hreach : Reachable s)
    (hstep : nextState s l = some s₁)
    {U : TxId} {k : Key}
    (hs₁ : s₁ = consumeStaged s U k)
    (hU : isActive s U = true)
    (hsf : P1.stepFacts s ids f l = (ids, f)) :
    TraceInv s₁ ids f :=
  traceInv_step_updateInfo hI hreach hstep hs₁ (by intro i; rfl) hU
    hsf


/-- One lockstep step preserves the trace invariant: dispatch on
the label, extracting the successor form from `nextState` and the
fact update from `stepFacts`, and invoke the per-shape lemmas. -/
theorem traceInv_step (hI : TraceInv s ids f) (hreach : Reachable s)
    (hstep : nextState s l = some s₁)
    (hsf : P1.stepFacts s ids f l = (ids₁, f₁)) :
    TraceInv s₁ ids₁ f₁ := by
  cases l with
  | begin T =>
    have hstep0 := hstep
    simp only [nextState] at hstep
    by_cases hc : T ≠ 0 ∧ T ∉ s.burned ∧ T ∉ akeys s.status
        ∧ T ∉ akeys s.infos ∧ T ∉ s.registry
        ∧ s.registry.length < 1000
    · rw [if_pos hc] at hstep
      have hs₁ : s₁ = setInfo
          (setStatus { { s with registry := T :: s.registry } with
            burned := T :: s.burned } T .active)
          T ⟨s.commitSeq, [], 0, 0, 0⟩ :=
        (Option.some.inj hstep).symm
      have hsf' : P1.stepFacts s ids f (.begin T)
          = (ids, { f with snaps := aset f.snaps T s.commitSeq }) :=
        rfl
      rw [hsf'] at hsf
      obtain ⟨h1, h2⟩ := Prod.mk.inj hsf
      subst h1
      subst h2
      exact traceInv_step_begin hI hstep0 hs₁ hc.2.1 hc.2.2.1 hsf'
    · rw [if_neg hc] at hstep
      cases hstep
  | get T k v =>
    have hstep0 := hstep
    simp only [nextState] at hstep
    by_cases hc : (isActive s T && !isWaiting s T
        && decide (v = readKey s T k)) = true
    · rw [if_pos hc] at hstep
      have hs₁ : s₁ = updateInfo s T
          (fun i => { i with opCount := i.opCount + 1 }) :=
        (Option.some.inj hstep).symm
      have hact : isActive s T = true := by
        cases hia : isActive s T with
        | true => rfl
        | false => simp [hia] at hc
      cases hstaged : alookup (infoOf s T).staged k with
      | some sv =>
        have hsf' : P1.stepFacts s ids f (.get T k v) = (ids, f) := by
          simp [P1.stepFacts, hstaged]
        rw [hsf'] at hsf
        obtain ⟨h1, h2⟩ := Prod.mk.inj hsf
        subst h1
        subst h2
        exact traceInv_step_updateInfo hI hreach hstep0 hs₁
          (by intro i; rfl) hact hsf'
      | none =>
        have hsf' : P1.stepFacts s ids f (.get T k v)
            = (ids, { f with
                reads := f.reads ++ [P1.mkRead s ids f T k] }) := by
          simp [P1.stepFacts, hstaged]
        rw [hsf'] at hsf
        obtain ⟨h1, h2⟩ := Prod.mk.inj hsf
        subst h1
        subst h2
        exact traceInv_step_getNone (v := ByteArray.empty) hI hreach hstep0 hs₁
          hact hsf'
    · rw [if_neg hc] at hstep
      cases hstep
  | scan T lo hi result =>
    have hstep0 := hstep
    simp only [nextState] at hstep
    by_cases hc : (isActive s T && !isWaiting s T
        && decide (result = scanResult s T lo hi)) = true
    · rw [if_pos hc] at hstep
      have hs₁ : s₁ = updateInfo s T
          (fun i => { i with opCount := i.opCount + 1 }) :=
        (Option.some.inj hstep).symm
      have hact : isActive s T = true := by
        cases hia : isActive s T with
        | true => rfl
        | false => simp [hia] at hc
      have hids₁ : ids₁ = ids := (congrArg Prod.fst hsf).symm
      subst hids₁
      refine traceInv_step_scan (lo := lo) (hi := hi) (result := result) hI hreach hstep0 hs₁ hact
        (f' := f₁) ?_ ?_ ?_ ?_ ?_ hsf
      · exact (congrArg (fun p => p.2.creations) hsf).symm
      · exact (congrArg (fun p => p.2.marks) hsf).symm
      · exact (congrArg (fun p => p.2.commits) hsf).symm
      · exact (congrArg (fun p => p.2.snaps) hsf).symm
      · exact (congrArg (fun p => p.2.nextId) hsf).symm
    · rw [if_neg hc] at hstep
      cases hstep
  | stage T k v =>
    have hstep0 := hstep
    simp only [nextState] at hstep
    by_cases hc : (isActive s T && !isWaiting s T
        && decide (lockHolder s k = some T)) = true
    · rw [if_pos hc] at hstep
      have hs₁ : s₁ = updateInfo s T
          (fun i => { i with
            staged := aset i.staged k (some v),
            opCount := i.opCount + 1 }) :=
        (Option.some.inj hstep).symm
      have hact : isActive s T = true := by
        cases hia : isActive s T with
        | true => rfl
        | false => simp [hia] at hc
      have hsf' : P1.stepFacts s ids f (.stage T k v) = (ids, f) := by
        simp [P1.stepFacts]
      rw [hsf'] at hsf
      obtain ⟨h1, h2⟩ := Prod.mk.inj hsf
      subst h1
      subst h2
      exact traceInv_step_updateInfo hI hreach hstep0 hs₁
        (by intro i; rfl) hact hsf'
    · rw [if_neg hc] at hstep
      cases hstep
  | stageDelete T k =>
    have hstep0 := hstep
    simp only [nextState] at hstep
    by_cases hc : (isActive s T && !isWaiting s T
        && decide (lockHolder s k = some T)) = true
    · rw [if_pos hc] at hstep
      have hs₁ : s₁ = updateInfo s T
          (fun i => { i with
            staged := aset i.staged k none,
            opCount := i.opCount + 1 }) :=
        (Option.some.inj hstep).symm
      have hact : isActive s T = true := by
        cases hia : isActive s T with
        | true => rfl
        | false => simp [hia] at hc
      have hsf' : P1.stepFacts s ids f (.stageDelete T k)
          = (ids, f) := by
        simp [P1.stepFacts]
      rw [hsf'] at hsf
      obtain ⟨h1, h2⟩ := Prod.mk.inj hsf
      subst h1
      subst h2
      exact traceInv_step_updateInfo hI hreach hstep0 hs₁
        (by intro i; rfl) hact hsf'
    · rw [if_neg hc] at hstep
      cases hstep
  | acquire T k =>
    have hstep0 := hstep
    simp only [nextState] at hstep
    by_cases hc : (!isActive s T) = true
    · rw [if_pos hc] at hstep
      cases hstep
    · rw [if_neg hc] at hstep
      have hact : isActive s T = true := by
        cases hia : isActive s T with
        | true => rfl
        | false => simp [hia] at hc
      have hsf' : P1.stepFacts s ids f (.acquire T k) = (ids, f) := by
        simp [P1.stepFacts]
      rw [hsf'] at hsf
      obtain ⟨h1, h2⟩ := Prod.mk.inj hsf
      subst h1
      subst h2
      cases hw : alookup s.waiting T with
      | some k' =>
        simp only [hw] at hstep
        by_cases hkk : k' ≠ k
        · rw [if_pos hkk] at hstep
          cases hstep
        · rw [if_neg hkk] at hstep
          cases hl : lockHolder s k with
          | none =>
            simp only [hl] at hstep
            have hs₁ : s₁ = grantLock s T k false :=
              (Option.some.inj hstep).symm
            refine traceInv_frame hI hstep0 rfl rfl rfl rfl rfl rfl
              ?_ ?_ ?_ ?_ ?_ ?_
            · intro k''
              rw [hs₁]
              rfl
            · rw [hs₁]
              rfl
            · intro x
              rw [hs₁]
              exact snapshotOf_grantLock s T k false x
            · rw [hs₁]
              rfl
            · rw [hs₁]
              rfl
            · intro x
              rw [hs₁]
              exact Iff.rfl
          | some h =>
            simp only [hl] at hstep
            by_cases hht : h = T
            · rw [if_pos hht] at hstep
              have hs₁ : s₁ = grantLock s T k false :=
                (Option.some.inj hstep).symm
              refine traceInv_frame hI hstep0 rfl rfl rfl rfl rfl rfl
                ?_ ?_ ?_ ?_ ?_ ?_
              · intro k''
                rw [hs₁]
                rfl
              · rw [hs₁]
                rfl
              · intro x
                rw [hs₁]
                exact snapshotOf_grantLock s T k false x
              · rw [hs₁]
                rfl
              · rw [hs₁]
                rfl
              · intro x
                rw [hs₁]
                exact Iff.rfl
            · rw [if_neg hht] at hstep
              cases hstep
      | none =>
        simp only [hw] at hstep
        cases hl : lockHolder s k with
        | none =>
          simp only [hl] at hstep
          have hs₁ : s₁ = grantLock s T k true :=
            (Option.some.inj hstep).symm
          refine traceInv_frame hI hstep0 rfl rfl rfl rfl rfl rfl
            ?_ ?_ ?_ ?_ ?_ ?_
          · intro k''
            rw [hs₁]
            rfl
          · rw [hs₁]
            rfl
          · intro x
            rw [hs₁]
            exact snapshotOf_grantLock s T k true x
          · rw [hs₁]
            rfl
          · rw [hs₁]
            rfl
          · intro x
            have e : akeys (grantLock s T k true).infos
                = akeys s.infos := by
              show akeys (aset
                  ({ s with
                    locks := aset s.locks k T,
                    waiting := aremove s.waiting T } : State).infos T
                ((fun i => { i with
                    lockCount := i.lockCount + 1 })
                  (infoOf { s with
                    locks := aset s.locks k T,
                    waiting := aremove s.waiting T } T)))
                = akeys s.infos
              exact akeys_aset_of_mem _
                (active_mem_infos hreach hact)
            rw [hs₁, e]
        | some h =>
          simp only [hl] at hstep
          by_cases hht : h = T
          · rw [if_pos hht] at hstep
            have hs₁ : s₁ = s := (Option.some.inj hstep).symm
            subst hs₁
            exact hI
          · rw [if_neg hht] at hstep
            have hs₁ : s₁ = { s with waiting := aset s.waiting T k } :=
              (Option.some.inj hstep).symm
            refine traceInv_frame hI hstep0 rfl rfl rfl rfl rfl rfl
              ?_ ?_ ?_ ?_ ?_ ?_
            · intro k''
              rw [hs₁]
              rfl
            · rw [hs₁]
            · intro x
              rw [hs₁]
              rfl
            · rw [hs₁]
            · rw [hs₁]
            · intro x
              rw [hs₁]
  | applyWrite T k =>
    have hstep0 := hstep
    simp only [nextState] at hstep
    by_cases hg : (!isActive s T || isWaiting s T) = true
    · rw [if_pos hg] at hstep
      cases hstep
    · rw [if_neg hg] at hstep
      have hact : isActive s T = true := by
        cases hia : isActive s T with
        | true => rfl
        | false => simp [hia] at hg
      cases hstaged : alookup (infoOf s T).staged k with
      | none =>
        simp only [hstaged] at hstep
        cases hstep
      | some stagedVal =>
        simp only [hstaged] at hstep
        by_cases hln : lockHolder s k ≠ some T
        · rw [if_pos hln] at hstep
          cases hstep
        · rw [if_neg hln] at hstep
          have hl : lockHolder s k = some T := by
            cases hl2 : lockHolder s k with
            | none =>
              exfalso
              exact hln (fun hh => by
                rw [hl2] at hh
                cases hh)
            | some h =>
              by_cases hh : h = T
              · rw [hh]
              · exfalso
                refine hln (fun hcon => hh ?_)
                rw [hl2] at hcon
                exact Option.some.inj hcon
          by_cases hf : (!fcwCreatorOk s T (chainOf s k)) = true
          · rw [if_pos hf] at hstep
            cases hstep
          · rw [if_neg hf] at hstep
            cases stagedVal with
            | some v =>
              dsimp only at hstep
              by_cases hd : (!fcwDeleterOk s T (chainOf s k)) = true
              · rw [if_pos hd] at hstep
                cases hstep
              · rw [if_neg hd] at hstep
                have hs₁ : s₁ = consumeStaged
                    (setChain s k (⟨T, 0, v⟩ :: chainOf s k)) T k :=
                  (Option.some.inj hstep).symm
                have hsf' : P1.stepFacts s ids f (.applyWrite T k)
                    = (aset ids k (f.nextId :: P1.chainIds ids k),
                      { f with
                        creations := f.creations ++ [(f.nextId, k, T)],
                        nextId := f.nextId + 1 }) := by
                  simp [P1.stepFacts, hstaged]
                rw [hsf'] at hsf
                obtain ⟨h1, h2⟩ := Prod.mk.inj hsf
                subst h1
                subst h2
                exact traceInv_step_applyWritePut hI hreach hstep0 hs₁
                  hact hl hsf'
            | none =>
              dsimp only at hstep
              cases hch : chainOf s k with
              | nil =>
                simp only [hch] at hstep
                have hs₁ : s₁ = consumeStaged s T k :=
                  (Option.some.inj hstep).symm
                obtain ⟨vals, hM1, _hM2, _hM3, _hM4, _hM5, _hM6,
                  _hM7, _hM8, _hM9, _hM10⟩ := hI.2.2.1
                have hchids : P1.chainIds ids k = [] := by
                  have h1 := hM1 k
                  rw [hch] at h1
                  cases h2 : P1.chainIds ids k with
                  | nil => rfl
                  | cons a l =>
                    rw [h2, List.map_cons] at h1
                    cases h1
                have hsf' : P1.stepFacts s ids f (.applyWrite T k)
                    = (ids, f) := by
                  simp [P1.stepFacts, hstaged, hchids]
                rw [hsf'] at hsf
                obtain ⟨h1, h2⟩ := Prod.mk.inj hsf
                subst h1
                subst h2
                exact traceInv_step_applyWriteDeleteEmpty hI hreach
                  hstep0 hs₁ hact hsf'
              | cons hd rest =>
                simp only [hch] at hstep
                by_cases hdel : hd.deleter ≠ 0 ∧ hd.deleter ≠ T
                · rw [if_pos hdel] at hstep
                  cases hstep
                · rw [if_neg hdel] at hstep
                  have hs₁ : s₁ = consumeStaged
                      (setChain s k ({hd with deleter := T} :: rest))
                      T k :=
                    (Option.some.inj hstep).symm
                  obtain ⟨vals, hM1, _hM2, _hM3, _hM4, _hM5, _hM6,
                    _hM7, _hM8, _hM9, _hM10⟩ := hI.2.2.1
                  have h1 := hM1 k
                  rw [hch] at h1
                  cases h2 : P1.chainIds ids k with
                  | nil =>
                    rw [h2] at h1
                    cases h1
                  | cons headId restIds =>
                    rw [h2, List.map_cons] at h1
                    have hsf' : P1.stepFacts s ids f
                        (.applyWrite T k)
                        = (ids, { f with
                            marks := aset f.marks headId T }) := by
                      simp [P1.stepFacts, hstaged, h2]
                    rw [hsf'] at hsf
                    obtain ⟨h3, h4⟩ := Prod.mk.inj hsf
                    subst h3
                    subst h4
                    exact traceInv_step_applyWriteDelete hI hreach
                      hstep0 hch h2 hs₁ hact hsf'
  | commit T =>
    have hstep0 := hstep
    simp only [nextState] at hstep
    by_cases h1 : (!isActive s T || isWaiting s T) = true
    · rw [if_pos h1] at hstep
      cases hstep
    · rw [if_neg h1] at hstep
      by_cases h2 : (!(infoOf s T).staged.isEmpty) = true
      · rw [if_pos h2] at hstep
        cases hstep
      · rw [if_neg h2] at hstep
        have hs₁ : s₁ = terminate
            { s with commitSeq := s.commitSeq + 1 } T
            (.committed (s.commitSeq + 1)) :=
          (Option.some.inj hstep).symm
        have hact : isActive s T = true := by
          cases hia : isActive s T with
          | true => rfl
          | false => simp [hia] at h1
        have hsf' : P1.stepFacts s ids f (.commit T)
            = (ids, { f with
                commits := aset f.commits T (s.commitSeq + 1) }) :=
          rfl
        rw [hsf'] at hsf
        obtain ⟨h3, h4⟩ := Prod.mk.inj hsf
        subst h3
        subst h4
        exact traceInv_step_commit hI hstep0 hs₁ hact hsf'
  | abort T =>
    have hstep0 := hstep
    simp only [nextState] at hstep
    by_cases hc : (!isActive s T) = true
    · rw [if_pos hc] at hstep
      cases hstep
    · rw [if_neg hc] at hstep
      have hs₁ : s₁ = abortEffect s T := (Option.some.inj hstep).symm
      have hact : isActive s T = true := by
        cases hia : isActive s T with
        | true => rfl
        | false => simp [hia] at hc
      have hsf' : P1.stepFacts s ids f (.abort T)
          = P1.eraseFacts ids f T := rfl
      rw [hsf'] at hsf
      obtain ⟨rfl, rfl⟩ : ids₁ = (P1.eraseFacts ids f T).1
          ∧ f₁ = (P1.eraseFacts ids f T).2 :=
        ⟨congrArg Prod.fst hsf.symm, congrArg Prod.snd hsf.symm⟩
      exact traceInv_step_abort hI hstep0 hs₁ hact hsf'
  | timeoutAbort T =>
    have hstep0 := hstep
    simp only [nextState] at hstep
    by_cases hc : (!isActive s T || !isWaiting s T) = true
    · rw [if_pos hc] at hstep
      cases hstep
    · rw [if_neg hc] at hstep
      have hs₁ : s₁ = abortEffect s T := (Option.some.inj hstep).symm
      have hact : isActive s T = true := by
        cases hia : isActive s T with
        | true => rfl
        | false => simp [hia] at hc
      have hsf' : P1.stepFacts s ids f (.timeoutAbort T)
          = P1.eraseFacts ids f T := rfl
      rw [hsf'] at hsf
      obtain ⟨rfl, rfl⟩ : ids₁ = (P1.eraseFacts ids f T).1
          ∧ f₁ = (P1.eraseFacts ids f T).2 :=
        ⟨congrArg Prod.fst hsf.symm, congrArg Prod.snd hsf.symm⟩
      exact traceInv_step_abort hI hstep0 hs₁ hact hsf'
  | deadlockAbort T =>
    have hstep0 := hstep
    simp only [nextState] at hstep
    by_cases hc : (!isActive s T || !victimOk s T) = true
    · rw [if_pos hc] at hstep
      cases hstep
    · rw [if_neg hc] at hstep
      have hs₁ : s₁ = abortEffect s T := (Option.some.inj hstep).symm
      have hact : isActive s T = true := by
        cases hia : isActive s T with
        | true => rfl
        | false => simp [hia] at hc
      have hsf' : P1.stepFacts s ids f (.deadlockAbort T)
          = P1.eraseFacts ids f T := rfl
      rw [hsf'] at hsf
      obtain ⟨rfl, rfl⟩ : ids₁ = (P1.eraseFacts ids f T).1
          ∧ f₁ = (P1.eraseFacts ids f T).2 :=
        ⟨congrArg Prod.fst hsf.symm, congrArg Prod.snd hsf.symm⟩
      exact traceInv_step_abort hI hstep0 hs₁ hact hsf'
  | dropOutcome T =>
    have hstep0 := hstep
    simp only [nextState] at hstep
    cases hstT : statusOf s T with
    | committed csn =>
      simp only [hstT] at hstep
      by_cases hle : csn ≤ horizon s
      · rw [if_pos hle] at hstep
        have hs₁ : s₁ = clearStatus s T :=
          (Option.some.inj hstep).symm
        have hguard : ∀ c, statusOf s T = .committed c
            → c ≤ horizon s := by
          intro c hc2
          rw [hstT] at hc2
          cases hc2
          exact hle
        have hsf' : P1.stepFacts s ids f (.dropOutcome T)
            = (ids, f) := by
          simp [P1.stepFacts]
        rw [hsf'] at hsf
        obtain ⟨h1, h2⟩ := Prod.mk.inj hsf
        subst h1
        subst h2
        exact traceInv_step_dropOutcome hI hstep0 hs₁ hguard hsf'
      · rw [if_neg hle] at hstep
        cases hstep
    | aborted =>
      simp only [hstT] at hstep
      by_cases hc : (decide (T ∈ s.roundAborted) && s.passComplete
          && deferralsDrained s T) = true
      · rw [if_pos hc] at hstep
        have hs₁ : s₁ = clearStatus s T :=
          (Option.some.inj hstep).symm
        have hguard : ∀ c, statusOf s T = .committed c
            → c ≤ horizon s := by
          intro c hc2
          rw [hstT] at hc2
          cases hc2
        have hsf' : P1.stepFacts s ids f (.dropOutcome T)
            = (ids, f) := by
          simp [P1.stepFacts]
        rw [hsf'] at hsf
        obtain ⟨h1, h2⟩ := Prod.mk.inj hsf
        subst h1
        subst h2
        exact traceInv_step_dropOutcome hI hstep0 hs₁ hguard hsf'
      · rw [if_neg hc] at hstep
        cases hstep
    | active =>
      simp only [hstT] at hstep
      cases hstep
    | unknown =>
      simp only [hstT] at hstep
      cases hstep
  | beginCollectionRound =>
    have hstep0 := hstep
    simp only [nextState] at hstep
    have hs₁ : s₁ = { s with
        roundAborted := (akeys s.status).filter (fun x =>
          match statusOf s x with
          | .aborted => true
          | _ => false),
        passComplete := false } :=
      (Option.some.inj hstep).symm
    have hsf' : P1.stepFacts s ids f (.beginCollectionRound)
        = (ids, f) := by
      simp [P1.stepFacts]
    rw [hsf'] at hsf
    obtain ⟨h1, h2⟩ := Prod.mk.inj hsf
    subst h1
    subst h2
    refine traceInv_frame hI hstep0 rfl rfl rfl rfl rfl rfl
      ?_ ?_ ?_ ?_ ?_ ?_
    · intro k
      rw [hs₁]
      rfl
    · rw [hs₁]
    · intro x
      rw [hs₁]
      rfl
    · rw [hs₁]
    · rw [hs₁]
    · intro x
      rw [hs₁]
  | completeCollectionPass =>
    have hstep0 := hstep
    simp only [nextState] at hstep
    have hs₁ : s₁ = { s with passComplete := true } :=
      (Option.some.inj hstep).symm
    have hsf' : P1.stepFacts s ids f (.completeCollectionPass)
        = (ids, f) := by
      simp [P1.stepFacts]
    rw [hsf'] at hsf
    obtain ⟨h1, h2⟩ := Prod.mk.inj hsf
    subst h1
    subst h2
    refine traceInv_frame hI hstep0 rfl rfl rfl rfl rfl rfl
      ?_ ?_ ?_ ?_ ?_ ?_
    · intro k
      rw [hs₁]
      rfl
    · rw [hs₁]
    · intro x
      rw [hs₁]
      rfl
    · rw [hs₁]
    · rw [hs₁]
    · intro x
      rw [hs₁]
  | recordDeferral T n =>
    have hstep0 := hstep
    simp only [nextState] at hstep
    by_cases hc : (decide (T ∈ s.roundAborted)
        && decide (n ∈ s.tickets)) = true
    · rw [if_pos hc] at hstep
      have hs₁ : s₁ = { s with deferrals := s.deferrals ++ [(T, n)] } :=
        (Option.some.inj hstep).symm
      have hsf' : P1.stepFacts s ids f (.recordDeferral T n)
          = (ids, f) := by
        simp [P1.stepFacts]
      rw [hsf'] at hsf
      obtain ⟨h1, h2⟩ := Prod.mk.inj hsf
      subst h1
      subst h2
      refine traceInv_frame hI hstep0 rfl rfl rfl rfl rfl rfl
        ?_ ?_ ?_ ?_ ?_ ?_
      · intro k
        rw [hs₁]
        rfl
      · rw [hs₁]
      · intro x
        rw [hs₁]
        rfl
      · rw [hs₁]
      · rw [hs₁]
      · intro x
        rw [hs₁]
    · rw [if_neg hc] at hstep
      cases hstep
  | issueTicket n =>
    have hstep0 := hstep
    simp only [nextState] at hstep
    by_cases hc : (decide (n ∉ s.tickets)) = true
    · rw [if_pos hc] at hstep
      have hs₁ : s₁ = { s with tickets := n :: s.tickets } :=
        (Option.some.inj hstep).symm
      have hsf' : P1.stepFacts s ids f (.issueTicket n)
          = (ids, f) := by
        simp [P1.stepFacts]
      rw [hsf'] at hsf
      obtain ⟨h1, h2⟩ := Prod.mk.inj hsf
      subst h1
      subst h2
      refine traceInv_frame hI hstep0 rfl rfl rfl rfl rfl rfl
        ?_ ?_ ?_ ?_ ?_ ?_
      · intro k
        rw [hs₁]
        rfl
      · rw [hs₁]
      · intro x
        rw [hs₁]
        rfl
      · rw [hs₁]
      · rw [hs₁]
      · intro x
        rw [hs₁]
    · rw [if_neg hc] at hstep
      cases hstep
  | retireTicket n =>
    have hstep0 := hstep
    simp only [nextState] at hstep
    by_cases hc : (decide (n ∈ s.tickets)) = true
    · rw [if_pos hc] at hstep
      have hs₁ : s₁ = { s with
          tickets := s.tickets.filter (fun m => m != n) } :=
        (Option.some.inj hstep).symm
      have hsf' : P1.stepFacts s ids f (.retireTicket n)
          = (ids, f) := by
        simp [P1.stepFacts]
      rw [hsf'] at hsf
      obtain ⟨h1, h2⟩ := Prod.mk.inj hsf
      subst h1
      subst h2
      refine traceInv_frame hI hstep0 rfl rfl rfl rfl rfl rfl
        ?_ ?_ ?_ ?_ ?_ ?_
      · intro k
        rw [hs₁]
        rfl
      · rw [hs₁]
      · intro x
        rw [hs₁]
        rfl
      · rw [hs₁]
      · rw [hs₁]
      · intro x
        rw [hs₁]
    · rw [if_neg hc] at hstep
      cases hstep

/-- The trace invariant holds at the end of every lockstep
trace. -/
theorem traceInv_run {ls : List Label} {s : State}
    {ids : List (Key × List Nat)} {f : P1.Facts} {s' : State}
    {ids' : List (Key × List Nat)} {f' : P1.Facts}
    (hreach : Reachable s) (hI : TraceInv s ids f)
    (h : traceFrom s ids f ls = some (s', ids', f')) :
    TraceInv s' ids' f' := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    exact hI
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      have hnone : traceFrom s ids f (l :: ls) = none := by
        simp [traceFrom, hns]
      rw [hnone] at h
      cases h
    | some s₁ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₁ f₁ =>
        have htf : traceFrom s ids f (l :: ls)
            = traceFrom s₁ ids₁ f₁ ls := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h
        have hI1 : TraceInv s₁ ids₁ f₁ :=
          traceInv_step hI hreach hns hsf
        have hreach1 : Reachable s₁ := by
          obtain ⟨ls₀, hls₀⟩ := hreach
          exact ⟨ls₀ ++ [l],
            runFrom_append_step initialState l [] hls₀ hns rfl⟩
        exact ih hreach1 hI1 h

/-- The trace invariant at the facts of any label list: the
longest enabled prefix is an execution reaching the state, and
the invariant transports along `factsOf_prefix`. -/
theorem traceInv_factsOf (ls : List Label) :
    ∃ s' ids' ls₀, (∃ rest, ls = ls₀ ++ rest) ∧ Execution ls₀ s'
      ∧ TraceInv s' ids' (P1.factsOf ls) := by
  obtain ⟨ls₀, s₀, ⟨rest, hrest⟩, hexec, hfacts⟩ := factsOf_prefix ls
  obtain ⟨ids₀, f₀, htf, htr⟩ := traceFrom_complete hexec
  have hI : TraceInv s₀ ids₀ (P1.factsOf ls₀) := by
    have h := traceInv_run (s := initialState) ⟨[], rfl⟩
      traceInv_initial htf
    have e : P1.factsOf ls₀ = f₀ := htr
    exact e.symm ▸ h
  exact ⟨s₀, ids₀, ls₀, ⟨rest, hrest⟩, hexec, hfacts.symm ▸ hI⟩

/-- `mkRead` unfolded: the anchor is the `walkChain` result. -/
theorem mkRead_eq (s : State) (ids : List (Key × List Nat))
    (f : P1.Facts) (T : TxId) (k : Key) :
    P1.mkRead s ids f T k
      = match P1.walkChain s.status (snapshotOf s T) T f
          (P1.chainIds ids k) with
        | some (id, vis) => (⟨T, k, snapshotOf s T, some id, vis,
            P1.creOf f id⟩ : P1.ReadEvent)
        | none => (⟨T, k, snapshotOf s T, none, false, 0⟩ :
            P1.ReadEvent) := rfl

theorem mkRead_reader (s : State) (ids : List (Key × List Nat))
    (f : P1.Facts) (T : TxId) (k : Key) :
    (P1.mkRead s ids f T k).reader = T := by
  rw [mkRead_eq]
  cases P1.walkChain s.status (snapshotOf s T) T f
    (P1.chainIds ids k) <;> rfl

theorem mkRead_key (s : State) (ids : List (Key × List Nat))
    (f : P1.Facts) (T : TxId) (k : Key) :
    (P1.mkRead s ids f T k).key = k := by
  rw [mkRead_eq]
  cases P1.walkChain s.status (snapshotOf s T) T f
    (P1.chainIds ids k) <;> rfl

theorem mkRead_snap (s : State) (ids : List (Key × List Nat))
    (f : P1.Facts) (T : TxId) (k : Key) :
    (P1.mkRead s ids f T k).snap = snapshotOf s T := by
  rw [mkRead_eq]
  cases P1.walkChain s.status (snapshotOf s T) T f
    (P1.chainIds ids k) <;> rfl

/-- The anchor of a `mkRead` is exactly the `walkChain` stop. -/
theorem mkRead_anchor_spec (s : State)
    (ids : List (Key × List Nat)) (f : P1.Facts) (T : TxId)
    (k : Key) :
    ((P1.mkRead s ids f T k).anchor = none
      ∧ P1.walkChain s.status (snapshotOf s T) T f
          (P1.chainIds ids k) = none)
    ∨ ∃ id vis, (P1.mkRead s ids f T k).anchor = some id
      ∧ (P1.mkRead s ids f T k).anchorVisible = vis
      ∧ (P1.mkRead s ids f T k).anchorCreator = P1.creOf f id
      ∧ P1.walkChain s.status (snapshotOf s T) T f
          (P1.chainIds ids k) = some (id, vis) := by
  rw [mkRead_eq]
  cases h : P1.walkChain s.status (snapshotOf s T) T f
    (P1.chainIds ids k) with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some p =>
    obtain ⟨id, vis⟩ := p
    exact Or.inr ⟨id, vis, rfl, rfl, rfl, rfl⟩

/-- How one `stepFacts` step changes `creations` and `nextId`:
only an applyWrite-put appends, with the fresh id. -/
theorem stepFacts_creations_nextId (s : State)
    (ids : List (Key × List Nat)) (f : P1.Facts) (l : Label) :
    ((P1.stepFacts s ids f l).2.creations = f.creations
      ∧ (P1.stepFacts s ids f l).2.nextId = f.nextId)
    ∨ ∃ k T, l = .applyWrite T k
      ∧ (P1.stepFacts s ids f l).2.creations
        = f.creations ++ [(f.nextId, k, T)]
      ∧ (P1.stepFacts s ids f l).2.nextId = f.nextId + 1 := by
  cases l with
  | applyWrite T k =>
    cases hst : alookup (infoOf s T).staged k with
    | some sv =>
      cases sv with
      | some v =>
        refine Or.inr ⟨k, T, rfl, ?_, ?_⟩ <;>
          simp [P1.stepFacts, hst]
      | none =>
        refine Or.inl ⟨?_, ?_⟩ <;>
          cases hch : P1.chainIds ids k <;>
          simp [P1.stepFacts, hst, hch]
    | none =>
      refine Or.inl ⟨?_, ?_⟩ <;> simp [P1.stepFacts, hst]
  | abort T =>
    refine Or.inl ⟨?_, ?_⟩ <;> rfl
  | timeoutAbort T =>
    refine Or.inl ⟨?_, ?_⟩ <;> rfl
  | deadlockAbort T =>
    refine Or.inl ⟨?_, ?_⟩ <;> rfl
  | get T k v =>
    refine Or.inl ⟨?_, ?_⟩ <;>
      cases hst : alookup (infoOf s T).staged k <;>
      simp [P1.stepFacts, hst]
  | scan T lo hi r =>
    refine Or.inl ⟨?_, ?_⟩ <;> rfl
  | _ =>
    refine Or.inl ⟨?_, ?_⟩ <;> rfl

/-- How one `stepFacts` step changes `commits`: only a commit
step records, with the pre-state's next csn. -/
theorem stepFacts_commits (s : State)
    (ids : List (Key × List Nat)) (f : P1.Facts) (l : Label) :
    (P1.stepFacts s ids f l).2.commits = f.commits
    ∨ ∃ T, l = .commit T
      ∧ (P1.stepFacts s ids f l).2.commits
        = aset f.commits T (s.commitSeq + 1) := by
  cases l with
  | commit T =>
    exact Or.inr ⟨T, rfl, rfl⟩
  | applyWrite T k =>
    refine Or.inl ?_
    cases hst : alookup (infoOf s T).staged k with
    | some sv =>
      cases sv with
      | some v => simp [P1.stepFacts, hst]
      | none =>
        cases hch : P1.chainIds ids k <;>
          simp [P1.stepFacts, hst, hch]
    | none => simp [P1.stepFacts, hst]
  | get T k v =>
    refine Or.inl ?_
    cases hst : alookup (infoOf s T).staged k <;>
      simp [P1.stepFacts, hst]
  | abort T =>
    exact Or.inl rfl
  | timeoutAbort T =>
    exact Or.inl rfl
  | deadlockAbort T =>
    exact Or.inl rfl
  | _ =>
    exact Or.inl rfl

/-- How one `stepFacts` step changes `marks`: only an
applyWrite-delete records (aset of the chain head) and the
abort steps filter. -/
theorem stepFacts_marks (s : State)
    (ids : List (Key × List Nat)) (f : P1.Facts) (l : Label) :
    (P1.stepFacts s ids f l).2.marks = f.marks
    ∨ (∃ k T headId restIds, l = .applyWrite T k
        ∧ (P1.stepFacts s ids f l).2.marks = aset f.marks headId T
        ∧ P1.chainIds ids k = headId :: restIds
        ∧ alookup (infoOf s T).staged k = some none)
    ∨ (∃ T, (l = .abort T ∨ l = .timeoutAbort T
          ∨ l = .deadlockAbort T)
        ∧ (P1.stepFacts s ids f l).2.marks
          = f.marks.filter (fun p => p.2 != T
              && P1.creOf f p.1 != T)) := by
  cases l with
  | applyWrite T k =>
    cases hst : alookup (infoOf s T).staged k with
    | some sv =>
      cases sv with
      | some v =>
        refine Or.inl ?_
        simp [P1.stepFacts, hst]
      | none =>
        cases hch : P1.chainIds ids k with
        | nil =>
          refine Or.inl ?_
          simp [P1.stepFacts, hst, hch]
        | cons headId restIds =>
          refine Or.inr (Or.inl ⟨k, T, headId, restIds, rfl, ?_,
            hch, hst⟩)
          simp [P1.stepFacts, hst, hch]
    | none =>
      refine Or.inl ?_
      simp [P1.stepFacts, hst]
  | abort T =>
    exact Or.inr (Or.inr ⟨T, Or.inl rfl, rfl⟩)
  | timeoutAbort T =>
    exact Or.inr (Or.inr ⟨T, Or.inr (Or.inl rfl), rfl⟩)
  | deadlockAbort T =>
    exact Or.inr (Or.inr ⟨T, Or.inr (Or.inr rfl), rfl⟩)
  | get T k v =>
    refine Or.inl ?_
    cases hst : alookup (infoOf s T).staged k <;>
      simp [P1.stepFacts, hst]
  | _ =>
    exact Or.inl rfl

/-- How one `stepFacts` step changes `reads`: only get/scan
append, and every appended event is an `mkRead` of the step's
reader. -/
theorem stepFacts_reads (s : State)
    (ids : List (Key × List Nat)) (f : P1.Facts) (l : Label)
    {ev : P1.ReadEvent}
    (he : ev ∈ (P1.stepFacts s ids f l).2.reads) :
    ev ∈ f.reads
    ∨ (∃ T k v, l = .get T k v
        ∧ ev = P1.mkRead s ids f T k ∧ ev.reader = T)
    ∨ (∃ T lo hi r, l = .scan T lo hi r
        ∧ ev = P1.mkRead s ids f T ev.key ∧ ev.reader = T) := by
  cases l with
  | get T k v =>
    cases hst : alookup (infoOf s T).staged k with
    | some sv =>
      refine Or.inl ?_
      have e : (P1.stepFacts s ids f (.get T k v)).2.reads
          = f.reads := by
        simp [P1.stepFacts, hst]
      rwa [e] at he
    | none =>
      have e : (P1.stepFacts s ids f (.get T k v)).2.reads
          = f.reads ++ [P1.mkRead s ids f T k] := by
        simp [P1.stepFacts, hst]
      rw [e, List.mem_append] at he
      cases he with
      | inl h => exact Or.inl h
      | inr h =>
        have hev : ev = P1.mkRead s ids f T k :=
          List.mem_singleton.mp h
        have hkey : ev.key = k := by
          rw [hev, mkRead_key]
        refine Or.inr (Or.inl ⟨T, k, v, rfl, ?_, ?_⟩)
        · exact hev
        · rw [hev, mkRead_reader]
  | scan T lo hi r =>
    have e : (P1.stepFacts s ids f (.scan T lo hi r)).2.reads
        = f.reads ++ ((akeys s.content).filter
            (fun k => decide (lo ≤ k ∧ k < hi))
          ++ (akeys (infoOf s T).staged).filter
            (fun k => decide (lo ≤ k ∧ k < hi))).eraseDups.filterMap
          (fun k => match alookup (infoOf s T).staged k with
            | some _ => none
            | none => some (P1.mkRead s ids f T k)) := rfl
    rw [e, List.mem_append] at he
    cases he with
    | inl h => exact Or.inl h
    | inr h =>
      obtain ⟨k', _hk', hfm⟩ := List.mem_filterMap.mp h
      cases hst : alookup (infoOf s T).staged k' with
      | some sv =>
        rw [hst] at hfm
        cases hfm
      | none =>
        rw [hst] at hfm
        have hev : P1.mkRead s ids f T k' = ev :=
          Option.some.inj hfm
        have hkey : ev.key = k' := by
          rw [← hev, mkRead_key]
        refine Or.inr (Or.inr ⟨T, lo, hi, r, rfl, ?_, ?_⟩)
        · rw [hkey]
          exact hev.symm
        · rw [← hev, mkRead_reader]
  | applyWrite T k =>
    refine Or.inl ?_
    have e : (P1.stepFacts s ids f (.applyWrite T k)).2.reads
        = f.reads := by
      cases hst : alookup (infoOf s T).staged k with
      | some sv =>
        cases sv with
        | some v => simp [P1.stepFacts, hst]
        | none =>
          cases hch : P1.chainIds ids k <;>
            simp [P1.stepFacts, hst, hch]
      | none => simp [P1.stepFacts, hst]
    rwa [e] at he
  | abort T =>
    exact Or.inl he
  | timeoutAbort T =>
    exact Or.inl he
  | deadlockAbort T =>
    exact Or.inl he
  | _ =>
    exact Or.inl he

/-- A trace over a concatenated label list splits at the
join. -/
theorem traceFrom_split {s : State}
    {ids : List (Key × List Nat)} {f : P1.Facts}
    {ls₁ ls₂ : List Label} {s' : State}
    {ids' : List (Key × List Nat)} {f' : P1.Facts}
    (h : traceFrom s ids f (ls₁ ++ ls₂) = some (s', ids', f')) :
    ∃ s_m ids_m f_m, traceFrom s ids f ls₁ = some (s_m, ids_m, f_m)
      ∧ traceFrom s_m ids_m f_m ls₂ = some (s', ids', f') := by
  induction ls₁ generalizing s ids f with
  | nil => exact ⟨s, ids, f, rfl, h⟩
  | cons l ls₁ ih =>
    cases hns : nextState s l with
    | none =>
      have hnone : traceFrom s ids f ((l :: ls₁) ++ ls₂)
          = none := by
        simp [traceFrom, hns]
      rw [hnone] at h
      cases h
    | some s₁ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₁ f₁ =>
        have htf : traceFrom s ids f ((l :: ls₁) ++ ls₂)
            = traceFrom s₁ ids₁ f₁ (ls₁ ++ ls₂) := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h
        obtain ⟨s_m, ids_m, f_m, h1, h2⟩ := ih h
        refine ⟨s_m, ids_m, f_m, ?_, h2⟩
        have htf1 : traceFrom s ids f (l :: ls₁)
            = traceFrom s₁ ids₁ f₁ ls₁ := by
          simp [traceFrom, hns, hsf]
        rw [htf1]
        exact h1

/-- `commitSeq` is monotone along a trace. -/
theorem commitSeq_mono_traceFrom {s : State}
    {ids : List (Key × List Nat)} {f : P1.Facts}
    {ls : List Label} {s' : State}
    {ids' : List (Key × List Nat)} {f' : P1.Facts}
    (h : traceFrom s ids f ls = some (s', ids', f')) :
    s.commitSeq ≤ s'.commitSeq := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    exact Nat.le_refl _
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      simp [traceFrom, hns] at h
    | some s₁ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₁ f₁ =>
        have htf : traceFrom s ids f (l :: ls)
            = traceFrom s₁ ids₁ f₁ ls := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h
        exact Nat.le_trans (commitSeq_step_mono l hns) (ih h)

/-- Along a trace, `creations` grows by appends of entries
whose ids are at least the starting `nextId`. -/
theorem creations_append_form {s : State}
    {ids : List (Key × List Nat)} {f : P1.Facts}
    {ls : List Label} {s' : State}
    {ids' : List (Key × List Nat)} {f' : P1.Facts}
    (h : traceFrom s ids f ls = some (s', ids', f')) :
    ∃ extra, f'.creations = f.creations ++ extra
      ∧ ∀ e ∈ extra, f.nextId ≤ e.1 := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    exact ⟨[], by simp, by simp⟩
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      simp [traceFrom, hns] at h
    | some s₁ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₁ f₁ =>
        have htf : traceFrom s ids f (l :: ls)
            = traceFrom s₁ ids₁ f₁ ls := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h
        obtain ⟨extra, hextra, hge⟩ := ih h
        have hf₁ : (P1.stepFacts s ids f l).2 = f₁ :=
          congrArg Prod.snd hsf
        cases stepFacts_creations_nextId s ids f l with
        | inl hstep =>
          refine ⟨extra, ?_, ?_⟩
          · rw [hextra, ← hf₁, hstep.1]
          · intro e he
            have e2 : f₁.nextId = f.nextId := by
              rw [← hf₁]
              exact hstep.2
            exact Nat.le_trans (Nat.le_of_eq e2.symm) (hge e he)
        | inr hstep =>
          obtain ⟨k, T, _hl, hcre, hnext⟩ := hstep
          refine ⟨(f.nextId, k, T) :: extra, ?_, ?_⟩
          · rw [hextra, ← hf₁, hcre]
            simp
          · intro e he
            cases List.mem_cons.mp he with
            | inl h1 =>
              rw [h1]
              exact Nat.le_refl _
            | inr h1 =>
              have h2 : f₁.nextId ≤ e.1 := hge e h1
              rw [← hf₁, hnext] at h2
              exact Nat.le_trans (Nat.le_succ _) h2

/-- How one `stepFacts` step changes `snaps`: only a begin
step records, with the pre-state's commit sequence. -/
theorem stepFacts_snaps (s : State)
    (ids : List (Key × List Nat)) (f : P1.Facts) (l : Label) :
    (P1.stepFacts s ids f l).2.snaps = f.snaps
    ∨ ∃ T, l = .begin T
      ∧ (P1.stepFacts s ids f l).2.snaps
        = aset f.snaps T s.commitSeq := by
  cases l with
  | begin T =>
    exact Or.inr ⟨T, rfl, rfl⟩
  | applyWrite T k =>
    refine Or.inl ?_
    cases hst : alookup (infoOf s T).staged k with
    | some sv =>
      cases sv with
      | some v => simp [P1.stepFacts, hst]
      | none =>
        cases hch : P1.chainIds ids k <;>
          simp [P1.stepFacts, hst, hch]
    | none => simp [P1.stepFacts, hst]
  | get T k v =>
    refine Or.inl ?_
    cases hst : alookup (infoOf s T).staged k <;>
      simp [P1.stepFacts, hst]
  | abort T =>
    exact Or.inl rfl
  | timeoutAbort T =>
    exact Or.inl rfl
  | deadlockAbort T =>
    exact Or.inl rfl
  | _ =>
    exact Or.inl rfl

/-- A commit step's transaction is active. -/
theorem isActive_of_commit_step {s : State} {T : TxId}
    {s₁ : State} (h : nextState s (.commit T) = some s₁) :
    isActive s T = true := by
  simp only [nextState] at h
  by_cases hg : (!isActive s T || isWaiting s T) = true
  · rw [if_pos hg] at h
    cases h
  · rw [if_neg hg] at h
    by_cases hg2 : (!(infoOf s T).staged.isEmpty) = true
    · rw [if_pos hg2] at h
      cases h
    · cases hia : isActive s T with
      | true => rfl
      | false => simp [hia] at hg

/-- A begin step's transaction was not burned. -/
theorem not_burned_of_begin_step {s : State} {T : TxId}
    {s₁ : State} (h : nextState s (.begin T) = some s₁) :
    T ∉ s.burned := by
  simp only [nextState] at h
  by_cases hc : T ≠ 0 ∧ T ∉ s.burned ∧ T ∉ akeys s.status
      ∧ T ∉ akeys s.infos ∧ T ∉ s.registry
      ∧ s.registry.length < 1000
  · exact hc.2.1
  · rw [if_neg hc] at h
    cases h

/-- A delete step (applyWrite with staged `none` on a nonempty
chain): the head version's deleter is `0` or the applier. -/
theorem applyWrite_delete_guard {s : State} {T : TxId}
    {k : Key} {s₁ : State}
    (h : nextState s (.applyWrite T k) = some s₁)
    (hstaged : alookup (infoOf s T).staged k = some none)
    {hd : Version} {rest : List Version}
    (hch : chainOf s k = hd :: rest) :
    hd.deleter = 0 ∨ hd.deleter = T := by
  simp only [nextState] at h
  by_cases hg : (!isActive s T || isWaiting s T) = true
  · rw [if_pos hg] at h
    cases h
  · rw [if_neg hg] at h
    rw [hstaged] at h
    dsimp only at h
    by_cases hl : lockHolder s k ≠ some T
    · rw [if_pos hl] at h
      cases h
    · rw [if_neg hl] at h
      by_cases hf : (!fcwCreatorOk s T (chainOf s k)) = true
      · rw [if_pos hf] at h
        cases h
      · rw [if_neg hf] at h
        rw [hch] at h
        dsimp only at h
        by_cases hdel : hd.deleter ≠ 0 ∧ hd.deleter ≠ T
        · rw [if_pos hdel] at h
          cases h
        · cases Decidable.em (hd.deleter = 0) with
          | inl h0 => exact Or.inl h0
          | inr h0 =>
            refine Or.inr ?_
            cases Decidable.em (hd.deleter = T) with
            | inl hT => exact hT
            | inr hT => exact absurd ⟨h0, hT⟩ hdel

/-- One step: a chain member afterwards was a member before,
or is the step's fresh id. -/
theorem chainIds_stepFacts_subset {s : State}
    {ids : List (Key × List Nat)} {f : P1.Facts} (l : Label)
    {id : Nat} {k : Key}
    (h : id ∈ P1.chainIds (P1.stepFacts s ids f l).1 k) :
    id ∈ P1.chainIds ids k ∨ id = f.nextId := by
  cases l with
  | applyWrite T k' =>
    cases hst : alookup (infoOf s T).staged k' with
    | some sv =>
      cases sv with
      | some v =>
        have e : (P1.stepFacts s ids f (.applyWrite T k')).1
            = aset ids k' (f.nextId :: P1.chainIds ids k') := by
          simp [P1.stepFacts, hst]
        rw [e] at h
        by_cases hk : k = k'
        · subst hk
          rw [chainIds_aset_self] at h
          cases h with
          | head => exact Or.inr rfl
          | tail _ hm => exact Or.inl hm
        · rw [chainIds_aset_of_ne _ _ _ hk] at h
          exact Or.inl h
      | none =>
        have e : (P1.stepFacts s ids f (.applyWrite T k')).1
            = ids := by
          cases hch : P1.chainIds ids k' <;>
            simp [P1.stepFacts, hst, hch]
        rw [e] at h
        exact Or.inl h
    | none =>
      have e : (P1.stepFacts s ids f (.applyWrite T k')).1
          = ids := by
        simp [P1.stepFacts, hst]
      rw [e] at h
      exact Or.inl h
  | abort T =>
    have e : (P1.stepFacts s ids f (.abort T)).1
        = (P1.eraseFacts ids f T).1 := rfl
    rw [e, chainIds_eraseFacts] at h
    exact Or.inl (List.mem_filter.mp h).1
  | timeoutAbort T =>
    have e : (P1.stepFacts s ids f (.timeoutAbort T)).1
        = (P1.eraseFacts ids f T).1 := rfl
    rw [e, chainIds_eraseFacts] at h
    exact Or.inl (List.mem_filter.mp h).1
  | deadlockAbort T =>
    have e : (P1.stepFacts s ids f (.deadlockAbort T)).1
        = (P1.eraseFacts ids f T).1 := rfl
    rw [e, chainIds_eraseFacts] at h
    exact Or.inl (List.mem_filter.mp h).1
  | begin T =>
    exact Or.inl (by simpa [P1.stepFacts] using h)
  | commit T =>
    exact Or.inl (by simpa [P1.stepFacts] using h)
  | get T k' v =>
    cases hst : alookup (infoOf s T).staged k' with
    | some sv =>
      exact Or.inl (by simpa [P1.stepFacts, hst] using h)
    | none =>
      exact Or.inl (by simpa [P1.stepFacts, hst] using h)
  | scan T lo hi r =>
    exact Or.inl (by simpa [P1.stepFacts] using h)
  | stage T k' v =>
    exact Or.inl (by simpa [P1.stepFacts] using h)
  | stageDelete T k' =>
    exact Or.inl (by simpa [P1.stepFacts] using h)
  | acquire T k' =>
    exact Or.inl (by simpa [P1.stepFacts] using h)
  | dropOutcome T =>
    exact Or.inl (by simpa [P1.stepFacts] using h)
  | beginCollectionRound =>
    exact Or.inl (by simpa [P1.stepFacts] using h)
  | completeCollectionPass =>
    exact Or.inl (by simpa [P1.stepFacts] using h)
  | recordDeferral T n =>
    exact Or.inl (by simpa [P1.stepFacts] using h)
  | issueTicket n =>
    exact Or.inl (by simpa [P1.stepFacts] using h)
  | retireTicket n =>
    exact Or.inl (by simpa [P1.stepFacts] using h)

/-- Backwards along a trace, a chain member either was a
member at the start or was created at some step of the
trace. -/
theorem chain_mem_back (hI : TraceInv s ids f)
    (hreach : Reachable s)
    (h : traceFrom s ids f ls = some (s', ids', f'))
    {id : Nat} {k : Key} (hmem : id ∈ P1.chainIds ids' k) :
    id ∈ P1.chainIds ids k
    ∨ ∃ ls₁ l ls₂ s_c ids_c f_c,
        ls = ls₁ ++ l :: ls₂
        ∧ traceFrom s ids f ls₁ = some (s_c, ids_c, f_c)
        ∧ id = f_c.nextId := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    exact Or.inl hmem
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      simp [traceFrom, hns] at h
    | some s₁ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₁ f₁ =>
        have htf : traceFrom s ids f (l :: ls)
            = traceFrom s₁ ids₁ f₁ ls := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h
        have hI₁ : TraceInv s₁ ids₁ f₁ :=
          traceInv_step hI hreach hns hsf
        have hreach₁ : Reachable s₁ := by
          obtain ⟨ls₀, hls₀⟩ := hreach
          exact ⟨ls₀ ++ [l],
            runFrom_append_step initialState l [] hls₀ hns rfl⟩
        cases ih hI₁ hreach₁ h with
        | inl h1 =>
          have h1' : id ∈ P1.chainIds
              (P1.stepFacts s ids f l).1 k := by
            rw [hsf]
            exact h1
          cases chainIds_stepFacts_subset l h1' with
          | inl h2 => exact Or.inl h2
          | inr h2 =>
            exact Or.inr ⟨[], l, ls, s, ids, f, rfl, rfl, h2⟩
        | inr h1 =>
          obtain ⟨ls₁, l', ls₂, s_c, ids_c, f_c, hdecomp, hpre,
            hid⟩ := h1
          exact Or.inr ⟨l :: ls₁, l', ls₂, s_c, ids_c, f_c,
            by rw [hdecomp]; rfl, by
              have htf1 : traceFrom s ids f (l :: ls₁)
                  = traceFrom s₁ ids₁ f₁ ls₁ := by
                simp [traceFrom, hns, hsf]
              rw [htf1]
              exact hpre, hid⟩

/-- `TraceInv` and reachability transport along any trace
segment. -/
theorem traceInv_run_from (hI : TraceInv s ids f)
    (hreach : Reachable s)
    (h : traceFrom s ids f ls = some (s', ids', f')) :
    TraceInv s' ids' f' ∧ Reachable s' := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    exact ⟨hI, hreach⟩
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      simp [traceFrom, hns] at h
    | some s₁ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₁ f₁ =>
        have htf : traceFrom s ids f (l :: ls)
            = traceFrom s₁ ids₁ f₁ ls := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h
        have hI₁ : TraceInv s₁ ids₁ f₁ :=
          traceInv_step hI hreach hns hsf
        have hreach₁ : Reachable s₁ := by
          obtain ⟨ls₀, hls₀⟩ := hreach
          exact ⟨ls₀ ++ [l],
            runFrom_append_step initialState l [] hls₀ hns rfl⟩
        exact ih hI₁ hreach₁ h

/-- Trace composition. -/
theorem traceFrom_append (hI : TraceInv s ids f)
    (hreach : Reachable s)
    (h₁ : traceFrom s ids f ls₁ = some (s₁, ids₁, f₁))
    (h₂ : traceFrom s₁ ids₁ f₁ ls₂ = some (s₂, ids₂, f₂)) :
    traceFrom s ids f (ls₁ ++ ls₂) = some (s₂, ids₂, f₂) := by
  induction ls₁ generalizing s ids f with
  | nil =>
    cases h₁
    exact h₂
  | cons l ls₁ ih =>
    cases hns : nextState s l with
    | none =>
      simp [traceFrom, hns] at h₁
    | some s₃ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₃ f₃ =>
        have htf : traceFrom s ids f (l :: ls₁)
            = traceFrom s₃ ids₃ f₃ ls₁ := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h₁
        have hI₃ : TraceInv s₃ ids₃ f₃ :=
          traceInv_step hI hreach hns hsf
        have hreach₃ : Reachable s₃ := by
          obtain ⟨ls₀, hls₀⟩ := hreach
          exact ⟨ls₀ ++ [l],
            runFrom_append_step initialState l [] hls₀ hns rfl⟩
        have happ := ih hI₃ hreach₃ h₁
        have htf2 : traceFrom s ids f ((l :: ls₁) ++ ls₂)
            = traceFrom s₃ ids₃ f₃ (ls₁ ++ ls₂) := by
          simp [traceFrom, hns, hsf]
        rw [htf2]
        exact happ

/-- Strengthened induction: once aborted (or dropped), a
transaction never enters the committed list, its status
stays aborted-or-unknown, and it stays burned. -/
theorem aborted_not_committed_aux (hI : TraceInv s ids f)
    (hreach : Reachable s)
    (h : traceFrom s ids f ls = some (s', ids', f'))
    {T : TxId}
    (hst : statusOf s T = .aborted
      ∨ statusOf s T = .unknown)
    (hburned : T ∈ s.burned)
    (hnc : T ∉ P1.committedList f) :
    T ∉ P1.committedList f'
    ∧ (statusOf s' T = .aborted ∨ statusOf s' T = .unknown)
    ∧ T ∈ s'.burned := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    exact ⟨hnc, hst, hburned⟩
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      simp [traceFrom, hns] at h
    | some s₁ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₁ f₁ =>
        have htf : traceFrom s ids f (l :: ls)
            = traceFrom s₁ ids₁ f₁ ls := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h
        have hI₁ : TraceInv s₁ ids₁ f₁ :=
          traceInv_step hI hreach hns hsf
        have hreach₁ : Reachable s₁ := by
          obtain ⟨ls₀, hls₀⟩ := hreach
          exact ⟨ls₀ ++ [l],
            runFrom_append_step initialState l [] hls₀ hns rfl⟩
        -- the three components at the intermediate point
        have hnc₁ : T ∉ P1.committedList f₁ := by
          intro hmem
          have hf₁ : (P1.stepFacts s ids f l).2 = f₁ :=
            congrArg Prod.snd hsf
          have hmem' : T ∈ P1.committedList
              (P1.stepFacts s ids f l).2 := hf₁.symm ▸ hmem
          cases stepFacts_commits s ids f l with
          | inl heq =>
            have hcl : P1.committedList (P1.stepFacts s ids f l).2
                = ((P1.stepFacts s ids f l).2.commits).map
                  Prod.fst := rfl
            rw [hcl, heq] at hmem'
            exact hnc hmem'
          | inr hform =>
            obtain ⟨U, hl, heq⟩ := hform
            obtain ⟨c, hc⟩ := (mem_committedList).mp hmem'
            rw [heq] at hc
            obtain ⟨hkndC, -, -, -, -, -, -, -, -, -⟩ :=
              hI.2.2.2.1
            cases (mem_aset hkndC).mp hc with
            | inl hcase =>
              obtain ⟨hTU, -⟩ := hcase
              have hact : isActive s T = true := by
                subst hTU
                rw [hl] at hns
                exact isActive_of_commit_step hns
              have hst' : statusOf s T = .active :=
                isActive_iff.mp hact
              cases hst with
              | inl hab =>
                rw [hab] at hst'
                cases hst'
              | inr hun =>
                rw [hun] at hst'
                cases hst'
            | inr hcase =>
              exact hnc ((mem_committedList).mpr ⟨c, hcase.1⟩)
        have hst₁ : statusOf s₁ T = .aborted
            ∨ statusOf s₁ T = .unknown := by
          have hstep0 : nextState s l = some s₁ := hns
          cases statusOf_step_spec l hstep0 with
          | inl hfr =>
            rw [hfr T]
            exact hst
          | inr hrest =>
            cases hrest with
            | inl hcase =>
              obtain ⟨U, hl, -, -, hfr⟩ := hcase
              rw [hfr T]
              by_cases hTU : T = U
              · subst hTU
                have hnb : T ∉ s.burned := by
                  rw [hl] at hns
                  exact not_burned_of_begin_step hns
                exact absurd hburned hnb
              · rw [if_neg hTU]
                exact hst
            | inr hrest =>
              cases hrest with
              | inl hcase =>
                obtain ⟨U, hl, hact, hfr⟩ := hcase
                rw [hfr T]
                by_cases hTU : T = U
                · subst hTU
                  cases hst with
                  | inl hab =>
                    rw [hab] at hact
                    cases hact
                  | inr hun =>
                    rw [hun] at hact
                    cases hact
                · rw [if_neg hTU]
                  exact hst
              | inr hrest =>
                cases hrest with
                | inl hcase =>
                  obtain ⟨U, -, -, hfr⟩ := hcase
                  rw [hfr T]
                  by_cases hTU : T = U
                  · subst hTU
                    exact Or.inl (if_pos rfl)
                  · rw [if_neg hTU]
                    exact hst
                | inr hcase =>
                  obtain ⟨U, -, hfr⟩ := hcase
                  rw [hfr T]
                  by_cases hTU : T = U
                  · subst hTU
                    exact Or.inr (if_pos rfl)
                  · rw [if_neg hTU]
                    exact hst
        have hburned₁ : T ∈ s₁.burned :=
          burned_step_mono l hns hburned
        exact ih hI₁ hreach₁ h hst₁ hburned₁ hnc₁

/-- An aborted transaction is never in the committed list
at any later trace point. -/
theorem aborted_not_committed (hI : TraceInv s ids f)
    (hreach : Reachable s)
    (h : traceFrom s ids f ls = some (s', ids', f'))
    {T : TxId} (hst : statusOf s T = .aborted) :
    T ∉ P1.committedList f' := by
  have hmem : (T, TxStatus.aborted) ∈ s.status := by
    have hso : statusOf s T
        = (alookup s.status T).getD TxStatus.unknown := rfl
    cases ha : alookup s.status T with
    | none =>
      rw [ha] at hso
      rw [hso] at hst
      cases hst
    | some st =>
      rw [ha] at hso
      have hst2 : st = TxStatus.aborted := by
        have h2 : (some st).getD TxStatus.unknown = st := rfl
        rw [h2] at hso
        rw [← hso]
        exact hst
      have hm := mem_of_alookup ha
      rw [hst2] at hm
      exact hm
  have hburned : T ∈ s.burned :=
    hI.1.burnedCoherence.status _ hmem
  have hnc : T ∉ P1.committedList f := by
    intro hmem2
    obtain ⟨c, hc⟩ := (mem_committedList).mp hmem2
    obtain ⟨hkndC, -, -, -, hC3, -, -, -, -, -, -⟩ :=
      hI.2.2.2.1
    have hlk : alookup f.commits T = some c :=
      alookup_of_mem hkndC hc
    cases hC3 T c hlk with
    | inl hcom =>
      rw [hcom] at hst
      cases hst
    | inr hna =>
      exact hna (mem_akeys_of_mem hmem)
  exact (aborted_not_committed_aux hI hreach h (Or.inl hst)
    hburned hnc).1

/-- Trichotomy for two one-step decompositions of the same
label list. -/
theorem decomp_compare {l₁ l₂ : Label} :
    ∀ {ls ls₁ ls₂ ls₃ ls₄ : List Label},
    ls = ls₁ ++ l₁ :: ls₂ → ls = ls₃ ++ l₂ :: ls₄ →
    (ls₁ = ls₃ ∧ l₁ = l₂ ∧ ls₂ = ls₄)
    ∨ (∃ mid, ls₃ = ls₁ ++ l₁ :: mid ∧ ls₂ = mid ++ l₂ :: ls₄)
    ∨ (∃ mid, ls₁ = ls₃ ++ l₂ :: mid
        ∧ ls₄ = mid ++ l₁ :: ls₂) := by
  intro ls ls₁ ls₂ ls₃
  induction ls₁ generalizing ls ls₃ with
  | nil =>
    intro ls₄ h₁ h₂
    cases ls₃ with
    | nil =>
      have hcc : l₁ :: ls₂ = l₂ :: ls₄ :=
        show l₁ :: ls₂ = l₂ :: ls₄ from h₁.symm.trans h₂
      exact Or.inl ⟨rfl, (List.cons.inj hcc).1,
        (List.cons.inj hcc).2⟩
    | cons x xs =>
      have hcc : l₁ :: ls₂ = x :: (xs ++ l₂ :: ls₄) :=
        show l₁ :: ls₂ = x :: (xs ++ l₂ :: ls₄) from
          h₁.symm.trans h₂
      obtain ⟨h2a, h2b⟩ := List.cons.inj hcc
      exact Or.inr (Or.inl ⟨xs, by
        show x :: xs = l₁ :: xs
        rw [← h2a], h2b⟩)
  | cons y ys ih =>
    intro ls₄ h₁ h₂
    cases ls₃ with
    | nil =>
      have hcc : y :: (ys ++ l₁ :: ls₂) = l₂ :: ls₄ :=
        show y :: (ys ++ l₁ :: ls₂) = l₂ :: ls₄ from
          h₁.symm.trans h₂
      obtain ⟨h1a, h1b⟩ := List.cons.inj hcc
      exact Or.inr (Or.inr ⟨ys, by
        show y :: ys = l₂ :: ys
        rw [h1a], h1b.symm⟩)
    | cons x xs =>
      have hcc : y :: (ys ++ l₁ :: ls₂)
          = x :: (xs ++ l₂ :: ls₄) :=
        show y :: (ys ++ l₁ :: ls₂) = x :: (xs ++ l₂ :: ls₄)
          from h₁.symm.trans h₂
      obtain ⟨hyx, hrest⟩ := List.cons.inj hcc
      cases ih rfl hrest with
      | inl hcase =>
        obtain ⟨e1, e2, e3⟩ := hcase
        exact Or.inl ⟨by rw [hyx, e1], e2, e3⟩
      | inr hcase =>
        cases hcase with
        | inl hcase =>
          obtain ⟨mid, e1, e2⟩ := hcase
          exact Or.inr (Or.inl ⟨mid, by rw [← hyx, e1]; rfl, e2⟩)
        | inr hcase =>
          obtain ⟨mid, e1, e2⟩ := hcase
          exact Or.inr (Or.inr ⟨mid, by rw [hyx, e1]; rfl, e2⟩)

/-- An abort-family step lands in `abortEffect` and its
transaction was active. -/
theorem abortEffect_of_abort_step {s : State} {T : TxId}
    {l : Label} {s₁ : State} (h : nextState s l = some s₁)
    (hab : l = .abort T ∨ l = .timeoutAbort T
      ∨ l = .deadlockAbort T) :
    s₁ = abortEffect s T ∧ isActive s T = true := by
  cases hab with
  | inl hl =>
    subst hl
    simp only [nextState] at h
    by_cases hia : (!isActive s T) = true
    · rw [if_pos hia] at h
      cases h
    · rw [if_neg hia] at h
      have hact : isActive s T = true := by
        cases hb : isActive s T with
        | true => rfl
        | false => simp [hb] at hia
      exact ⟨(Option.some.inj h).symm, hact⟩
  | inr hrest =>
    cases hrest with
    | inl hl =>
      subst hl
      simp only [nextState] at h
      by_cases hia : (!isActive s T || !isWaiting s T) = true
      · rw [if_pos hia] at h
        cases h
      · rw [if_neg hia] at h
        have hact : isActive s T = true := by
          cases hb : isActive s T with
          | true => rfl
          | false => simp [hb] at hia
        exact ⟨(Option.some.inj h).symm, hact⟩
    | inr hl =>
      subst hl
      simp only [nextState] at h
      by_cases hia : (!isActive s T || !victimOk s T) = true
      · rw [if_pos hia] at h
        cases h
      · rw [if_neg hia] at h
        have hact : isActive s T = true := by
          cases hb : isActive s T with
          | true => rfl
          | false => simp [hb] at hia
        exact ⟨(Option.some.inj h).symm, hact⟩

/-- After an abort-family step the transaction's status is
`aborted`. -/
theorem statusOf_abort_step {s : State} {T : TxId}
    {l : Label} {s₁ : State} (h : nextState s l = some s₁)
    (hab : l = .abort T ∨ l = .timeoutAbort T
      ∨ l = .deadlockAbort T) :
    statusOf s₁ T = .aborted := by
  obtain ⟨hs₁, -⟩ := abortEffect_of_abort_step h hab
  rw [hs₁, abortEffect, statusOf_terminate, if_pos rfl]

/-- An applyWrite step's transaction is active. -/
theorem isActive_of_applyWrite_step {s : State} {T : TxId}
    {k : Key} {s₁ : State}
    (h : nextState s (.applyWrite T k) = some s₁) :
    isActive s T = true := by
  simp only [nextState] at h
  by_cases hg : (!isActive s T || isWaiting s T) = true
  · rw [if_pos hg] at h
    cases h
  · cases hia : isActive s T with
    | true => rfl
    | false => simp [hia] at hg

/-- A singleton trace means the step was enabled. -/
theorem nextState_some_of_traceFrom_singleton
    (h : traceFrom s ids f [l] = some (s', ids', f')) :
    ∃ s₁, nextState s l = some s₁ := by
  cases hns : nextState s l with
  | none =>
    simp [traceFrom, hns] at h
  | some s₁ =>
    exact ⟨s₁, rfl⟩

/-- Three-way split of a trace at a single step. -/
theorem traceFrom_split_step
    (h : traceFrom s ids f (ls₁ ++ l :: ls₂)
      = some (s', ids', f')) :
    ∃ s_m ids_m f_m s_n ids_n f_n,
      traceFrom s ids f ls₁ = some (s_m, ids_m, f_m)
      ∧ nextState s_m l = some s_n
      ∧ P1.stepFacts s_m ids_m f_m l = (ids_n, f_n)
      ∧ traceFrom s_n ids_n f_n ls₂ = some (s', ids', f') := by
  obtain ⟨s_m, ids_m, f_m, hpre, hsuf⟩ := traceFrom_split h
  cases hns : nextState s_m l with
  | none =>
    simp [traceFrom, hns] at hsuf
  | some s_n =>
    cases hsf : P1.stepFacts s_m ids_m f_m l with
    | mk ids_n f_n =>
      have htf : traceFrom s_m ids_m f_m (l :: ls₂)
          = traceFrom s_n ids_n f_n ls₂ := by
        simp [traceFrom, hns, hsf]
      rw [htf] at hsuf
      exact ⟨s_m, ids_m, f_m, s_n, ids_n, f_n, hpre, hns, hsf,
        hsuf⟩

/-- A non-`unknown` status is recorded in the status list. -/
theorem statusOf_mem {s : State} {T : TxId} {st : TxStatus}
    (h : statusOf s T = st) (hne : st ≠ .unknown) :
    (T, st) ∈ s.status := by
  have hso : statusOf s T
      = (alookup s.status T).getD TxStatus.unknown := rfl
  cases ha : alookup s.status T with
  | none =>
    rw [ha] at hso
    rw [hso] at h
    exact absurd h.symm hne
  | some st' =>
    rw [ha] at hso
    have h2 : (some st').getD TxStatus.unknown = st' := rfl
    rw [h2] at hso
    have hm := mem_of_alookup ha
    rw [← hso, h] at hm
    exact hm

/-- A get step's transaction is active. -/
theorem isActive_of_get_step {s : State} {T : TxId} {k : Key}
    {v : Option Value} {s₁ : State}
    (h : nextState s (.get T k v) = some s₁) :
    isActive s T = true := by
  simp only [nextState] at h
  by_cases hg : (isActive s T && !isWaiting s T
      && decide (v = readKey s T k)) = true
  · cases ha : isActive s T with
    | true => rfl
    | false => simp [ha] at hg
  · rw [if_neg hg] at h
    cases h

/-- A scan step's transaction is active. -/
theorem isActive_of_scan_step {s : State} {T : TxId}
    {lo hi : Key} {r : List (Key × Value)} {s₁ : State}
    (h : nextState s (.scan T lo hi r) = some s₁) :
    isActive s T = true := by
  simp only [nextState] at h
  by_cases hg : (isActive s T && !isWaiting s T
      && decide (r = scanResult s T lo hi)) = true
  · cases ha : isActive s T with
    | true => rfl
    | false => simp [ha] at hg
  · rw [if_neg hg] at h
    cases h

/-- How one `stepFacts` step changes `scans`: only a scan
step appends, with the scanning transaction's snapshot. -/
theorem stepFacts_scans (s : State)
    (ids : List (Key × List Nat)) (f : P1.Facts) (l : Label)
    {sev : P1.ScanEvent}
    (h : sev ∈ (P1.stepFacts s ids f l).2.scans) :
    sev ∈ f.scans
    ∨ ∃ T lo hi r, l = .scan T lo hi r
      ∧ sev.reader = T ∧ sev.lo = lo ∧ sev.hi = hi
      ∧ sev.snap = snapshotOf s T := by
  cases l with
  | scan T lo hi r =>
    have e : (P1.stepFacts s ids f (.scan T lo hi r)).2.scans
        = f.scans ++ [⟨T, lo, hi, snapshotOf s T,
            ((akeys s.content).filter
              (fun k => decide (lo ≤ k ∧ k < hi))),
            ((akeys (infoOf s T).staged).filter
              (fun k => decide (lo ≤ k ∧ k < hi)))⟩] := rfl
    rw [e] at h
    cases List.mem_append.mp h with
    | inl hm => exact Or.inl hm
    | inr hm =>
      have hsev : sev = ⟨T, lo, hi, snapshotOf s T,
          ((akeys s.content).filter
            (fun k => decide (lo ≤ k ∧ k < hi))),
          ((akeys (infoOf s T).staged).filter
            (fun k => decide (lo ≤ k ∧ k < hi)))⟩ :=
        List.mem_singleton.mp hm
      refine Or.inr ⟨T, lo, hi, r, rfl, ?_, ?_, ?_, ?_⟩ <;>
        rw [hsev]
  | applyWrite T k =>
    refine Or.inl ?_
    cases hst : alookup (infoOf s T).staged k with
    | some sv =>
      cases sv with
      | some v => simpa [P1.stepFacts, hst] using h
      | none =>
        cases hch : P1.chainIds ids k <;>
          simpa [P1.stepFacts, hst, hch] using h
    | none => simpa [P1.stepFacts, hst] using h
  | get T k v =>
    refine Or.inl ?_
    cases hst : alookup (infoOf s T).staged k <;>
      simpa [P1.stepFacts, hst] using h
  | abort T =>
    exact Or.inl h
  | timeoutAbort T =>
    exact Or.inl h
  | deadlockAbort T =>
    exact Or.inl h
  | _ =>
    exact Or.inl (by simpa [P1.stepFacts] using h)

/-- Origin of a creation entry: it was already present, or
it was appended by one applyWrite step of the trace, at
whose pre-state it was the fresh id and absent. -/
theorem creations_origin (hI : TraceInv s ids f)
    (hreach : Reachable s)
    (h : traceFrom s ids f ls = some (s', ids', f'))
    {e : Nat × Key × TxId} (he : e ∈ f'.creations) :
    e ∈ f.creations
    ∨ ∃ ls₁ ls₂ s_c ids_c f_c,
        ls = ls₁ ++ .applyWrite e.2.2 e.2.1 :: ls₂
        ∧ traceFrom s ids f ls₁ = some (s_c, ids_c, f_c)
        ∧ TraceInv s_c ids_c f_c ∧ Reachable s_c
        ∧ e.1 = f_c.nextId ∧ e ∉ f_c.creations
        ∧ (∀ e₀ ∈ f_c.creations, e₀.1 < e.1)
        ∧ (P1.stepFacts s_c ids_c f_c
            (.applyWrite e.2.2 e.2.1)).2.creations
          = f_c.creations ++ [e] := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    exact Or.inl he
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      simp [traceFrom, hns] at h
    | some s₁ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₁ f₁ =>
        have htf : traceFrom s ids f (l :: ls)
            = traceFrom s₁ ids₁ f₁ ls := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h
        have hI₁ : TraceInv s₁ ids₁ f₁ :=
          traceInv_step hI hreach hns hsf
        have hreach₁ : Reachable s₁ := by
          obtain ⟨ls₀, hls₀⟩ := hreach
          exact ⟨ls₀ ++ [l],
            runFrom_append_step initialState l [] hls₀ hns rfl⟩
        cases ih hI₁ hreach₁ h with
        | inl h1 =>
          have hf₁ : (P1.stepFacts s ids f l).2 = f₁ :=
            congrArg Prod.snd hsf
          have h1' : e ∈ (P1.stepFacts s ids f l).2.creations :=
            hf₁.symm ▸ h1
          cases stepFacts_creations_nextId s ids f l with
          | inl hstep =>
            rw [hstep.1] at h1'
            exact Or.inl h1'
          | inr hstep =>
            obtain ⟨k, T, hl, hcre, -⟩ := hstep
            rw [hcre] at h1'
            cases List.mem_append.mp h1' with
            | inl hm => exact Or.inl hm
            | inr hm =>
              have heq : e = (f.nextId, k, T) :=
                List.mem_singleton.mp hm
              obtain ⟨-, -, -, hM3, -, -, -, -, -, -, -⟩ :=
                hI.2.2.1
              have h22 : e.2.2 = T := by rw [heq]
              have h21 : e.2.1 = k := by rw [heq]
              refine Or.inr ⟨[], ls, s, ids, f, ?_, rfl, hI,
                hreach, ?_, ?_, ?_, ?_⟩
              · simp only [List.nil_append]
                rw [hl, h22, h21]
              · rw [heq]
              · intro hmem
                obtain ⟨hlt, -, -⟩ := hM3 e hmem
                rw [heq] at hlt
                exact Nat.lt_irrefl _ hlt
              · intro e₀ he₀
                obtain ⟨hlt, -, -⟩ := hM3 e₀ he₀
                rw [heq]
                exact hlt
              · rw [hl] at hcre
                rw [h22, h21, hcre, heq]
        | inr h1 =>
          obtain ⟨ls₁, ls₂, s_c, ids_c, f_c, hdecomp, hpre,
            hIc, hrc, h1a, h1b, h1c, h1d⟩ := h1
          refine Or.inr ⟨l :: ls₁, ls₂, s_c, ids_c, f_c, ?_, ?_,
            hIc, hrc, h1a, h1b, h1c, h1d⟩
          · rw [hdecomp]; rfl
          · have htf1 : traceFrom s ids f (l :: ls₁)
                = traceFrom s₁ ids₁ f₁ ls₁ := by
              simp [traceFrom, hns, hsf]
            rw [htf1]
            exact hpre

/-- Origin of a commit entry: it was already present, or
recorded by one commit step of the trace, at whose
pre-state the transaction was active and the entry's csn
is the pre-state's commit sequence plus one. -/
theorem commits_origin (hI : TraceInv s ids f)
    (hreach : Reachable s)
    (h : traceFrom s ids f ls = some (s', ids', f'))
    {T : TxId} {c : Nat} (hmem : (T, c) ∈ f'.commits) :
    (T, c) ∈ f.commits
    ∨ ∃ ls₁ ls₂ s_c ids_c f_c,
        ls = ls₁ ++ .commit T :: ls₂
        ∧ traceFrom s ids f ls₁ = some (s_c, ids_c, f_c)
        ∧ TraceInv s_c ids_c f_c ∧ Reachable s_c
        ∧ c = s_c.commitSeq + 1
        ∧ statusOf s_c T = .active := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    exact Or.inl hmem
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      simp [traceFrom, hns] at h
    | some s₁ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₁ f₁ =>
        have htf : traceFrom s ids f (l :: ls)
            = traceFrom s₁ ids₁ f₁ ls := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h
        have hI₁ : TraceInv s₁ ids₁ f₁ :=
          traceInv_step hI hreach hns hsf
        have hreach₁ : Reachable s₁ := by
          obtain ⟨ls₀, hls₀⟩ := hreach
          exact ⟨ls₀ ++ [l],
            runFrom_append_step initialState l [] hls₀ hns rfl⟩
        cases ih hI₁ hreach₁ h with
        | inl h1 =>
          have hf₁ : (P1.stepFacts s ids f l).2 = f₁ :=
            congrArg Prod.snd hsf
          have h1' : (T, c) ∈ (P1.stepFacts s ids f l).2.commits :=
            hf₁.symm ▸ h1
          cases stepFacts_commits s ids f l with
          | inl heq =>
            rw [heq] at h1'
            exact Or.inl h1'
          | inr hform =>
            obtain ⟨U, hl, heq⟩ := hform
            rw [heq] at h1'
            obtain ⟨hkndC, -, -, -, -, -, -, -, -, -, -⟩ :=
              hI.2.2.2.1
            cases (mem_aset hkndC).mp h1' with
            | inl hcase =>
              obtain ⟨hTU, hc⟩ := hcase
              subst hTU
              rw [hl] at hns
              refine Or.inr ⟨[], ls, s, ids, f, ?_, rfl, hI,
                hreach, hc, ?_⟩
              · simp only [List.nil_append]
                rw [hl]
              · exact isActive_iff.mp
                  (isActive_of_commit_step hns)
            | inr hcase =>
              exact Or.inl hcase.1
        | inr h1 =>
          obtain ⟨ls₁, ls₂, s_c, ids_c, f_c, hdecomp, hpre,
            hIc, hrc, h1a, h1b⟩ := h1
          refine Or.inr ⟨l :: ls₁, ls₂, s_c, ids_c, f_c, ?_, ?_,
            hIc, hrc, h1a, h1b⟩
          · rw [hdecomp]; rfl
          · have htf1 : traceFrom s ids f (l :: ls₁)
                = traceFrom s₁ ids₁ f₁ ls₁ := by
              simp [traceFrom, hns, hsf]
            rw [htf1]
            exact hpre

/-- Origin of a read event: it was already present, or
produced by one get/scan step of the trace, where it is
exactly the `mkRead` of the step's pre-state. -/
theorem reads_origin (hI : TraceInv s ids f)
    (hreach : Reachable s)
    (h : traceFrom s ids f ls = some (s', ids', f'))
    {ev : P1.ReadEvent} (he : ev ∈ f'.reads) :
    ev ∈ f.reads
    ∨ ∃ ls₁ l ls₂ s_c ids_c f_c,
        ls = ls₁ ++ l :: ls₂
        ∧ traceFrom s ids f ls₁ = some (s_c, ids_c, f_c)
        ∧ TraceInv s_c ids_c f_c ∧ Reachable s_c
        ∧ nextState s_c l ≠ none
        ∧ ev = P1.mkRead s_c ids_c f_c ev.reader ev.key
        ∧ ((∃ v, l = .get ev.reader ev.key v)
          ∨ (∃ lo hi r, l = .scan ev.reader lo hi r)) := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    exact Or.inl he
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      simp [traceFrom, hns] at h
    | some s₁ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₁ f₁ =>
        have htf : traceFrom s ids f (l :: ls)
            = traceFrom s₁ ids₁ f₁ ls := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h
        have hI₁ : TraceInv s₁ ids₁ f₁ :=
          traceInv_step hI hreach hns hsf
        have hreach₁ : Reachable s₁ := by
          obtain ⟨ls₀, hls₀⟩ := hreach
          exact ⟨ls₀ ++ [l],
            runFrom_append_step initialState l [] hls₀ hns rfl⟩
        cases ih hI₁ hreach₁ h with
        | inl h1 =>
          have hf₁ : (P1.stepFacts s ids f l).2 = f₁ :=
            congrArg Prod.snd hsf
          have h1' : ev ∈ (P1.stepFacts s ids f l).2.reads :=
            hf₁.symm ▸ h1
          cases stepFacts_reads s ids f l h1' with
          | inl hm => exact Or.inl hm
          | inr hform =>
            cases hform with
            | inl hget =>
              obtain ⟨T, k, v, hl, hev, hreader⟩ := hget
              have hkey : ev.key = k := by
                rw [hev, mkRead_key]
              refine Or.inr ⟨[], l, ls, s, ids, f, ?_, rfl, hI,
                hreach, ?_, ?_, ?_⟩
              · simp only [List.nil_append]
              · rw [hns]
                exact Option.some_ne_none _
              · rw [← hreader, ← hkey] at hev
                exact hev
              · refine Or.inl ⟨v, ?_⟩
                rw [← hreader, ← hkey] at hl
                exact hl
            | inr hscan =>
              obtain ⟨T, lo, hi, r, hl, hev, hreader⟩ := hscan
              refine Or.inr ⟨[], l, ls, s, ids, f, ?_, rfl, hI,
                hreach, ?_, ?_, ?_⟩
              · simp only [List.nil_append]
              · rw [hns]
                exact Option.some_ne_none _
              · rw [← hreader] at hev
                exact hev
              · refine Or.inr ⟨lo, hi, r, ?_⟩
                rw [← hreader] at hl
                exact hl
        | inr h1 =>
          obtain ⟨ls₁, l', ls₂, s_c, ids_c, f_c, hdecomp, hpre,
            hIc, hrc, hne, hev, hlab⟩ := h1
          refine Or.inr ⟨l :: ls₁, l', ls₂, s_c, ids_c, f_c, ?_,
            ?_, hIc, hrc, hne, hev, hlab⟩
          · rw [hdecomp]; rfl
          · have htf1 : traceFrom s ids f (l :: ls₁)
                = traceFrom s₁ ids₁ f₁ ls₁ := by
              simp [traceFrom, hns, hsf]
            rw [htf1]
            exact hpre

/-- Origin of a scan event: it was already present, or
appended by one scan step of the trace, with the scanning
transaction's snapshot. -/
theorem scans_origin (hI : TraceInv s ids f)
    (hreach : Reachable s)
    (h : traceFrom s ids f ls = some (s', ids', f'))
    {sev : P1.ScanEvent} (he : sev ∈ f'.scans) :
    sev ∈ f.scans
    ∨ ∃ ls₁ ls₂ s_c ids_c f_c lo hi r,
        ls = ls₁ ++ .scan sev.reader lo hi r :: ls₂
        ∧ traceFrom s ids f ls₁ = some (s_c, ids_c, f_c)
        ∧ TraceInv s_c ids_c f_c ∧ Reachable s_c
        ∧ sev.lo = lo ∧ sev.hi = hi
        ∧ sev.snap = snapshotOf s_c sev.reader := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    exact Or.inl he
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      simp [traceFrom, hns] at h
    | some s₁ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₁ f₁ =>
        have htf : traceFrom s ids f (l :: ls)
            = traceFrom s₁ ids₁ f₁ ls := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h
        have hI₁ : TraceInv s₁ ids₁ f₁ :=
          traceInv_step hI hreach hns hsf
        have hreach₁ : Reachable s₁ := by
          obtain ⟨ls₀, hls₀⟩ := hreach
          exact ⟨ls₀ ++ [l],
            runFrom_append_step initialState l [] hls₀ hns rfl⟩
        cases ih hI₁ hreach₁ h with
        | inl h1 =>
          have hf₁ : (P1.stepFacts s ids f l).2 = f₁ :=
            congrArg Prod.snd hsf
          have h1' : sev ∈ (P1.stepFacts s ids f l).2.scans :=
            hf₁.symm ▸ h1
          cases stepFacts_scans s ids f l h1' with
          | inl hm => exact Or.inl hm
          | inr hform =>
            obtain ⟨T, lo, hi, r, hl, hr, hlo, hhi, hsnap⟩ :=
              hform
            refine Or.inr ⟨[], ls, s, ids, f, lo, hi, r, ?_, rfl,
              hI, hreach, hlo, hhi, ?_⟩
            · simp only [List.nil_append]
              rw [hl, ← hr]
            · rw [hsnap, ← hr]
        | inr h1 =>
          obtain ⟨ls₁, ls₂, s_c, ids_c, f_c, lo, hi, r, hdecomp,
            hpre, hIc, hrc, hlo, hhi, hsnap⟩ := h1
          refine Or.inr ⟨l :: ls₁, ls₂, s_c, ids_c, f_c, lo, hi,
            r, ?_, ?_, hIc, hrc, hlo, hhi, hsnap⟩
          · rw [hdecomp]; rfl
          · have htf1 : traceFrom s ids f (l :: ls₁)
                = traceFrom s₁ ids₁ f₁ ls₁ := by
              simp [traceFrom, hns, hsf]
            rw [htf1]
            exact hpre

/-- Origin of a deleter mark: it was already present, or
set by one delete step of the trace, at whose pre-state
the mark was absent and the marked version headed its
key's chain. -/
theorem marks_origin (hI : TraceInv s ids f)
    (hreach : Reachable s)
    (h : traceFrom s ids f ls = some (s', ids', f'))
    {id : Nat} {d : TxId} (hmem : (id, d) ∈ f'.marks) :
    (id, d) ∈ f.marks
    ∨ ∃ ls₁ ls₂ s_c ids_c f_c k restIds,
        ls = ls₁ ++ .applyWrite d k :: ls₂
        ∧ traceFrom s ids f ls₁ = some (s_c, ids_c, f_c)
        ∧ TraceInv s_c ids_c f_c ∧ Reachable s_c
        ∧ (id, d) ∉ f_c.marks
        ∧ P1.chainIds ids_c k = id :: restIds
        ∧ alookup (infoOf s_c d).staged k = some none := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    exact Or.inl hmem
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      simp [traceFrom, hns] at h
    | some s₁ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₁ f₁ =>
        have htf : traceFrom s ids f (l :: ls)
            = traceFrom s₁ ids₁ f₁ ls := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h
        have hI₁ : TraceInv s₁ ids₁ f₁ :=
          traceInv_step hI hreach hns hsf
        have hreach₁ : Reachable s₁ := by
          obtain ⟨ls₀, hls₀⟩ := hreach
          exact ⟨ls₀ ++ [l],
            runFrom_append_step initialState l [] hls₀ hns rfl⟩
        cases ih hI₁ hreach₁ h with
        | inl h1 =>
          have hf₁ : (P1.stepFacts s ids f l).2 = f₁ :=
            congrArg Prod.snd hsf
          have h1' : (id, d) ∈ (P1.stepFacts s ids f l).2.marks :=
            hf₁.symm ▸ h1
          cases stepFacts_marks s ids f l with
          | inl heq =>
            rw [heq] at h1'
            exact Or.inl h1'
          | inr hform =>
            cases hform with
            | inl hdel =>
              obtain ⟨k, T, headId, restIds, hl, hmarks, hch,
                hstaged⟩ := hdel
              rw [hmarks] at h1'
              obtain ⟨-, -, hkndM, -, -, -, -, -, -, -, -⟩ :=
                hI.2.2.2.1
              cases (mem_aset hkndM).mp h1' with
              | inl hcase =>
                obtain ⟨hid, hdT⟩ := hcase
                by_cases hpre : (id, d) ∈ f.marks
                · exact Or.inl hpre
                · subst hdT
                  refine Or.inr ⟨[], ls, s, ids, f, k, restIds,
                    ?_, rfl, hI, hreach, hpre, ?_, hstaged⟩
                  · simp only [List.nil_append]
                    rw [hl]
                  · rw [hid]
                    exact hch
              | inr hcase =>
                exact Or.inl hcase.1
            | inr habort =>
              obtain ⟨T₀, -, hmarks⟩ := habort
              rw [hmarks] at h1'
              exact Or.inl (List.mem_filter.mp h1').1
        | inr h1 =>
          obtain ⟨ls₁, ls₂, s_c, ids_c, f_c, k, restIds, hdecomp,
            hpre, hIc, hrc, hnm, hch, hstaged⟩ := h1
          refine Or.inr ⟨l :: ls₁, ls₂, s_c, ids_c, f_c, k,
            restIds, ?_, ?_, hIc, hrc, hnm, hch, hstaged⟩
          · rw [hdecomp]; rfl
          · have htf1 : traceFrom s ids f (l :: ls₁)
                = traceFrom s₁ ids₁ f₁ ls₁ := by
              simp [traceFrom, hns, hsf]
            rw [htf1]
            exact hpre

/-- Commit entries persist unchanged along any trace
segment. -/
theorem commits_persist (hI : TraceInv s ids f)
    (hreach : Reachable s)
    (h : traceFrom s ids f ls = some (s', ids', f'))
    {T : TxId} {c : Nat} (hmem : (T, c) ∈ f.commits) :
    (T, c) ∈ f'.commits := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    exact hmem
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      simp [traceFrom, hns] at h
    | some s₁ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₁ f₁ =>
        have htf : traceFrom s ids f (l :: ls)
            = traceFrom s₁ ids₁ f₁ ls := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h
        have hI₁ : TraceInv s₁ ids₁ f₁ :=
          traceInv_step hI hreach hns hsf
        have hreach₁ : Reachable s₁ := by
          obtain ⟨ls₀, hls₀⟩ := hreach
          exact ⟨ls₀ ++ [l],
            runFrom_append_step initialState l [] hls₀ hns rfl⟩
        refine ih hI₁ hreach₁ h ?_
        have hf₁ : (P1.stepFacts s ids f l).2 = f₁ :=
          congrArg Prod.snd hsf
        cases stepFacts_commits s ids f l with
        | inl heq =>
          exact hf₁ ▸ heq.symm ▸ hmem
        | inr hform =>
          obtain ⟨U, hl, heq⟩ := hform
          by_cases hTU : T = U
          · subst hTU
            rw [hl] at hns
            have hact : statusOf s T = .active :=
              isActive_iff.mp (isActive_of_commit_step hns)
            obtain ⟨hkndC, -, -, -, hC3, -, -, -, -, -, -⟩ :=
              hI.2.2.2.1
            have hlk : alookup f.commits T = some c :=
              alookup_of_mem hkndC hmem
            cases hC3 T c hlk with
            | inl hcom =>
              rw [hcom] at hact
              cases hact
            | inr hna =>
              exact absurd
                (mem_akeys_of_mem (statusOf_mem hact
                  (fun hh => TxStatus.noConfusion hh))) hna
          · have hmem1 : (T, c)
                ∈ (P1.stepFacts s ids f l).2.commits := by
              rw [heq]
              exact (mem_aset hI.2.2.2.1.1).mpr
                (Or.inr ⟨hmem, hTU⟩)
            exact hf₁ ▸ hmem1

/-- Snapshot entries persist unchanged along any trace
segment. -/
theorem snaps_persist (hI : TraceInv s ids f)
    (hreach : Reachable s)
    (h : traceFrom s ids f ls = some (s', ids', f'))
    {T : TxId} {n : Nat} (hmem : (T, n) ∈ f.snaps) :
    (T, n) ∈ f'.snaps := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    exact hmem
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      simp [traceFrom, hns] at h
    | some s₁ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₁ f₁ =>
        have htf : traceFrom s ids f (l :: ls)
            = traceFrom s₁ ids₁ f₁ ls := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h
        have hI₁ : TraceInv s₁ ids₁ f₁ :=
          traceInv_step hI hreach hns hsf
        have hreach₁ : Reachable s₁ := by
          obtain ⟨ls₀, hls₀⟩ := hreach
          exact ⟨ls₀ ++ [l],
            runFrom_append_step initialState l [] hls₀ hns rfl⟩
        refine ih hI₁ hreach₁ h ?_
        have hf₁ : (P1.stepFacts s ids f l).2 = f₁ :=
          congrArg Prod.snd hsf
        cases stepFacts_snaps s ids f l with
        | inl heq =>
          exact hf₁ ▸ heq.symm ▸ hmem
        | inr hform =>
          obtain ⟨U, hl, heq⟩ := hform
          by_cases hTU : T = U
          · subst hTU
            rw [hl] at hns
            have hnb : T ∉ s.burned :=
              not_burned_of_begin_step hns
            obtain ⟨-, hkndS, -, -, -, -, hC5, -, -, -, -⟩ :=
              hI.2.2.2.1
            have hlk : alookup f.snaps T = some n :=
              alookup_of_mem hkndS hmem
            exact absurd (hC5 T n hlk).2.2 hnb
          · have hmem1 : (T, n)
                ∈ (P1.stepFacts s ids f l).2.snaps := by
              rw [heq]
              exact (mem_aset hI.2.2.2.1.2.1).mpr
                (Or.inr ⟨hmem, hTU⟩)
            exact hf₁ ▸ hmem1

/-- The csn recorded by a commit entry is the final
`csnOf`. -/
theorem commit_csn_at_point (hI : TraceInv s ids f)
    (hreach : Reachable s)
    (h : traceFrom s ids f ls = some (s', ids', f'))
    {T : TxId} {c : Nat} (hmem : (T, c) ∈ f.commits) :
    P1.csnOf f' T = c := by
  have hmem' := commits_persist hI hreach h hmem
  obtain ⟨hI', -⟩ := traceInv_run_from hI hreach h
  exact csnOf_eq_of_alookup
    (alookup_of_mem hI'.2.2.2.1.1 hmem')

/-- At a delete step, a mark on the head version by
`d ≠ 0` can only be the applier's own mark: the FCW-era
delete guard forces the head deleter to be `0` or the
applier. -/
theorem delete_head_mark (hI : TraceInv s ids f)
    {s₁ : State} {T : TxId} {k : Key}
    (hns : nextState s (.applyWrite T k) = some s₁)
    (hstaged : alookup (infoOf s T).staged k = some none)
    {headId : Nat} {restIds : List Nat}
    (hch : P1.chainIds ids k = headId :: restIds)
    {d : TxId} (hmem : (headId, d) ∈ f.marks) :
    d = T := by
  obtain ⟨vals, hM1, -, -, hM4, -, -, -, -, -, -⟩ := hI.2.2.1
  obtain ⟨-, -, hkndM, -, -, -, -, -, -, -, -⟩ := hI.2.2.2.1
  have hchain : chainOf s k
      = versionOfId f vals headId
        :: restIds.map (versionOfId f vals) := by
    have h1 := hM1 k
    rw [hch] at h1
    rw [List.map_cons] at h1
    exact h1
  have hg2 : P1.delOf f headId = 0 ∨ P1.delOf f headId = T :=
    applyWrite_delete_guard hns hstaged hchain
  have hdel : P1.delOf f headId = d := by
    have hlk : alookup f.marks headId = some d :=
      alookup_of_mem hkndM hmem
    show (alookup f.marks headId).getD 0 = d
    simp [hlk]
  have hd0 : d ≠ 0 := (hM4 _ hmem).1
  cases hg2 with
  | inl h0 =>
    rw [hdel] at h0
    exact absurd h0 hd0
  | inr hT =>
    rw [hdel] at hT
    exact hT

/-- One step does not change the creator of an id that
already has a creation entry (a put appends a fresh id
only). -/
theorem creOf_stepFacts_eq (hI : TraceInv s ids f) (l : Label)
    {id : Nat} (hmem : ∃ k, id ∈ P1.chainIds ids k) :
    P1.creOf (P1.stepFacts s ids f l).2 id = P1.creOf f id := by
  obtain ⟨k, hk⟩ := hmem
  obtain ⟨-, -, hM2, -, -, -, -, -, -, -, -⟩ := hI.2.2.1
  obtain ⟨hcre, -⟩ := hM2 k id hk
  cases stepFacts_creations_nextId s ids f l with
  | inl hstep =>
    rw [show P1.creOf (P1.stepFacts s ids f l).2 id
        = P1.creOf.go id (P1.stepFacts s ids f l).2.creations
        from rfl, hstep.1,
      show P1.creOf f id = P1.creOf.go id f.creations from rfl]
  | inr hstep =>
    obtain ⟨k', T, -, hcre2, -⟩ := hstep
    rw [show P1.creOf (P1.stepFacts s ids f l).2 id
        = P1.creOf.go id (P1.stepFacts s ids f l).2.creations
        from rfl, hcre2,
      show P1.creOf f id = P1.creOf.go id f.creations from rfl]
    exact creOf_go_append_of_mem ⟨k, _, hcre⟩ _

/-- Deleter marks persist along any trace segment, unless
the deleter or the version's creator aborts (which erases
marks) at some step of the segment. -/
theorem marks_persist (hI : TraceInv s ids f)
    (hreach : Reachable s)
    (h : traceFrom s ids f ls = some (s', ids', f'))
    {id : Nat} {d : TxId} (hmem : (id, d) ∈ f.marks) :
    (id, d) ∈ f'.marks
    ∨ ∃ ls₁ l ls₂, ls = ls₁ ++ l :: ls₂
      ∧ (l = .abort d ∨ l = .timeoutAbort d
        ∨ l = .deadlockAbort d
        ∨ l = .abort (P1.creOf f id)
        ∨ l = .timeoutAbort (P1.creOf f id)
        ∨ l = .deadlockAbort (P1.creOf f id)) := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    exact Or.inl hmem
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      simp [traceFrom, hns] at h
    | some s₁ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₁ f₁ =>
        have htf : traceFrom s ids f (l :: ls)
            = traceFrom s₁ ids₁ f₁ ls := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h
        have hI₁ : TraceInv s₁ ids₁ f₁ :=
          traceInv_step hI hreach hns hsf
        have hreach₁ : Reachable s₁ := by
          obtain ⟨ls₀, hls₀⟩ := hreach
          exact ⟨ls₀ ++ [l],
            runFrom_append_step initialState l [] hls₀ hns rfl⟩
        have hf₁ : (P1.stepFacts s ids f l).2 = f₁ :=
          congrArg Prod.snd hsf
        cases stepFacts_marks s ids f l with
        | inl heq =>
          have hmem1 : (id, d) ∈ f₁.marks :=
            hf₁ ▸ heq.symm ▸ hmem
          cases ih hI₁ hreach₁ h hmem1 with
          | inl hm => exact Or.inl hm
          | inr hesc =>
            obtain ⟨ls₁, l', ls₂, hdecomp, hlab⟩ := hesc
            obtain ⟨-, -, -, -, hM4s, -, -, -, -, -, -⟩ :=
              hI.2.2.1
            have hcreq : P1.creOf f₁ id = P1.creOf f id := by
              rw [← hf₁]
              exact creOf_stepFacts_eq hI l (hM4s _ hmem).2
            rw [hcreq] at hlab
            exact Or.inr ⟨l :: ls₁, l', ls₂, by rw [hdecomp]; rfl,
              hlab⟩
        | inr hform =>
          cases hform with
          | inl hdel =>
            obtain ⟨k, T, headId, restIds, hl, hmarks, hch,
              hstaged⟩ := hdel
            obtain ⟨-, -, hkndM, -, -, -, -, -, -, -, -⟩ :=
              hI.2.2.2.1
            have hmem1 : (id, d) ∈ f₁.marks := by
              have hmem1' : (id, d)
                  ∈ (P1.stepFacts s ids f l).2.marks := by
                rw [hmarks]
                by_cases hid : id = headId
                · exact (mem_aset hkndM).mpr (Or.inl ⟨hid,
                    delete_head_mark hI (hl ▸ hns) hstaged hch
                      (hid ▸ hmem)⟩)
                · exact (mem_aset hkndM).mpr
                    (Or.inr ⟨hmem, hid⟩)
              exact hf₁ ▸ hmem1'
            cases ih hI₁ hreach₁ h hmem1 with
            | inl hm => exact Or.inl hm
            | inr hesc =>
              obtain ⟨ls₁, l', ls₂, hdecomp, hlab⟩ := hesc
              obtain ⟨-, -, -, -, hM4s, -, -, -, -, -, -⟩ :=
                hI.2.2.1
              have hcreq : P1.creOf f₁ id = P1.creOf f id := by
                rw [← hf₁]
                exact creOf_stepFacts_eq hI l (hM4s _ hmem).2
              rw [hcreq] at hlab
              exact Or.inr ⟨l :: ls₁, l', ls₂, by rw [hdecomp]; rfl,
                hlab⟩
          | inr habort =>
            obtain ⟨T₀, hl, hmarks⟩ := habort
            by_cases hcond : (d != T₀) = true
                ∧ (P1.creOf f id != T₀) = true
            · have hmem1 : (id, d) ∈ f₁.marks := by
                have hmemf : (id, d)
                    ∈ (P1.stepFacts s ids f l).2.marks := by
                  rw [hmarks]
                  refine List.mem_filter.mpr ⟨hmem, ?_⟩
                  show (d != T₀ && P1.creOf f id != T₀) = true
                  simp [hcond.1, hcond.2]
                exact hf₁ ▸ hmemf
              cases ih hI₁ hreach₁ h hmem1 with
              | inl hm => exact Or.inl hm
              | inr hesc =>
                obtain ⟨ls₁, l', ls₂, hdecomp, hlab⟩ := hesc
                obtain ⟨-, -, -, -, hM4s, -, -, -, -, -, -⟩ :=
                  hI.2.2.1
                have hcreq : P1.creOf f₁ id
                    = P1.creOf f id := by
                  rw [← hf₁]
                  exact creOf_stepFacts_eq hI l (hM4s _ hmem).2
                rw [hcreq] at hlab
                exact Or.inr ⟨l :: ls₁, l', ls₂, by rw [hdecomp]; rfl,
                  hlab⟩
            · have hdis : d = T₀ ∨ P1.creOf f id = T₀ := by
                by_cases hb1 : (d != T₀) = true
                · have hb2 : (P1.creOf f id != T₀) = false := by
                    by_cases hb2' : (P1.creOf f id != T₀) = true
                    · exact absurd ⟨hb1, hb2'⟩ hcond
                    · cases hb2'' : (P1.creOf f id != T₀) with
                      | false => rfl
                      | true => exact absurd hb2'' hb2'
                  refine Or.inr ?_
                  cases hd : (P1.creOf f id == T₀) with
                  | true => exact beq_iff_eq.mp hd
                  | false =>
                    have htrue : (P1.creOf f id != T₀) = true := by
                      show (!(P1.creOf f id == T₀)) = true
                      simp [hd]
                    rw [htrue] at hb2
                    cases hb2
                · refine Or.inl ?_
                  cases hd : (d == T₀) with
                  | true => exact beq_iff_eq.mp hd
                  | false =>
                    have htrue : (d != T₀) = true := by
                      show (!(d == T₀)) = true
                      simp [hd]
                    exact absurd htrue hb1
              refine Or.inr ⟨[], l, ls, by simp, ?_⟩
              cases hdis with
              | inl hd0 =>
                subst hd0
                cases hl with
                | inl h1 => exact Or.inl h1
                | inr hr =>
                  cases hr with
                  | inl h2 => exact Or.inr (Or.inl h2)
                  | inr h2 =>
                    exact Or.inr (Or.inr (Or.inl h2))
              | inr hc0 =>
                subst hc0
                cases hl with
                | inl h1 =>
                  exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
                | inr hr =>
                  cases hr with
                  | inl h2 =>
                    exact Or.inr (Or.inr (Or.inr
                      (Or.inr (Or.inl h2))))
                  | inr h2 =>
                    exact Or.inr (Or.inr (Or.inr
                      (Or.inr (Or.inr h2))))

/-- If a version is in a key's chain at the end of a trace,
its creator cannot have aborted inside the trace: the
abort erases the version from every chain, and ids are
never reused. -/
theorem abort_notin_of_chain_mem (hI : TraceInv s ids f)
    (hreach : Reachable s)
    (h : traceFrom s ids f ls = some (s', ids', f'))
    {id : Nat} {k : Key} {T : TxId}
    (hcre : (id, k, T) ∈ f'.creations)
    (hmem : id ∈ P1.chainIds ids' k)
    {ls₁ l ls₂} (hdecomp : ls = ls₁ ++ l :: ls₂)
    (hab : l = .abort T ∨ l = .timeoutAbort T
      ∨ l = .deadlockAbort T) : False := by
  rw [hdecomp] at h
  obtain ⟨s_a, ids_a, f_a, s_b, ids_b, f_b, hpre, hns_a, hsf_a,
    hsuf⟩ := traceFrom_split_step h
  obtain ⟨hI_a, hreach_a⟩ := traceInv_run_from hI hreach hpre
  have hstep1 : traceFrom s_a ids_a f_a [l]
      = some (s_b, ids_b, f_b) := by
    simp [traceFrom, hns_a, hsf_a]
  obtain ⟨hI_b, hreach_b⟩ :=
    traceInv_run_from hI_a hreach_a hstep1
  have hseg : traceFrom s_a ids_a f_a (l :: ls₂)
      = some (s', ids', f') :=
    traceFrom_append hI_a hreach_a hstep1 hsuf
  obtain ⟨hI', -⟩ := traceInv_run_from hI_a hreach_a hseg
  have hsfE : P1.stepFacts s_a ids_a f_a l
      = P1.eraseFacts ids_a f_a T := by
    cases hab with
    | inl h1 => subst h1; rfl
    | inr hr =>
      cases hr with
      | inl h2 => subst h2; rfl
      | inr h2 => subst h2; rfl
  have hidb : ids_b = (P1.eraseFacts ids_a f_a T).1 := by
    have h2 := congrArg Prod.fst hsf_a
    rw [hsfE] at h2
    exact h2.symm
  have hchainb : P1.chainIds ids_b k
      = (P1.chainIds ids_a k).filter
        (fun id => P1.creOf f_a id != T) := by
    rw [hidb, chainIds_eraseFacts]
  cases chain_mem_back hI_b hreach_b hsuf hmem with
  | inl hin =>
    rw [hchainb] at hin
    obtain ⟨hin_a, hne_b⟩ := List.mem_filter.mp hin
    have hne : P1.creOf f_a id ≠ T := by
      cases Decidable.em (P1.creOf f_a id = T) with
      | inl he =>
        rw [he] at hne_b
        simp at hne_b
      | inr hne => exact hne
    obtain ⟨-, -, hM2_a, -, -, -, -, -, -, -, -⟩ := hI_a.2.2.1
    obtain ⟨hcre_a, -⟩ := hM2_a k id hin_a
    obtain ⟨extra, hextra, -⟩ := creations_append_form hseg
    have e1 : (id, k, P1.creOf f_a id) ∈ f'.creations :=
      hextra.symm ▸ List.mem_append_left extra hcre_a
    obtain ⟨-, -, -, -, -, -, -, -, -, hM9', -⟩ := hI'.2.2.1
    have e2 : P1.creOf f' id = P1.creOf f_a id :=
      creOf_eq_of_mem hM9' e1
    have e3 : P1.creOf f' id = T := creOf_eq_of_mem hM9' hcre
    exact hne (e2.symm.trans e3)
  | inr hback =>
    obtain ⟨ls₂₁, l₂, ls₂₂, s_y, ids_y, f_y, hdecomp₂, hpre₂,
      hid⟩ := hback
    have hpre_y : traceFrom s_a ids_a f_a (l :: ls₂₁)
        = some (s_y, ids_y, f_y) :=
      traceFrom_append hI_a hreach_a hstep1 hpre₂
    obtain ⟨hI_y, hreach_y⟩ :=
      traceInv_run_from hI_a hreach_a hpre_y
    have hseg' : traceFrom s_a ids_a f_a ((l :: ls₂₁) ++ l₂
        :: ls₂₂) = some (s', ids', f') := by
      rw [List.cons_append]
      exact hdecomp₂ ▸ hseg
    obtain ⟨s_p, ids_p, f_p, s_q, ids_q, f_q, hpre_p, hns_p,
      hsf_p, hsuf_q⟩ := traceFrom_split_step hseg'
    have hpe : (s_p, ids_p, f_p) = (s_y, ids_y, f_y) :=
      Option.some.inj (hpre_p.symm.trans hpre_y)
    cases hpe
    have hsuf_y : traceFrom s_y ids_y f_y (l₂ :: ls₂₂)
        = some (s', ids', f') := by
      have hstep_y : traceFrom s_y ids_y f_y [l₂]
          = some (s_q, ids_q, f_q) := by
        simp [traceFrom, hns_p, hsf_p]
      exact traceFrom_append hI_y hreach_y hstep_y hsuf_q
    cases creations_origin hI_y hreach_y hsuf_y hcre with
    | inl hmem_y =>
      obtain ⟨-, -, -, hM3_y, -, -, -, -, -, -, -⟩ := hI_y.2.2.1
      obtain ⟨hlt, -, -⟩ := hM3_y _ hmem_y
      rw [← hid] at hlt
      exact Nat.lt_irrefl _ hlt
    | inr horig =>
      obtain ⟨wz₁, wz₂, s_z, ids_z, f_z, hdecomp₃, hpre₃, hI_z,
        hreach_z, -, -, -, -⟩ := horig
      have hsuf_y' : traceFrom s_y ids_y f_y
          (wz₁ ++ .applyWrite T k :: wz₂)
          = some (s', ids', f') := hdecomp₃ ▸ hsuf_y
      obtain ⟨s_p2, ids_p2, f_p2, s_n, ids_n, f_n, hpre_p2,
        hns_z0, -, -⟩ := traceFrom_split_step hsuf_y'
      have hpe2 : (s_p2, ids_p2, f_p2) = (s_z, ids_z, f_z) :=
        Option.some.inj (hpre_p2.symm.trans hpre₃)
      cases hpe2
      have hact_z : statusOf s_z T = .active :=
        isActive_iff.mp (isActive_of_applyWrite_step hns_z0)
      have hst_b : statusOf s_b T = .aborted :=
        statusOf_abort_step hns_a hab
      have hact_a : isActive s_a T = true :=
        (abortEffect_of_abort_step hns_a hab).2
      have hburned_b : T ∈ s_b.burned :=
        burned_step_mono l hns_a (mem_burned_of_active hI_a.1
          hact_a)
      obtain ⟨-, -, -, -, -, -, -, -, hC7_b, -, -⟩ :=
        hI_b.2.2.2.1
      have hnc_b : T ∉ P1.committedList f_b := hC7_b T hst_b
      have hseg_bz : traceFrom s_b ids_b f_b (ls₂₁ ++ wz₁)
          = some (s_z, ids_z, f_z) :=
        traceFrom_append hI_b hreach_b hpre₂ hpre₃
      obtain ⟨-, hst_z, -⟩ := aborted_not_committed_aux hI_b
        hreach_b hseg_bz (Or.inl hst_b) hburned_b hnc_b
      cases hst_z with
      | inl hab2 =>
        rw [hab2] at hact_z
        cases hact_z
      | inr hun2 =>
        rw [hun2] at hact_z
        cases hact_z

/-- A recorded read event's snapshot is the reader's
recorded snapshot in the final facts. -/
theorem read_snap_eq {ls : List Label} {ev : P1.ReadEvent}
    (he : ev ∈ (P1.factsOf ls).reads) :
    ev.snap = P1.snapOf (P1.factsOf ls) ev.reader := by
  obtain ⟨ls₀, s₀, ⟨rest, -⟩, hexec, hfacts⟩ := factsOf_prefix ls
  obtain ⟨ids₀, f₀, htf, htr⟩ :=
    traceFrom_complete (ids := []) (f := P1.emptyFacts) hexec
  have hf₀ : f₀ = P1.factsOf ls := by
    rw [hfacts]
    exact htr.symm
  rw [hf₀] at htf
  have hI₀ : TraceInv initialState [] P1.emptyFacts :=
    traceInv_initial
  have hreach₀ : Reachable initialState := ⟨[], rfl⟩
  cases reads_origin hI₀ hreach₀ htf he with
  | inl hbase =>
    exact (List.not_mem_nil hbase).elim
  | inr horig =>
    obtain ⟨ls₁, l, ls₂, s_c, ids_c, f_c, hdecomp, hpre, hI_c,
      hreach_c, -, hev, hlab⟩ := horig
    have hsnap_ev : ev.snap = snapshotOf s_c ev.reader := by
      rw [hev, mkRead_snap, mkRead_reader]
    obtain ⟨s_p, ids_p, f_p, s_n, ids_n, f_n, hpre_p, hns_c,
      hsf_c, hsuf⟩ := traceFrom_split_step (hdecomp ▸ htf)
    have hpe : (s_p, ids_p, f_p) = (s_c, ids_c, f_c) :=
      Option.some.inj (hpre_p.symm.trans hpre)
    cases hpe
    have hact_c : isActive s_c ev.reader = true := by
      cases hlab with
      | inl hg =>
        obtain ⟨v, hl⟩ := hg
        rw [hl] at hns_c
        exact isActive_of_get_step hns_c
      | inr hs =>
        obtain ⟨lo, hi, r, hl⟩ := hs
        rw [hl] at hns_c
        exact isActive_of_scan_step hns_c
    obtain ⟨-, -, -, -, -, -, -, hC6_c, -, -, -⟩ := hI_c.2.2.2.1
    have hlk : alookup f_c.snaps ev.reader
        = some (snapshotOf s_c ev.reader) :=
      hC6_c ev.reader hact_c
    have hsuf_c : traceFrom s_c ids_c f_c (l :: ls₂)
        = some (s₀, ids₀, P1.factsOf ls) := by
      have hstep_c : traceFrom s_c ids_c f_c [l]
          = some (s_n, ids_n, f_n) := by
        simp [traceFrom, hns_c, hsf_c]
      exact traceFrom_append hI_c hreach_c hstep_c hsuf
    have hmem' := snaps_persist hI_c hreach_c hsuf_c
      (mem_of_alookup hlk)
    obtain ⟨hI_F, -⟩ := traceInv_run_from hI_c hreach_c hsuf_c
    have hsnapof : P1.snapOf (P1.factsOf ls) ev.reader
        = snapshotOf s_c ev.reader :=
      snapOf_eq_of_alookup
        (alookup_of_mem hI_F.2.2.2.1.2.1 hmem')
    rw [hsnap_ev, hsnapof]

/-- A recorded scan event's snapshot is the reader's
recorded snapshot in the final facts. -/
theorem scan_snap_eq {ls : List Label} {sev : P1.ScanEvent}
    (he : sev ∈ (P1.factsOf ls).scans) :
    sev.snap = P1.snapOf (P1.factsOf ls) sev.reader := by
  obtain ⟨ls₀, s₀, ⟨rest, -⟩, hexec, hfacts⟩ := factsOf_prefix ls
  obtain ⟨ids₀, f₀, htf, htr⟩ :=
    traceFrom_complete (ids := []) (f := P1.emptyFacts) hexec
  have hf₀ : f₀ = P1.factsOf ls := by
    rw [hfacts]
    exact htr.symm
  rw [hf₀] at htf
  have hI₀ : TraceInv initialState [] P1.emptyFacts :=
    traceInv_initial
  have hreach₀ : Reachable initialState := ⟨[], rfl⟩
  cases scans_origin hI₀ hreach₀ htf he with
  | inl hbase =>
    exact (List.not_mem_nil hbase).elim
  | inr horig =>
    obtain ⟨ls₁, ls₂, s_c, ids_c, f_c, lo, hi, r, hdecomp, hpre,
      hI_c, hreach_c, -, -, hsnap⟩ := horig
    obtain ⟨s_p, ids_p, f_p, s_n, ids_n, f_n, hpre_p, hns_c,
      hsf_c, hsuf⟩ := traceFrom_split_step (hdecomp ▸ htf)
    have hpe : (s_p, ids_p, f_p) = (s_c, ids_c, f_c) :=
      Option.some.inj (hpre_p.symm.trans hpre)
    cases hpe
    have hact_c : isActive s_c sev.reader = true :=
      isActive_of_scan_step hns_c
    obtain ⟨-, -, -, -, -, -, -, hC6_c, -, -, -⟩ := hI_c.2.2.2.1
    have hlk : alookup f_c.snaps sev.reader
        = some (snapshotOf s_c sev.reader) :=
      hC6_c sev.reader hact_c
    have hsuf_c : traceFrom s_c ids_c f_c
        ((.scan sev.reader lo hi r) :: ls₂)
        = some (s₀, ids₀, P1.factsOf ls) := by
      have hstep_c : traceFrom s_c ids_c f_c
          [.scan sev.reader lo hi r]
          = some (s_n, ids_n, f_n) := by
        simp [traceFrom, hns_c, hsf_c]
      exact traceFrom_append hI_c hreach_c hstep_c hsuf
    have hmem' := snaps_persist hI_c hreach_c hsuf_c
      (mem_of_alookup hlk)
    obtain ⟨hI_F, -⟩ := traceInv_run_from hI_c hreach_c hsuf_c
    have hsnapof : P1.snapOf (P1.factsOf ls) sev.reader
        = snapshotOf s_c sev.reader :=
      snapOf_eq_of_alookup
        (alookup_of_mem hI_F.2.2.2.1.2.1 hmem')
    rw [hsnap, hsnapof]

/-- Case analysis on a true `creatorVisible` test for a
non-self creator. -/
theorem creatorVisible_cases {status : List (TxId × TxStatus)}
    {snap : Nat} {self x : TxId}
    (h : Model.creatorVisible status snap self x = true)
    (hne : x ≠ self) :
    statusOfL status x = .unknown
    ∨ ∃ cs, statusOfL status x = .committed cs ∧ cs ≤ snap := by
  have h2 : Model.creatorVisible status snap self x
      = (if x = self then true
        else match statusOfL status x with
          | .unknown => true
          | .committed csn => (csn ≤ snap)
          | _ => false) := rfl
  rw [h2, if_neg hne] at h
  cases hs : statusOfL status x with
  | unknown => exact Or.inl rfl
  | committed cs =>
    rw [hs] at h
    exact Or.inr ⟨cs, rfl, of_decide_eq_true h⟩
  | active =>
    rw [hs] at h
    cases h
  | aborted =>
    rw [hs] at h
    cases h

/-- Case analysis on a false `creatorVisible` test for a
non-self creator. -/
theorem creatorVisible_false_cases
    {status : List (TxId × TxStatus)} {snap : Nat}
    {self x : TxId}
    (h : Model.creatorVisible status snap self x = false)
    (hne : x ≠ self) :
    (∃ cs, statusOfL status x = .committed cs ∧ snap < cs)
    ∨ statusOfL status x = .active
    ∨ statusOfL status x = .aborted := by
  have h2 : Model.creatorVisible status snap self x
      = (if x = self then true
        else match statusOfL status x with
          | .unknown => true
          | .committed csn => (csn ≤ snap)
          | _ => false) := rfl
  rw [h2, if_neg hne] at h
  cases hs : statusOfL status x with
  | unknown =>
    rw [hs] at h
    cases h
  | committed cs =>
    rw [hs] at h
    exact Or.inl ⟨cs, rfl,
      Nat.lt_of_not_le (of_decide_eq_false h)⟩
  | active => exact Or.inr (Or.inl rfl)
  | aborted => exact Or.inr (Or.inr rfl)

/-- Case analysis on a false `deleterApplies` test. -/
theorem deleterApplies_false_cases
    {status : List (TxId × TxStatus)} {snap : Nat} {d : TxId}
    (h : Model.deleterApplies status snap d = false) :
    (∃ cs, statusOfL status d = .committed cs ∧ snap < cs)
    ∨ statusOfL status d = .active
    ∨ statusOfL status d = .aborted := by
  have h2 : Model.deleterApplies status snap d
      = (match statusOfL status d with
          | .unknown => true
          | .committed csn => (csn ≤ snap)
          | _ => false) := rfl
  rw [h2] at h
  cases hs : statusOfL status d with
  | unknown =>
    rw [hs] at h
    cases h
  | committed cs =>
    rw [hs] at h
    exact Or.inl ⟨cs, rfl,
      Nat.lt_of_not_le (of_decide_eq_false h)⟩
  | active => exact Or.inr (Or.inl rfl)
  | aborted => exact Or.inr (Or.inr rfl)

/-- Once `unknown` and burned, a transaction never becomes
active again (a fresh begin is blocked by the burned set;
this is the S2.1 burned-ID amendment at work). -/
theorem statusOf_unknown_ne_active (hI : TraceInv s ids f)
    (hreach : Reachable s)
    (h : traceFrom s ids f ls = some (s', ids', f'))
    {T : TxId} (h0 : statusOf s T = .unknown)
    (hburned : T ∈ s.burned) :
    statusOf s' T ≠ .active := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    rw [h0]
    exact fun hh => TxStatus.noConfusion hh
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      simp [traceFrom, hns] at h
    | some s₁ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₁ f₁ =>
        have htf : traceFrom s ids f (l :: ls)
            = traceFrom s₁ ids₁ f₁ ls := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h
        have hI₁ : TraceInv s₁ ids₁ f₁ :=
          traceInv_step hI hreach hns hsf
        have hreach₁ : Reachable s₁ := by
          obtain ⟨ls₀, hls₀⟩ := hreach
          exact ⟨ls₀ ++ [l],
            runFrom_append_step initialState l [] hls₀ hns rfl⟩
        have hburned₁ : T ∈ s₁.burned :=
          burned_step_mono l hns hburned
        have hstep0 : nextState s l = some s₁ := hns
        cases statusOf_step_spec l hstep0 with
        | inl hfr =>
          exact ih hI₁ hreach₁ h (by rw [hfr T]; exact h0)
            hburned₁
        | inr hrest =>
          cases hrest with
          | inl hcase =>
            obtain ⟨U, -, hnb, -, hfr⟩ := hcase
            by_cases hTU : T = U
            · subst hTU
              exact absurd hburned hnb
            · exact ih hI₁ hreach₁ h
                (by rw [hfr T, if_neg hTU]; exact h0) hburned₁
          | inr hrest =>
            cases hrest with
            | inl hcase =>
              obtain ⟨U, -, hact, hfr⟩ := hcase
              by_cases hTU : T = U
              · subst hTU
                rw [hact] at h0
                cases h0
              · exact ih hI₁ hreach₁ h
                  (by rw [hfr T, if_neg hTU]; exact h0) hburned₁
            | inr hrest =>
              cases hrest with
              | inl hcase =>
                obtain ⟨U, -, -, hfr⟩ := hcase
                by_cases hTU : T = U
                · subst hTU
                  have hst₁ : statusOf s₁ T = .aborted := by
                    rw [hfr T, if_pos rfl]
                  obtain ⟨-, -, -, -, -, -, -, -, hC7₁, -, -⟩ :=
                    hI₁.2.2.2.1
                  have hnc₁ : T ∉ P1.committedList f₁ :=
                    hC7₁ T hst₁
                  obtain ⟨-, hst', -⟩ :=
                    aborted_not_committed_aux hI₁ hreach₁ h
                      (Or.inl hst₁) hburned₁ hnc₁
                  intro hh
                  cases hst' with
                  | inl hab =>
                    rw [hab] at hh
                    cases hh
                  | inr hun =>
                    rw [hun] at hh
                    cases hh
                · exact ih hI₁ hreach₁ h
                    (by rw [hfr T, if_neg hTU]; exact h0)
                    hburned₁
              | inr hcase =>
                obtain ⟨U, -, hfr⟩ := hcase
                by_cases hTU : T = U
                · subst hTU
                  exact ih hI₁ hreach₁ h
                    (by rw [hfr T, if_pos rfl]) hburned₁
                · exact ih hI₁ hreach₁ h
                    (by rw [hfr T, if_neg hTU]; exact h0)
                    hburned₁

/-- A dropOutcome step's pre-state status is committed or
aborted. -/
theorem dropOutcome_status_cases {s : State} {T : TxId}
    {s₁ : State} (h : nextState s (.dropOutcome T) = some s₁) :
    (∃ cs, statusOf s T = .committed cs)
    ∨ statusOf s T = .aborted := by
  simp only [nextState] at h
  cases hs : statusOf s T with
  | committed cs =>
    rw [hs] at h
    dsimp only at h
    by_cases hc : cs ≤ horizon s
    · exact Or.inl ⟨cs, rfl⟩
    · rw [if_neg hc] at h
      cases h
  | aborted =>
    rw [hs] at h
    dsimp only at h
    by_cases hc : (decide (T ∈ s.roundAborted)
        && s.passComplete && deferralsDrained s T) = true
    · exact Or.inr rfl
    · rw [if_neg hc] at h
      cases h
  | unknown =>
    rw [hs] at h
    dsimp only at h
    cases h
  | active =>
    rw [hs] at h
    dsimp only at h
    cases h

/-- A begin step makes its transaction active. -/
theorem statusOf_begin_step {s : State} {T : TxId}
    {s₁ : State} (h : nextState s (.begin T) = some s₁) :
    statusOf s₁ T = .active := by
  simp only [nextState] at h
  by_cases hc : T ≠ 0 ∧ T ∉ s.burned ∧ T ∉ akeys s.status
      ∧ T ∉ akeys s.infos ∧ T ∉ s.registry
      ∧ s.registry.length < 1000
  · rw [if_pos hc] at h
    have hs₁ : s₁ = setInfo
        (setStatus { { s with registry := T :: s.registry } with
          burned := T :: s.burned } T .active)
        T ⟨s.commitSeq, [], 0, 0, 0⟩ := (Option.some.inj h).symm
    rw [hs₁, statusOf_setInfo, statusOf_setStatus,
      statusOf_registry_burned_update, if_pos rfl]
  · rw [if_neg hc] at h
    cases h

/-- Fate of a transaction that ends a segment `unknown`
and burned: either it has a commit entry at the end, or
it aborted inside the segment, or its resolution was
already visible at the segment start (a commit entry
there, an aborted status there, or it was already
`unknown` and burned there — the dropped case). -/
theorem dropped_cases_from (hI : TraceInv s₀ ids₀ f₀)
    (hreach : Reachable s₀)
    (h : traceFrom s₀ ids₀ f₀ ls = some (s, ids, f))
    {T : TxId} (hst : statusOf s T = .unknown)
    (hburned : T ∈ s.burned) :
    (∃ c, (T, c) ∈ f.commits)
    ∨ (∃ ls₁ l ls₂, ls = ls₁ ++ l :: ls₂
      ∧ (l = .abort T ∨ l = .timeoutAbort T
        ∨ l = .deadlockAbort T))
    ∨ (∃ c, (T, c) ∈ f₀.commits)
    ∨ statusOf s₀ T = .aborted
    ∨ (statusOf s₀ T = .unknown ∧ T ∈ s₀.burned) := by
  induction ls generalizing s₀ ids₀ f₀ with
  | nil =>
    cases h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hst, hburned⟩)))
  | cons l ls ih =>
    cases hns : nextState s₀ l with
    | none =>
      simp [traceFrom, hns] at h
    | some s₁ =>
      cases hsf : P1.stepFacts s₀ ids₀ f₀ l with
      | mk ids₁ f₁ =>
        have htf : traceFrom s₀ ids₀ f₀ (l :: ls)
            = traceFrom s₁ ids₁ f₁ ls := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h
        have hI₁ : TraceInv s₁ ids₁ f₁ :=
          traceInv_step hI hreach hns hsf
        have hreach₁ : Reachable s₁ := by
          obtain ⟨ls₀, hls₀⟩ := hreach
          exact ⟨ls₀ ++ [l],
            runFrom_append_step initialState l [] hls₀ hns rfl⟩
        have hstep0 : nextState s₀ l = some s₁ := hns
        cases ih hI₁ hreach₁ h with
        | inl hD => exact Or.inl hD
        | inr hrest =>
          cases hrest with
          | inl hD =>
            obtain ⟨ls₁, l', ls₂, hdecomp, hlab⟩ := hD
            exact Or.inr (Or.inl ⟨l :: ls₁, l', ls₂,
              by rw [hdecomp]; rfl, hlab⟩)
          | inr hrest =>
            cases hrest with
            | inl hD =>
              obtain ⟨c, hc⟩ := hD
              exact Or.inl
                ⟨c, commits_persist hI₁ hreach₁ h hc⟩
            | inr hrest =>
              cases hrest with
              | inl hD =>
                -- statusOf s₁ T = .aborted: map back
                have hst₁ : statusOf s₁ T = .aborted := hD
                cases statusOf_step_spec l hstep0 with
                | inl hfr =>
                  refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
                  rw [← hfr T]
                  exact hst₁
                | inr hrr =>
                  cases hrr with
                  | inl hcase =>
                    obtain ⟨U, -, -, -, hfr⟩ := hcase
                    by_cases hTU : T = U
                    · subst hTU
                      rw [hfr T, if_pos rfl] at hst₁
                      cases hst₁
                    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
                      rw [hfr T, if_neg hTU] at hst₁
                      exact hst₁
                  | inr hrr =>
                    cases hrr with
                    | inl hcase =>
                      obtain ⟨U, -, hact, hfr⟩ := hcase
                      by_cases hTU : T = U
                      · subst hTU
                        rw [hfr T, if_pos rfl] at hst₁
                        cases hst₁
                      · refine Or.inr (Or.inr (Or.inr
                          (Or.inl ?_)))
                        rw [hfr T, if_neg hTU] at hst₁
                        exact hst₁
                    | inr hrr =>
                      cases hrr with
                      | inl hcase =>
                        obtain ⟨U, hlab, -, hfr⟩ := hcase
                        by_cases hTU : T = U
                        · subst hTU
                          refine Or.inr (Or.inl ⟨[], l, ls,
                            by simp, ?_⟩)
                          cases hlab with
                          | inl h1 => exact Or.inl h1
                          | inr hr =>
                            cases hr with
                            | inl h2 => exact Or.inr (Or.inl h2)
                            | inr h2 =>
                              exact Or.inr (Or.inr h2)
                        · refine Or.inr (Or.inr (Or.inr
                            (Or.inl ?_)))
                          rw [hfr T, if_neg hTU] at hst₁
                          exact hst₁
                      | inr hcase =>
                        obtain ⟨U, -, hfr⟩ := hcase
                        by_cases hTU : T = U
                        · subst hTU
                          rw [hfr T, if_pos rfl] at hst₁
                          cases hst₁
                        · refine Or.inr (Or.inr (Or.inr
                            (Or.inl ?_)))
                          rw [hfr T, if_neg hTU] at hst₁
                          exact hst₁
              | inr hD =>
                -- statusOf s₁ T = .unknown ∧ T ∈ s₁.burned
                obtain ⟨hst₁, hburned₁⟩ := hD
                have hburned₀ : T ∈ s₀.burned := by
                  cases burned_step_eq l hstep0 with
                  | inl heq =>
                    rw [heq] at hburned₁
                    exact hburned₁
                  | inr hbg =>
                    obtain ⟨U, hl, -, heq⟩ := hbg
                    rw [heq] at hburned₁
                    cases List.mem_cons.mp hburned₁ with
                    | inl hTU =>
                      subst hTU
                      have hact : statusOf s₁ T = .active :=
                        statusOf_begin_step (hl ▸ hstep0)
                      rw [hact] at hst₁
                      cases hst₁
                    | inr hm => exact hm
                cases statusOf_step_spec l hstep0 with
                | inl hfr =>
                  refine Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨?_, hburned₀⟩)))
                  rw [← hfr T]
                  exact hst₁
                | inr hrr =>
                  cases hrr with
                  | inl hcase =>
                    obtain ⟨U, -, -, -, hfr⟩ := hcase
                    by_cases hTU : T = U
                    · subst hTU
                      rw [hfr T, if_pos rfl] at hst₁
                      cases hst₁
                    · refine Or.inr (Or.inr (Or.inr (Or.inr
                        ⟨?_, hburned₀⟩)))
                      rw [hfr T, if_neg hTU] at hst₁
                      exact hst₁
                  | inr hrr =>
                    cases hrr with
                    | inl hcase =>
                      obtain ⟨U, -, hact, hfr⟩ := hcase
                      by_cases hTU : T = U
                      · subst hTU
                        rw [hfr T, if_pos rfl] at hst₁
                        cases hst₁
                      · refine Or.inr (Or.inr (Or.inr (Or.inr
                          ⟨?_, hburned₀⟩)))
                        rw [hfr T, if_neg hTU] at hst₁
                        exact hst₁
                    | inr hrr =>
                      cases hrr with
                      | inl hcase =>
                        obtain ⟨U, -, -, hfr⟩ := hcase
                        by_cases hTU : T = U
                        · subst hTU
                          rw [hfr T, if_pos rfl] at hst₁
                          cases hst₁
                        · refine Or.inr (Or.inr (Or.inr (Or.inr
                            ⟨?_, hburned₀⟩)))
                          rw [hfr T, if_neg hTU] at hst₁
                          exact hst₁
                      | inr hcase =>
                        obtain ⟨U, hl, hfr⟩ := hcase
                        by_cases hTU : T = U
                        · subst hTU
                          rw [hl] at hstep0
                          cases dropOutcome_status_cases hstep0
                            with
                          | inl hcom =>
                            obtain ⟨cs, hcs⟩ := hcom
                            obtain ⟨-, -, -, hC2, -, -, -, -, -,
                              -, -⟩ := hI.2.2.2.1
                            refine Or.inr (Or.inr (Or.inl
                              ⟨cs, ?_⟩))
                            exact mem_of_alookup (hC2 T cs hcs)
                          | inr hab =>
                            exact Or.inr (Or.inr (Or.inr
                              (Or.inl hab)))
                        · refine Or.inr (Or.inr (Or.inr (Or.inr
                            ⟨?_, hburned₀⟩)))
                          rw [hfr T, if_neg hTU] at hst₁
                          exact hst₁

/-- `nextId` never decreases along a trace. -/
theorem nextId_mono_traceFrom
    (h : traceFrom s ids f ls = some (s', ids', f')) :
    f.nextId ≤ f'.nextId := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    exact Nat.le_refl _
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      simp [traceFrom, hns] at h
    | some s₁ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₁ f₁ =>
        have htf : traceFrom s ids f (l :: ls)
            = traceFrom s₁ ids₁ f₁ ls := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h
        have hf₁ : (P1.stepFacts s ids f l).2 = f₁ :=
          congrArg Prod.snd hsf
        cases stepFacts_creations_nextId s ids f l with
        | inl hstep =>
          have e1 : f₁.nextId = f.nextId := by
            rw [← hf₁]
            exact hstep.2
          have hle := ih h
          rw [e1] at hle
          exact hle
        | inr hstep =>
          obtain ⟨k, T, -, -, hnext⟩ := hstep
          have e1 : f₁.nextId = f.nextId + 1 := by
            rw [← hf₁]
            exact hnext
          have hle := ih h
          rw [e1] at hle
          exact Nat.le_trans (Nat.le_succ _) hle

/-- An enabled `applyWrite` step means the writer holds the
key's lock. -/
theorem lockHolder_of_applyWrite_step {s : State} {T : TxId}
    {k : Key} {s₁ : State}
    (h : nextState s (.applyWrite T k) = some s₁) :
    lockHolder s k = some T := by
  simp only [nextState] at h
  by_cases hg : (!isActive s T || isWaiting s T) = true
  · rw [if_pos hg] at h
    cases h
  · rw [if_neg hg] at h
    by_cases hst : alookup (infoOf s T).staged k = none
    · rw [hst] at h
      cases h
    · cases hstaged : alookup (infoOf s T).staged k with
      | none => exact absurd hstaged (by simpa using hst)
      | some sv =>
        rw [hstaged] at h
        dsimp only at h
        by_cases hl : lockHolder s k ≠ some T
        · rw [if_pos hl] at h
          cases h
        · exact Classical.not_not.mp hl

/-- The FCW creator guard, extracted at an enabled
`applyWrite` step whose chain head was created by another
transaction: the head creator did not commit after the
writer's snapshot. -/
theorem fcw_head_fact {s : State} {T : TxId} {k : Key}
    {s₁ : State} (h : nextState s (.applyWrite T k) = some s₁)
    {hd : Version} {rest : List Version}
    (hch : chainOf s k = hd :: rest) (hne : hd.creator ≠ T) :
    committedAfter s hd.creator (snapshotOf s T) = false := by
  simp only [nextState] at h
  by_cases hg : (!isActive s T || isWaiting s T) = true
  · rw [if_pos hg] at h
    cases h
  · rw [if_neg hg] at h
    by_cases hst : alookup (infoOf s T).staged k = none
    · rw [hst] at h
      cases h
    · cases hstaged : alookup (infoOf s T).staged k with
      | none => exact absurd hstaged (by simpa using hst)
      | some sv =>
        rw [hstaged] at h
        dsimp only at h
        by_cases hl : lockHolder s k ≠ some T
        · rw [if_pos hl] at h
          cases h
        · rw [if_neg hl] at h
          by_cases hf : (!fcwCreatorOk s T (chainOf s k)) = true
          · rw [if_pos hf] at h
            cases h
          · have hfcw : fcwCreatorOk s T (chainOf s k) = true := by
              cases h2 : fcwCreatorOk s T (chainOf s k) with
              | true => rfl
              | false =>
                rw [h2] at hf
                exact absurd rfl hf
            rw [hch] at hfcw
            have hdef : fcwCreatorOk s T (hd :: rest)
                = if hd.creator = T then true
                  else !committedAfter s hd.creator
                    (snapshotOf s T) := rfl
            rw [hdef, if_neg hne] at hfcw
            cases hc : committedAfter s hd.creator
                (snapshotOf s T) with
            | false => rfl
            | true =>
              rw [hc] at hfcw
              cases hfcw

/-- The guard consequence at `b`'s write step on `k`, where
the chain head at that moment was created by `a ≠ b`:
`csn(a) ≤ S(b)` at the step — hence in the final facts —
and `csn(a) < csn(b)` (the strict half uses `b`'s own
later commit). -/
theorem guard_csn_le_snap {s_c : State}
    {ids_c : List (Key × List Nat)} {f_c : P1.Facts}
    {s_n : State} {b : TxId} {k : Key}
    (hI_c : TraceInv s_c ids_c f_c) (hreach_c : Reachable s_c)
    {ls₂ : List Label} {s₀ : State}
    {ids₀ : List (Key × List Nat)} {F : P1.Facts}
    (hsuf : traceFrom s_c ids_c f_c ((.applyWrite b k) :: ls₂)
      = some (s₀, ids₀, F))
    (hns_c : nextState s_c (.applyWrite b k) = some s_n)
    {a : TxId} (hab : a ≠ b)
    {hv : Version} {rest : List Version}
    (hch : chainOf s_c k = hv :: rest) (hcre : hv.creator = a)
    (hhv : hv ∈ chainOf s_c k)
    (haF : (a, P1.csnOf F a) ∈ F.commits)
    (hbF : (b, P1.csnOf F b) ∈ F.commits)
    (hhkndC : (akeys F.commits).Nodup)
    (hhkndS : (akeys F.snaps).Nodup) :
    P1.csnOf F a ≤ P1.snapOf F b ∧ P1.csnOf F a < P1.csnOf F b := by
  obtain ⟨hkndC_c, -, -, hC2, hC3, hC4, hC5, hC6, -, -, -⟩ :=
    hI_c.2.2.2.1
  obtain ⟨vals_c, hM1, hM2, -, -, -, -, -, hM8, -, -⟩ :=
    hI_c.2.2.1
  have hact_b : isActive s_c b = true :=
    isActive_of_applyWrite_step hns_c
  have hsnap_entry : alookup f_c.snaps b
      = some (snapshotOf s_c b) := hC6 b hact_b
  have hsnap_eq : P1.snapOf F b = snapshotOf s_c b :=
    snapOf_eq_of_alookup (alookup_of_mem hhkndS
      (snaps_persist hI_c hreach_c hsuf
        (mem_of_alookup hsnap_entry)))
  have hseq_le : snapshotOf s_c b ≤ s_c.commitSeq :=
    (hC5 b _ hsnap_entry).1
  have hentry : (k, chainOf s_c k) ∈ s_c.content :=
    mem_of_chainOf_ne (by rw [hch]; exact List.cons_ne_nil _ _)
  -- `a` has a creation entry in `f_c` (the head version).
  have haburned : a ∈ s_c.burned := by
    rw [hM1] at hhv
    obtain ⟨id₀, hid₀mem, hid₀eq⟩ := List.mem_map.mp hhv
    obtain ⟨hent, -⟩ := hM2 k id₀ hid₀mem
    have hcre₀ : P1.creOf f_c id₀ = a := by
      have h2 : (versionOfId f_c vals_c id₀).creator = hv.creator :=
        congrArg Version.creator hid₀eq
      rw [hcre] at h2
      exact h2
    have hent' : (id₀, k, a) ∈ f_c.creations := by
      rw [← hcre₀]
      exact hent
    exact (hM8 _ hent').2
  -- the FCW fact at the head
  have hne : hv.creator ≠ b := by
    rw [hcre]
    exact hab
  have hca : committedAfter s_c a (snapshotOf s_c b) = false := by
    have h2 := fcw_head_fact hns_c hch hne
    rw [hcre] at h2
    exact h2
  -- main bound: csnOf F a ≤ snapshotOf s_c b
  have hle : P1.csnOf F a ≤ snapshotOf s_c b := by
    cases hst : statusOf s_c a with
    | committed cs =>
      have hcs : cs = P1.csnOf F a :=
        (csnOf_eq_of_alookup (alookup_of_mem hhkndC
          (commits_persist hI_c hreach_c hsuf
            (mem_of_alookup (hC2 a cs hst))))).symm
      rw [committedAfter, hst] at hca
      have hnot : ¬ (snapshotOf s_c b < cs) :=
        of_decide_eq_false hca
      rw [← hcs]
      exact Nat.le_of_not_lt hnot
    | unknown =>
      cases commits_origin hI_c hreach_c hsuf haF with
      | inl hin =>
        have hlk : alookup f_c.commits a = some (P1.csnOf F a) :=
          alookup_of_mem hkndC_c hin
        cases hC3 a _ hlk with
        | inl hcom =>
          rw [hst] at hcom
          cases hcom
        | inr hnotin =>
          exact (hC4 a _ hlk hnotin).2 b hact_b
      | inr horig =>
        obtain ⟨ls₁', ls₂', s_x, ids_x, f_x, -, hpre_x, -, -,
          -, hact_x⟩ := horig
        exact absurd hact_x
          (statusOf_unknown_ne_active hI_c hreach_c hpre_x hst
            haburned)
    | active =>
      have hlock : lockHolder s_c k = some a := by
        have hst' : statusOf s_c hv.creator = .active := by
          rw [hcre]
          exact hst
        have h2 := hI_c.1.creatorHoldsLock _ hentry _ hhv
          (isActive_iff.mpr hst')
        rw [hcre] at h2
        exact h2
      have hlock2 : lockHolder s_c k = some b :=
        lockHolder_of_applyWrite_step hns_c
      rw [hlock] at hlock2
      exact absurd (Option.some.inj hlock2) hab
    | aborted =>
      have h2 := hI_c.1.creatorNotAborted _ hentry _ hhv
      rw [hcre] at h2
      rw [hst] at h2
      exact absurd rfl h2
  -- strict: b commits after the step
  have hlt : P1.csnOf F a < P1.csnOf F b := by
    cases commits_origin hI_c hreach_c hsuf hbF with
    | inl hin =>
      have hlk : alookup f_c.commits b = some (P1.csnOf F b) :=
        alookup_of_mem hkndC_c hin
      cases hC3 b _ hlk with
      | inl hcom =>
        have hact : statusOf s_c b = .active :=
          isActive_iff.mp hact_b
        rw [hact] at hcom
        cases hcom
      | inr hnotin =>
        have hmem : (b, TxStatus.active) ∈ s_c.status :=
          statusOf_mem (isActive_iff.mp hact_b)
            (by intro hh; cases hh)
        exact absurd (mem_akeys_of_mem hmem) hnotin
    | inr horig =>
      obtain ⟨ls₁', ls₂', s_x, ids_x, f_x, -, hpre_x, -, -,
        hcsn, -⟩ := horig
      have hmono : s_c.commitSeq ≤ s_x.commitSeq :=
        commitSeq_mono_traceFrom hpre_x
      rw [hcsn]
      exact Nat.lt_of_le_of_lt
        (Nat.le_trans hle hseq_le)
        (Nat.lt_of_le_of_lt hmono (Nat.lt_succ_self _))
  exact ⟨by rw [hsnap_eq]; exact hle, hlt⟩

/-- An `applyWrite` step does not change any status. -/
theorem statusOf_applyWrite_step {s : State} {T : TxId}
    {k : Key} {s₁ : State}
    (h : nextState s (.applyWrite T k) = some s₁) (x : TxId) :
    statusOf s₁ x = statusOf s x := by
  cases statusOf_step_spec (.applyWrite T k) h with
  | inl hfr => exact hfr x
  | inr hrr =>
    cases hrr with
    | inl hcase =>
      obtain ⟨U, hl, -⟩ := hcase
      cases hl
    | inr hrr =>
      cases hrr with
      | inl hcase =>
        obtain ⟨U, hl, -⟩ := hcase
        cases hl
      | inr hrr =>
        cases hrr with
        | inl hcase =>
          obtain ⟨U, hl, -⟩ := hcase
          cases hl with
          | inl h1 => cases h1
          | inr hr =>
            cases hr with
            | inl h2 => cases h2
            | inr h2 => cases h2
        | inr hcase =>
          obtain ⟨U, hl, -⟩ := hcase
          cases hl

/-- The ww facts for an adjacent pair: if `e_a` and `e_b`
are creation entries for the same key with `e_a.1 < e_b.1`,
distinct creators, no committed creator's entry for that
key strictly between them in creation order, and both
creators are committed vertices, then
`csn(e_a.2.2) ≤ S(e_b.2.2)` and
`csn(e_a.2.2) < csn(e_b.2.2)`.  Strong induction on
`e_b.1`: at `e_b`'s creation step, `e_a`'s entry is in the
chain; if it is the head, the FCW guard gives the bound;
otherwise the head entry is strictly between them, and
its creator is either `e_b`'s creator (induction) or not
a committed vertex — impossible for a chain head at that
moment, by the lock invariant and the fate lemma. -/
theorem ww_adjacent_facts :
    ∀ (n : Nat) (ls : List Label) (e_a e_b : Nat × Key × TxId),
      e_b.1 ≤ n →
      e_a ∈ (P1.factsOf ls).creations →
      e_b ∈ (P1.factsOf ls).creations →
      e_a.2.1 = e_b.2.1 →
      e_a.1 < e_b.1 →
      e_a.2.2 ≠ e_b.2.2 →
      (∀ e ∈ (P1.factsOf ls).creations, e.2.1 = e_b.2.1 →
        e_a.1 < e.1 → e.1 < e_b.1 →
        e.2.2 ∉ P1.committedList (P1.factsOf ls)) →
      e_a.2.2 ∈ P1.committedList (P1.factsOf ls) →
      e_b.2.2 ∈ P1.committedList (P1.factsOf ls) →
      P1.csnOf (P1.factsOf ls) e_a.2.2
        ≤ P1.snapOf (P1.factsOf ls) e_b.2.2
      ∧ P1.csnOf (P1.factsOf ls) e_a.2.2
        < P1.csnOf (P1.factsOf ls) e_b.2.2 := by
  intro n
  induction n with
  | zero =>
    intro ls e_a e_b hb0 _ _ _ hlt
    exact (Nat.not_lt_zero _ (Nat.le_zero.mp hb0 ▸ hlt)).elim
  | succ n ih =>
    intro ls e_a e_b hb_le he_a he_b hk hlt hab hbetween ha_v hb_v
    obtain ⟨ls₀, s_F, ⟨_, _⟩, hexec, hfeq⟩ := factsOf_prefix ls
    obtain ⟨ids_F, f_F, htr, htrf⟩ := traceFrom_complete hexec
      (ids := []) (f := P1.emptyFacts)
    have hf₀ : f_F = P1.factsOf ls := by
      rw [hfeq]
      exact htrf.symm
    have hI₀ : TraceInv initialState [] P1.emptyFacts :=
      traceInv_initial
    have hreach₀ : Reachable initialState := ⟨[], rfl⟩
    have hI_F : TraceInv s_F ids_F (P1.factsOf ls) :=
      hf₀ ▸ traceInv_run hreach₀ hI₀ htr
    have hkndC_F : (akeys (P1.factsOf ls).commits).Nodup :=
      hI_F.2.2.2.1.1
    have hkndS_F : (akeys (P1.factsOf ls).snaps).Nodup :=
      hI_F.2.2.2.1.2.1
    have haF : (e_a.2.2, P1.csnOf (P1.factsOf ls) e_a.2.2)
        ∈ (P1.factsOf ls).commits := by
      obtain ⟨c, hc⟩ := mem_committedList.mp ha_v
      rw [csnOf_eq_of_alookup (alookup_of_mem hkndC_F hc)]
      exact hc
    have hbF : (e_b.2.2, P1.csnOf (P1.factsOf ls) e_b.2.2)
        ∈ (P1.factsOf ls).commits := by
      obtain ⟨c, hc⟩ := mem_committedList.mp hb_v
      rw [csnOf_eq_of_alookup (alookup_of_mem hkndC_F hc)]
      exact hc
    cases creations_origin hI₀ hreach₀ htr (hf₀ ▸ he_b) with
    | inl hin =>
      simp [P1.emptyFacts] at hin
    | inr horig =>
      obtain ⟨ls₁, ls₂, s_c, ids_c, f_c, hdecomp, hpre_c, hI_c,
        hreach_c, hb_id, hb_notin, -, hb_app⟩ := horig
      obtain ⟨s_c', ids_c', f_c', s_n, ids_n, f_n, hpre_c',
        hns_c, hsf_c, hsuf_n⟩ :=
        traceFrom_split_step (hdecomp ▸ htr)
      have hidc : (s_c, ids_c, f_c) = (s_c', ids_c', f_c') :=
        Option.some.inj (hpre_c.symm.trans hpre_c')
      cases hidc
      have hstep1 : traceFrom s_c ids_c f_c
          [.applyWrite e_b.2.2 e_b.2.1]
          = some (s_n, ids_n, f_n) := by
        simp [traceFrom, hns_c, hsf_c]
      have hsuf_c1 : traceFrom s_c ids_c f_c
          ((.applyWrite e_b.2.2 e_b.2.1) :: ls₂)
          = some (s_F, ids_F, f_F) :=
        traceFrom_append hI_c hreach_c hstep1 hsuf_n
      have hsuf' : traceFrom s_c ids_c f_c
          ((.applyWrite e_b.2.2 e_b.2.1) :: ls₂)
          = some (s_F, ids_F, P1.factsOf ls) := hf₀ ▸ hsuf_c1
      have hfn : f_n.creations = f_c.creations ++ [e_b] :=
        (congrArg (fun f => f.creations)
          (congrArg Prod.snd hsf_c)).symm.trans hb_app
      have he_a_c : e_a ∈ f_c.creations := by
        cases creations_origin hI_c hreach_c hsuf_c1
            (hf₀ ▸ he_a) with
        | inl hin => exact hin
        | inr horig2 =>
          obtain ⟨ls₁', ls₂', s_x, ids_x, f_x, -, hpre_x, -, -,
            ha_id, -, -, -⟩ := horig2
          have hmono : f_c.nextId ≤ f_x.nextId :=
            nextId_mono_traceFrom hpre_x
          rw [← ha_id] at hmono
          exact (Nat.not_lt.mpr (hb_id.symm ▸ hmono) hlt).elim
      obtain ⟨vals_c, hM1c, hM2c, -, -, hM5c, hM6c, -, hM8c,
        hM9c, -⟩ := hI_c.2.2.1
      have hchain_a : e_a.1 ∈ P1.chainIds ids_c e_b.2.1 := by
        cases hM5c e_a he_a_c with
        | inl h => exact hk ▸ h
        | inr hrest =>
          cases hrest with
          | inl hst_ab =>
            exact absurd ha_v (by
              have hnc := aborted_not_committed hI_c hreach_c
                hsuf_c1 hst_ab
              rw [hf₀] at hnc
              exact hnc)
          | inr hthird =>
            obtain ⟨hnotin_status, hnotin_commits⟩ := hthird
            have hst_unk : statusOf s_c e_a.2.2 = .unknown := by
              have hlk : alookup s_c.status e_a.2.2 = none :=
                alookup_eq_none_of_forall_ne (fun p hp hh =>
                  hnotin_status (hh ▸ mem_akeys_of_mem hp))
              show (alookup s_c.status e_a.2.2).getD
                  TxStatus.unknown = TxStatus.unknown
              simp [hlk]
            cases commits_origin hI_c hreach_c hsuf_c1
                (hf₀ ▸ haF) with
            | inl hin =>
              exact absurd (mem_committedList.mpr ⟨_, hin⟩)
                hnotin_commits
            | inr horig3 =>
              obtain ⟨ls₁', ls₂', s_x, ids_x, f_x, -, hpre_x, -,
                -, -, hact_x⟩ := horig3
              exact absurd hact_x
                (statusOf_unknown_ne_active hI_c hreach_c hpre_x
                  hst_unk (hM8c _ he_a_c).2)
      cases hch_ids : P1.chainIds ids_c e_b.2.1 with
      | nil =>
        rw [hch_ids] at hchain_a
        exact (List.not_mem_nil hchain_a).elim
      | cons headId restIds =>
        have hhead_mem : headId ∈ P1.chainIds ids_c e_b.2.1 := by
          rw [hch_ids]
          exact List.mem_cons_self
        obtain ⟨he_h_c, hhead_lt⟩ := hM2c _ _ hhead_mem
        have hle_head : e_a.1 ≤ headId := by
          have hPW := hM6c e_b.2.1
          rw [hch_ids] at hPW
          obtain ⟨hforall, -⟩ := List.pairwise_cons.mp hPW
          rw [hch_ids] at hchain_a
          cases List.mem_cons.mp hchain_a with
          | inl h => exact Nat.le_of_eq h
          | inr h => exact Nat.le_of_lt (hforall _ h)
        have he_h_F : (headId, e_b.2.1, P1.creOf f_c headId)
            ∈ (P1.factsOf ls).creations := by
          obtain ⟨extra, hform, -⟩ := creations_append_form
            hsuf_c1
          rw [hf₀] at hform
          rw [hform]
          exact List.mem_append_left _ he_h_c
        have hch_chain : chainOf s_c e_b.2.1
            = versionOfId f_c vals_c headId
              :: restIds.map (versionOfId f_c vals_c) := by
          rw [hM1c, hch_ids, List.map_cons]
        have hhv : versionOfId f_c vals_c headId
            ∈ chainOf s_c e_b.2.1 := by
          rw [hch_chain]
          exact List.mem_cons_self
        have hentry_c : (e_b.2.1, chainOf s_c e_b.2.1)
            ∈ s_c.content :=
          mem_of_chainOf_ne (by
            rw [hch_chain]
            exact List.cons_ne_nil _ _)
        have hhead_csn : headId < e_b.1 := hb_id ▸ hhead_lt
        by_cases heq_head : e_a.1 = headId
        · have hcre_head : P1.creOf f_c headId = e_a.2.2 := by
            have h2 := creOf_eq_of_mem hM9c he_a_c
            rw [heq_head] at h2
            exact h2
          exact guard_csn_le_snap hI_c hreach_c hsuf' hns_c hab
            hch_chain hcre_head hhv haF hbF hkndC_F hkndS_F
        · have hlt_head : e_a.1 < headId :=
            Nat.lt_of_le_of_ne hle_head heq_head
          by_cases hh_a : P1.creOf f_c headId = e_a.2.2
          · exact guard_csn_le_snap hI_c hreach_c hsuf' hns_c
              hab hch_chain hh_a hhv haF hbF hkndC_F hkndS_F
          · by_cases hh_b : P1.creOf f_c headId = e_b.2.2
            · have hle_n : headId ≤ n :=
                Nat.le_of_lt_succ
                  (Nat.lt_of_lt_of_le hhead_csn hb_le)
              have hres := ih ls e_a (headId, e_b.2.1,
                P1.creOf f_c headId) hle_n he_a he_h_F hk
                hlt_head (by
                  show e_a.2.2 ≠ P1.creOf f_c headId
                  rw [hh_b]
                  exact hab)
                (fun e he hk_e h1 h2 => hbetween e he hk_e h1
                  (Nat.lt_trans h2 hhead_csn))
                ha_v (hh_b ▸ hb_v)
              rw [hh_b] at hres
              exact hres
            · have hnotin : P1.creOf f_c headId
                  ∉ P1.committedList (P1.factsOf ls) :=
                hbetween _ he_h_F rfl hlt_head hhead_csn
              cases hst_h : statusOf s_c (P1.creOf f_c headId) with
              | active =>
                have hlock : lockHolder s_c e_b.2.1
                    = some (P1.creOf f_c headId) :=
                  hI_c.1.creatorHoldsLock _ hentry_c _ hhv
                    (isActive_iff.mpr hst_h)
                have hlock2 : lockHolder s_c e_b.2.1
                    = some e_b.2.2 :=
                  lockHolder_of_applyWrite_step hns_c
                rw [hlock] at hlock2
                exact absurd (Option.some.inj hlock2) hh_b
              | committed cs =>
                obtain ⟨-, -, -, hC2c, -, -, -, -, -, -, -⟩ :=
                  hI_c.2.2.2.1
                have hmem : (P1.creOf f_c headId, cs)
                    ∈ (P1.factsOf ls).commits :=
                  commits_persist hI_c hreach_c hsuf'
                    (mem_of_alookup (hC2c _ cs hst_h))
                exact absurd (mem_committedList.mpr ⟨cs, hmem⟩)
                  hnotin
              | aborted =>
                have h2 := hI_c.1.creatorNotAborted _ hentry_c _
                  hhv
                exact absurd hst_h h2
              | unknown =>
                cases creations_origin hI₀ hreach₀ hpre_c he_h_c
                    with
                | inl hin =>
                  simp [P1.emptyFacts] at hin
                | inr horig_h =>
                  obtain ⟨ls₁₁, ls₁₂, s_h, ids_h, f_h, hdecomp_h,
                    hpre_h, hI_h, hreach_h, _, hh_notin, -,
                    hh_app⟩ := horig_h
                  obtain ⟨s_h', ids_h', f_h', s_h1, ids_h1, f_h1,
                    hpre_h', hns_h, hsf_h, hsuf_h⟩ :=
                    traceFrom_split_step (hdecomp_h ▸ hpre_c)
                  have hidh : (s_h, ids_h, f_h)
                      = (s_h', ids_h', f_h') :=
                    Option.some.inj (hpre_h.symm.trans hpre_h')
                  cases hidh
                  have hI_h1 : TraceInv s_h1 ids_h1 f_h1 :=
                    traceInv_step hI_h hreach_h hns_h hsf_h
                  have hreach_h1 : Reachable s_h1 := by
                    obtain ⟨ls_h0, hex_h⟩ := hreach_h
                    exact ⟨ls_h0 ++ [.applyWrite
                      (P1.creOf f_c headId) e_b.2.1],
                      runFrom_append_step initialState _ [] hex_h
                        hns_h rfl⟩
                  have hfh : f_h1.creations
                      = f_h.creations ++ [(headId, e_b.2.1,
                        P1.creOf f_c headId)] :=
                    (congrArg (fun f => f.creations)
                      (congrArg Prod.snd hsf_h)).symm.trans hh_app
                  have he_h_h1 : (headId, e_b.2.1,
                      P1.creOf f_c headId) ∈ f_h1.creations := by
                    rw [hfh]
                    exact List.mem_append_right _
                      (List.mem_singleton_self _)
                  have hst_h1 : statusOf s_h1
                      (P1.creOf f_c headId) = .active := by
                    have h2 := statusOf_applyWrite_step hns_h
                      (P1.creOf f_c headId)
                    have h3 : statusOf s_h (P1.creOf f_c headId)
                        = .active :=
                      isActive_iff.mp
                        (isActive_of_applyWrite_step hns_h)
                    rw [h3] at h2
                    exact h2
                  cases dropped_cases_from hI_h1 hreach_h1 hsuf_h
                      hst_h (hM8c _ he_h_c).2 with
                  | inl hD =>
                    obtain ⟨c, hc⟩ := hD
                    have hmem : (P1.creOf f_c headId, c)
                        ∈ (P1.factsOf ls).commits :=
                      commits_persist hI_c hreach_c hsuf' hc
                    exact absurd (mem_committedList.mpr
                      ⟨c, hmem⟩) hnotin
                  | inr hrest =>
                    cases hrest with
                    | inl hD =>
                      obtain ⟨ls₂₁, l', ls₂₂, hdecomp2, hlab2⟩ :=
                        hD
                      exact (abort_notin_of_chain_mem hI_h1
                        hreach_h1 hsuf_h he_h_c hhead_mem
                        hdecomp2 hlab2).elim
                    | inr hrest =>
                      cases hrest with
                      | inl hD =>
                        obtain ⟨c, hc⟩ := hD
                        have hseg : traceFrom s_h1 ids_h1 f_h1
                            (ls₁₂ ++ (.applyWrite e_b.2.2
                              e_b.2.1) :: ls₂)
                            = some (s_F, ids_F, f_F) :=
                          traceFrom_append hI_h1 hreach_h1 hsuf_h
                            hsuf_c1
                        have hmem : (P1.creOf f_c headId, c)
                            ∈ (P1.factsOf ls).commits :=
                          hf₀ ▸ commits_persist hI_h1 hreach_h1
                            hseg hc
                        exact absurd (mem_committedList.mpr
                          ⟨c, hmem⟩) hnotin
                      | inr hrest =>
                        cases hrest with
                        | inl hD =>
                          rw [hst_h1] at hD
                          cases hD
                        | inr hD =>
                          rw [hst_h1] at hD
                          cases hD.1

/-- Along a run, a burned id was either already burned at
the start or is nonzero (it began somewhere). -/
theorem burned_origin_of_run {s₀ s : State} {ls : List Label}
    (h : runFrom s₀ ls = some s) {T : TxId}
    (hmem : T ∈ s.burned) : T ∈ s₀.burned ∨ T ≠ 0 := by
  induction ls generalizing s₀ s with
  | nil =>
    cases h
    exact Or.inl hmem
  | cons l ls ih =>
    cases hns : nextState s₀ l with
    | none =>
      simp [runFrom, hns] at h
    | some s₁ =>
      have hrun : runFrom s₁ ls = some s := by
        have h2 : runFrom s₀ (l :: ls) = runFrom s₁ ls := by
          simp [runFrom, hns]
        rw [h2] at h
        exact h
      cases ih hrun hmem with
      | inr hne => exact Or.inr hne
      | inl hmem₁ =>
        cases burned_step_eq l hns with
        | inl heq =>
          rw [heq] at hmem₁
          exact Or.inl hmem₁
        | inr hbg =>
          obtain ⟨U, -, hU, heq⟩ := hbg
          rw [heq] at hmem₁
          cases List.mem_cons.mp hmem₁ with
          | inl hTU =>
            exact Or.inr (fun hz => hU (hTU ▸ hz))
          | inr hm => exact Or.inl hm

/-- A burned id in a reachable state is nonzero. -/
theorem burned_ne_zero {s : State} (hreach : Reachable s)
    {T : TxId} (h : T ∈ s.burned) : T ≠ 0 := by
  obtain ⟨ls, hls⟩ := hreach
  cases burned_origin_of_run hls h with
  | inl hm =>
    exact (List.not_mem_nil hm).elim
  | inr hne => exact hne

/-- List-level form of `exists_of_creOf_eq`. -/
theorem exists_of_creOf_go_eq {l : List (Nat × Key × TxId)}
    {id : Nat} {a : TxId} (h : P1.creOf.go id l = a)
    (ha : a ≠ 0) : ∃ k, (id, k, a) ∈ l := by
  induction l with
  | nil =>
    simp [P1.creOf.go] at h
    exact absurd h.symm ha
  | cons e rest ih =>
    obtain ⟨i, k, c⟩ := e
    have h2 : P1.creOf.go id ((i, k, c) :: rest)
        = if i = id then c else P1.creOf.go id rest := by
      simp [P1.creOf.go]
    rw [h2] at h
    by_cases hi : i = id
    · rw [if_pos hi] at h
      refine ⟨k, ?_⟩
      rw [← h, ← hi]
      exact List.mem_cons_self
    · rw [if_neg hi] at h
      obtain ⟨k', hk'⟩ := ih h
      exact ⟨k', List.mem_cons_of_mem _ hk'⟩

/-- A nonzero `creOf` value comes from an actual creation
entry. -/
theorem exists_of_creOf_eq {f : P1.Facts} {id : Nat}
    {a : TxId} (h : P1.creOf f id = a) (ha : a ≠ 0) :
    ∃ k, (id, k, a) ∈ f.creations :=
  exists_of_creOf_go_eq h ha

/-- Once committed, a transaction never becomes active
again along a trace (its only exit is `dropOutcome` to
`unknown`, from which the fate lemma applies). -/
theorem statusOf_committed_ne_active (hI : TraceInv s ids f)
    (hreach : Reachable s)
    (h : traceFrom s ids f ls = some (s', ids', f'))
    {T : TxId} {cs : Nat} (hst : statusOf s T = .committed cs) :
    statusOf s' T ≠ .active := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    rw [hst]
    exact fun hh => by cases hh
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      simp [traceFrom, hns] at h
    | some s₁ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₁ f₁ =>
        have htf : traceFrom s ids f (l :: ls)
            = traceFrom s₁ ids₁ f₁ ls := by
          simp [traceFrom, hns, hsf]
        rw [htf] at h
        have hI₁ : TraceInv s₁ ids₁ f₁ :=
          traceInv_step hI hreach hns hsf
        have hreach₁ : Reachable s₁ := by
          obtain ⟨ls₀, hls₀⟩ := hreach
          exact ⟨ls₀ ++ [l],
            runFrom_append_step initialState l [] hls₀ hns rfl⟩
        have hmem : (T, TxStatus.committed cs) ∈ s.status :=
          statusOf_mem hst (by intro hh; cases hh)
        have hburned : T ∈ s.burned :=
          hI.1.burnedCoherence.status _ hmem
        cases statusOf_step_spec l hns with
        | inl hfr =>
          exact ih hI₁ hreach₁ h (by rw [hfr]; exact hst)
        | inr hrr =>
          cases hrr with
          | inl hcase =>
            obtain ⟨U, -, hnb, -, hfr⟩ := hcase
            by_cases hTU : T = U
            · subst hTU
              exact absurd hburned hnb
            · exact ih hI₁ hreach₁ h
                (by rw [hfr T, if_neg hTU]; exact hst)
          | inr hrr =>
            cases hrr with
            | inl hcase =>
              obtain ⟨U, -, hact, hfr⟩ := hcase
              by_cases hTU : T = U
              · subst hTU
                rw [hst] at hact
                cases hact
              · exact ih hI₁ hreach₁ h
                  (by rw [hfr T, if_neg hTU]; exact hst)
            | inr hrr =>
              cases hrr with
              | inl hcase =>
                obtain ⟨U, -, hact, hfr⟩ := hcase
                by_cases hTU : T = U
                · subst hTU
                  rw [hst] at hact
                  cases hact
                · exact ih hI₁ hreach₁ h
                    (by rw [hfr T, if_neg hTU]; exact hst)
              | inr hcase =>
                obtain ⟨U, -, hfr⟩ := hcase
                by_cases hTU : T = U
                · subst hTU
                  have hst₁ : statusOf s₁ T = .unknown := by
                    rw [hfr T, if_pos rfl]
                  have hb₁ : T ∈ s₁.burned :=
                    burned_step_mono l hns hburned
                  exact statusOf_unknown_ne_active hI₁ hreach₁
                    h hst₁ hb₁
                · exact ih hI₁ hreach₁ h
                    (by rw [hfr T, if_neg hTU]; exact hst)

/-- Common setup for the edge theorems: the longest
enabled prefix of `ls`, its end state, the trace invariant
there, and the trace itself with the final facts in
`factsOf ls` form. -/
theorem factsOf_trace_setup (ls : List Label) :
    ∃ (s_F : State) (ids_F : List (Key × List Nat))
      (ls₀ : List Label),
      (∃ rest, ls = ls₀ ++ rest) ∧ Execution ls₀ s_F
      ∧ TraceInv s_F ids_F (P1.factsOf ls)
      ∧ traceFrom initialState [] P1.emptyFacts ls₀
        = some (s_F, ids_F, P1.factsOf ls) := by
  obtain ⟨ls₀, s_F, hpre, hexec, hfeq⟩ := factsOf_prefix ls
  obtain ⟨ids_F, f_F, htr, htrf⟩ := traceFrom_complete hexec
    (ids := []) (f := P1.emptyFacts)
  have hf₀ : f_F = P1.factsOf ls := by
    rw [hfeq]
    exact htrf.symm
  exact ⟨s_F, ids_F, ls₀, hpre, hexec,
    hf₀ ▸ traceInv_run ⟨[], rfl⟩ traceInv_initial htr,
    hf₀ ▸ htr⟩

/-- (WW) and (FCW) (§6.1.5): a ww edge `a →ww b` implies
`csn(a) ≤ S(b)` (the FCW guard fact) and `csn(a) < csn(b)`. -/
theorem ww_facts (ls : List Label) (a b : TxId)
    (h : P1.edgeWW ls a b = true) :
    P1.csnOf (P1.factsOf ls) a ≤ P1.snapOf (P1.factsOf ls) b
    ∧ P1.csnOf (P1.factsOf ls) a
      < P1.csnOf (P1.factsOf ls) b := by
  have hcomp : ((P1.isVertex (P1.factsOf ls) a = true
      ∧ P1.isVertex (P1.factsOf ls) b = true) ∧ (a != b) = true)
      ∧ P1.wwRaw (P1.factsOf ls) a b = true := by
    have h' := h
    simp only [P1.edgeWW, Bool.and_eq_true] at h'
    exact h'
  have hva : P1.isVertex (P1.factsOf ls) a = true := hcomp.1.1.1
  have hvb : P1.isVertex (P1.factsOf ls) b = true := hcomp.1.1.2
  have hne_b : (a != b) = true := hcomp.1.2
  have hraw : P1.wwRaw (P1.factsOf ls) a b = true := hcomp.2
  have ha_v : a ∈ P1.committedList (P1.factsOf ls) :=
    of_decide_eq_true hva
  have hb_v : b ∈ P1.committedList (P1.factsOf ls) :=
    of_decide_eq_true hvb
  have hab : a ≠ b := by
    intro hh
    rw [hh] at hne_b
    simp at hne_b
  obtain ⟨s_F, ids_F, ls₀, -, hexec, hI_F, htrF⟩ :=
    factsOf_trace_setup ls
  have hreach_F : Reachable s_F := ⟨ls₀, hexec⟩
  have hI₀ : TraceInv initialState [] P1.emptyFacts :=
    traceInv_initial
  have hreach₀ : Reachable initialState := ⟨[], rfl⟩
  have hkndC_F : (akeys (P1.factsOf ls).commits).Nodup :=
    hI_F.2.2.2.1.1
  have hkndS_F : (akeys (P1.factsOf ls).snaps).Nodup :=
    hI_F.2.2.2.1.2.1
  have haF : (a, P1.csnOf (P1.factsOf ls) a)
      ∈ (P1.factsOf ls).commits := by
    obtain ⟨c, hc⟩ := mem_committedList.mp ha_v
    rw [csnOf_eq_of_alookup (alookup_of_mem hkndC_F hc)]
    exact hc
  have hbF : (b, P1.csnOf (P1.factsOf ls) b)
      ∈ (P1.factsOf ls).commits := by
    obtain ⟨c, hc⟩ := mem_committedList.mp hb_v
    rw [csnOf_eq_of_alookup (alookup_of_mem hkndC_F hc)]
    exact hc
  have hraw2 : ((P1.creationKeys (P1.factsOf ls)).any (fun k =>
      P1.anyAdjPair (fun x y => x == a && y == b)
        ((P1.keyCreations (P1.factsOf ls) k).filter
          (fun e => decide
            (e.2 ∈ P1.committedList (P1.factsOf ls)))))
    || (P1.factsOf ls).marks.any (fun p => p.2 == b
      && P1.creOf (P1.factsOf ls) p.1 == a)) = true := hraw
  have hor : ((P1.creationKeys (P1.factsOf ls)).any (fun k =>
      P1.anyAdjPair (fun x y => x == a && y == b)
        ((P1.keyCreations (P1.factsOf ls) k).filter
          (fun e => decide
            (e.2 ∈ P1.committedList (P1.factsOf ls))))) = true
    ∨ (P1.factsOf ls).marks.any (fun p => p.2 == b
      && P1.creOf (P1.factsOf ls) p.1 == a) = true) := by
    simpa only [Bool.or_eq_true] using hraw2
  cases hor with
  | inl hadj =>
    obtain ⟨k, -, hadj⟩ := List.any_eq_true.mp hadj
    obtain ⟨pre, x, y, post, hform, hxy⟩ := anyAdjPair_some hadj
    obtain ⟨xid, xc⟩ := x
    obtain ⟨yid, yc⟩ := y
    have hxy' : (xc == a && yc == b) = true := hxy
    have hxc : (xc == a) = true := by
      have h' := hxy'
      simp only [Bool.and_eq_true] at h'
      exact h'.1
    have hyc : (yc == b) = true := by
      have h' := hxy'
      simp only [Bool.and_eq_true] at h'
      exact h'.2
    have hxc2 : xc = a := beq_iff_eq.mp hxc
    have hyc2 : yc = b := beq_iff_eq.mp hyc
    have hx_mem : (xid, xc)
        ∈ ((P1.keyCreations (P1.factsOf ls) k).filter
          (fun e => decide
            (e.2 ∈ P1.committedList (P1.factsOf ls)))) := by
      rw [hform]
      exact List.mem_append.mpr (Or.inr List.mem_cons_self)
    have hy_mem : (yid, yc)
        ∈ ((P1.keyCreations (P1.factsOf ls) k).filter
          (fun e => decide
            (e.2 ∈ P1.committedList (P1.factsOf ls)))) := by
      rw [hform]
      exact List.mem_append.mpr
        (Or.inr (List.mem_cons.mpr (Or.inr List.mem_cons_self)))
    have hx_kc : (xid, xc)
        ∈ P1.keyCreations (P1.factsOf ls) k :=
      (List.mem_filter.mp hx_mem).1
    have hy_kc : (yid, yc)
        ∈ P1.keyCreations (P1.factsOf ls) k :=
      (List.mem_filter.mp hy_mem).1
    have he_a : (xid, k, xc) ∈ (P1.factsOf ls).creations :=
      keyCreations_mem hx_kc
    have he_b : (yid, k, yc) ∈ (P1.factsOf ls).creations :=
      keyCreations_mem hy_kc
    have hasc : AscPairs Prod.fst
        ((P1.keyCreations (P1.factsOf ls) k).filter
          (fun e => decide
            (e.2 ∈ P1.committedList (P1.factsOf ls)))) := by
      intro u v huv
      have huv2 : BeforeIn u v
          (P1.keyCreations (P1.factsOf ls) k) :=
        beforeIn_of_filter huv
      have huv3 := keyCreations_beforeIn huv2
      obtain ⟨-, -, -, -, -, -, -, hM7F, -, -, -⟩ := hI_F.2.2.1
      exact pairwise_beforeIn hM7F huv3
    have hlt : xid < yid := by
      have hbefore : BeforeIn (xid, xc) (yid, yc)
          ((P1.keyCreations (P1.factsOf ls) k).filter
            (fun e => decide
              (e.2 ∈ P1.committedList (P1.factsOf ls)))) :=
        ⟨pre, [], post, by simpa using hform⟩
      exact hasc _ _ hbefore
    have hres := ww_adjacent_facts yid ls (xid, k, xc)
      (yid, k, yc) (Nat.le_refl _) he_a he_b rfl hlt
      (by rw [hxc2, hyc2]; exact hab)
      (by
        intro e he hk_e h1 h2 hmem
        obtain ⟨eid, ek, ec⟩ := e
        change ek = k at hk_e
        rw [hk_e] at he
        have hz_mem : (eid, ec)
            ∈ ((P1.keyCreations (P1.factsOf ls) k).filter
              (fun e => decide
                (e.2 ∈ P1.committedList (P1.factsOf ls)))) := by
          refine List.mem_filter.mpr ⟨?_, ?_⟩
          · exact mem_keyCreations he
          · show decide (ec ∈ P1.committedList (P1.factsOf ls))
              = true
            simp [hmem]
        exact asc_no_between hasc hform hz_mem h1 h2)
      (by rw [hxc2]; exact ha_v) (by rw [hyc2]; exact hb_v)
    rw [hxc2, hyc2] at hres
    exact hres
  | inr hmarks =>
    obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hmarks
    obtain ⟨pid, pd⟩ := p
    have hp' : (pd == b
        && P1.creOf (P1.factsOf ls) pid == a) = true := hp_eq
    have hpd : (pd == b) = true := by
      have h' := hp'
      simp only [Bool.and_eq_true] at h'
      exact h'.1
    have hcre : (P1.creOf (P1.factsOf ls) pid == a) = true := by
      have h' := hp'
      simp only [Bool.and_eq_true] at h'
      exact h'.2
    have hpd2 : pd = b := beq_iff_eq.mp hpd
    have hcre2 : P1.creOf (P1.factsOf ls) pid = a :=
      beq_iff_eq.mp hcre
    have hmarks_mem : (pid, b) ∈ (P1.factsOf ls).marks := by
      rw [← hpd2]
      exact hp_mem
    have ha0 : a ≠ 0 := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hC10F⟩ :=
        hI_F.2.2.2.1
      exact burned_ne_zero hreach_F
        (hC10F a _ (alookup_of_mem hkndC_F haF))
    obtain ⟨k, hk_entry⟩ := exists_of_creOf_eq hcre2 ha0
    cases marks_origin hI₀ hreach₀ htrF hmarks_mem with
    | inl hin =>
      simp [P1.emptyFacts] at hin
    | inr horig =>
      obtain ⟨ls₁, ls₂, s_d, ids_d, f_d, k, restIds, hdecomp,
        hpre_d, hI_d, hreach_d, -, hchain_d, -⟩ := horig
      obtain ⟨s_d', ids_d', f_d', s_n, ids_n, f_n, hpre_d',
        hns_d, hsf_d, hsuf_n⟩ :=
        traceFrom_split_step (hdecomp ▸ htrF)
      have hidd : (s_d, ids_d, f_d) = (s_d', ids_d', f_d') :=
        Option.some.inj (hpre_d.symm.trans hpre_d')
      cases hidd
      have hstep1 : traceFrom s_d ids_d f_d [.applyWrite b k]
          = some (s_n, ids_n, f_n) := by
        simp [traceFrom, hns_d, hsf_d]
      have hsuf' : traceFrom s_d ids_d f_d
          ((.applyWrite b k) :: ls₂)
          = some (s_F, ids_F, P1.factsOf ls) :=
        traceFrom_append hI_d hreach_d hstep1 hsuf_n
      obtain ⟨vals_d, hM1d, hM2d, -, -, -, -, -, -, hM9d, -⟩ :=
        hI_d.2.2.1
      have hhead_mem_d : pid ∈ P1.chainIds ids_d k := by
        rw [hchain_d]
        exact List.mem_cons_self
      obtain ⟨he_d, -⟩ := hM2d k pid hhead_mem_d
      obtain ⟨-, -, -, -, -, -, -, -, -, hM9F, -⟩ := hI_F.2.2.1
      have hcre_d : P1.creOf f_d pid = a := by
        have h1 : (pid, k, P1.creOf f_d pid)
            ∈ (P1.factsOf ls).creations := by
          obtain ⟨extra, hform2, -⟩ := creations_append_form hsuf'
          rw [hform2]
          exact List.mem_append_left _ he_d
        have e1 := creOf_eq_of_mem hM9F h1
        have e2 := creOf_eq_of_mem hM9F hk_entry
        exact e1.symm.trans e2
      have hch_chain_d : chainOf s_d k
          = versionOfId f_d vals_d pid
            :: restIds.map (versionOfId f_d vals_d) := by
        rw [hM1d, hchain_d, List.map_cons]
      have hhv_d : versionOfId f_d vals_d pid
          ∈ chainOf s_d k := by
        rw [hch_chain_d]
        exact List.mem_cons_self
      exact guard_csn_le_snap hI_d hreach_d hsuf' hns_d hab
        hch_chain_d hcre_d hhv_d haF hbF hkndC_F hkndS_F

/-- (FCW) corollary: the guard half of `ww_facts`. -/
theorem ww_csn_le_snap (ls : List Label) (a b : TxId)
    (h : P1.edgeWW ls a b = true) :
    P1.csnOf (P1.factsOf ls) a
      ≤ P1.snapOf (P1.factsOf ls) b :=
  (ww_facts ls a b h).1

/-- (WW) corollary: the strict half of `ww_facts`. -/
theorem ww_csn_lt (ls : List Label) (a b : TxId)
    (h : P1.edgeWW ls a b = true) :
    P1.csnOf (P1.factsOf ls) a
      < P1.csnOf (P1.factsOf ls) b :=
  (ww_facts ls a b h).2

/-- No interposition edge exists in the guarded model. -/
theorem no_interposition (ls : List Label) (a b : TxId) :
    P1.InterpositionEdge ls a b = false := by
  by_cases h : P1.edgeWW ls a b = true
  · have hle := ww_csn_le_snap ls a b h
    rw [P1.InterpositionEdge, h]
    have hdec : decide (P1.snapOf (P1.factsOf ls) b
        < P1.csnOf (P1.factsOf ls) a) = false :=
      decide_eq_false (Nat.not_lt.mpr hle)
    rw [hdec]
    rfl
  · have h2 : P1.edgeWW ls a b = false := by
      cases h3 : P1.edgeWW ls a b with
      | false => rfl
      | true => exact absurd h3 h
    rw [P1.InterpositionEdge, h2]
    rfl

/-- A read event's snapshot is at most the read state's
commit sequence. -/
theorem snap_le_commitSeq_of_read (hI_r : TraceInv s_r ids_r f_r)
    {ev : P1.ReadEvent}
    (hev : ev = P1.mkRead s_r ids_r f_r ev.reader ev.key)
    (hact : isActive s_r ev.reader = true) :
    ev.snap ≤ s_r.commitSeq := by
  obtain ⟨-, -, -, -, -, -, hC5, hC6, -, -, -⟩ := hI_r.2.2.2.1
  have h1 := hC6 ev.reader hact
  have h2 := (hC5 ev.reader _ h1).1
  have h3 : ev.snap = snapshotOf s_r ev.reader := by
    have h4 := mkRead_snap s_r ids_r f_r ev.reader ev.key
    rw [← hev] at h4
    exact h4
  rw [h3]
  exact h2

/-- If `b`'s commit entry is not yet present at the start
of a segment, its csn is at least the start's commit
sequence plus one. -/
theorem csn_ge_succ_of_commit_origin
    (hI_r : TraceInv s_r ids_r f_r) (hreach_r : Reachable s_r)
    {ls₂ : List Label} {s_F : State}
    {ids_F : List (Key × List Nat)} {F : P1.Facts} {b : TxId}
    (hsuf : traceFrom s_r ids_r f_r ls₂
      = some (s_F, ids_F, F))
    (hbF : (b, P1.csnOf F b) ∈ F.commits)
    (hnotin : (b, P1.csnOf F b) ∉ f_r.commits) :
    s_r.commitSeq + 1 ≤ P1.csnOf F b := by
  cases commits_origin hI_r hreach_r hsuf hbF with
  | inl hin => exact absurd hin hnotin
  | inr horig =>
    obtain ⟨ls₁', ls₂', s_x, ids_x, f_x, -, hpre_x, -, -,
      hcsn, -⟩ := horig
    rw [hcsn]
    exact Nat.add_le_add_right
      (commitSeq_mono_traceFrom hpre_x) 1

/-- An active transaction has no commit entry yet. -/
theorem commits_notin_of_active (hI_r : TraceInv s_r ids_r f_r)
    {F : P1.Facts} {b : TxId} (hact : isActive s_r b = true) :
    (b, P1.csnOf F b) ∉ f_r.commits := by
  intro hmem
  obtain ⟨hkndC_r, -, -, -, hC3, -, -, -, -, -, -⟩ :=
    hI_r.2.2.2.1
  have hlk : alookup f_r.commits b = some (P1.csnOf F b) :=
    alookup_of_mem hkndC_r hmem
  cases hC3 b _ hlk with
  | inl hcom =>
    have hact' : statusOf s_r b = .active := isActive_iff.mp hact
    rw [hact'] at hcom
    cases hcom
  | inr hnotin =>
    have hmem2 : (b, TxStatus.active) ∈ s_r.status :=
      statusOf_mem (isActive_iff.mp hact)
        (by intro hh; cases hh)
    exact hnotin (mem_akeys_of_mem hmem2)

/-- (W) (§6.1.5): a wr edge `a →wr b` implies
`csn(a) ≤ S(b)`: the version `b` observed was created by
a transaction that had committed by `b`'s snapshot, or
whose commit is recorded in the facts by the read point
with csn at most the snapshot of the (then active) reader
(C4), or whose status at the read point is `unknown` —
in which case it cannot commit afterwards without having
been active, contradiction — so the C4 case is the only
one. -/
theorem wr_csn_le_snap (ls : List Label) (a b : TxId)
    (h : P1.edgeWR ls a b = true) :
    P1.csnOf (P1.factsOf ls) a
      ≤ P1.snapOf (P1.factsOf ls) b := by
  have hcomp : ((P1.isVertex (P1.factsOf ls) a = true
      ∧ P1.isVertex (P1.factsOf ls) b = true) ∧ (a != b) = true)
      ∧ P1.wrRaw (P1.factsOf ls) a b = true := by
    have h' := h
    simp only [P1.edgeWR, Bool.and_eq_true] at h'
    exact h'
  have hva : P1.isVertex (P1.factsOf ls) a = true := hcomp.1.1.1
  have hvb : P1.isVertex (P1.factsOf ls) b = true := hcomp.1.1.2
  have hne_b : (a != b) = true := hcomp.1.2
  have hraw : P1.wrRaw (P1.factsOf ls) a b = true := hcomp.2
  have ha_v : a ∈ P1.committedList (P1.factsOf ls) :=
    of_decide_eq_true hva
  have hb_v : b ∈ P1.committedList (P1.factsOf ls) :=
    of_decide_eq_true hvb
  have hab : a ≠ b := by
    intro hh
    rw [hh] at hne_b
    simp at hne_b
  obtain ⟨s_F, ids_F, ls₀, -, hexec, hI_F, htrF⟩ :=
    factsOf_trace_setup ls
  have hreach_F : Reachable s_F := ⟨ls₀, hexec⟩
  have hI₀ : TraceInv initialState [] P1.emptyFacts :=
    traceInv_initial
  have hreach₀ : Reachable initialState := ⟨[], rfl⟩
  have hkndC_F : (akeys (P1.factsOf ls).commits).Nodup :=
    hI_F.2.2.2.1.1
  have haF : (a, P1.csnOf (P1.factsOf ls) a)
      ∈ (P1.factsOf ls).commits := by
    obtain ⟨c, hc⟩ := mem_committedList.mp ha_v
    rw [csnOf_eq_of_alookup (alookup_of_mem hkndC_F hc)]
    exact hc
  have hraw2 : (P1.factsOf ls).reads.any (fun ev =>
      ev.reader == b && ev.anchorVisible
      && ev.anchorCreator == a) = true := hraw
  obtain ⟨ev, hev_mem, hev_eq⟩ := List.any_eq_true.mp hraw2
  have hev1 : (ev.reader == b) = true := by
    have h' := hev_eq
    simp only [Bool.and_eq_true] at h'
    exact h'.1.1
  have hev2 : ev.anchorVisible = true := by
    have h' := hev_eq
    simp only [Bool.and_eq_true] at h'
    exact h'.1.2
  have hev3 : (ev.anchorCreator == a) = true := by
    have h' := hev_eq
    simp only [Bool.and_eq_true] at h'
    exact h'.2
  have hreader : ev.reader = b := beq_iff_eq.mp hev1
  have hcreator : ev.anchorCreator = a := beq_iff_eq.mp hev3
  cases reads_origin hI₀ hreach₀ htrF hev_mem with
  | inl hin =>
    simp [P1.emptyFacts] at hin
  | inr horig =>
    obtain ⟨ls₁, l_r, ls₂, s_r, ids_r, f_r, hdecomp, hpre_r,
      hI_r, hreach_r, -, hev_mk, hkind⟩ := horig
    obtain ⟨s_r', ids_r', f_r', s_n, ids_n, f_n, hpre_r',
      hns_r', hsf_r, hsuf_n⟩ :=
      traceFrom_split_step (hdecomp ▸ htrF)
    have hidr : (s_r, ids_r, f_r) = (s_r', ids_r', f_r') :=
      Option.some.inj (hpre_r.symm.trans hpre_r')
    cases hidr
    have hstep1 : traceFrom s_r ids_r f_r [l_r]
        = some (s_n, ids_n, f_n) := by
      simp [traceFrom, hns_r', hsf_r]
    have hsuf_r : traceFrom s_r ids_r f_r (l_r :: ls₂)
        = some (s_F, ids_F, P1.factsOf ls) :=
      traceFrom_append hI_r hreach_r hstep1 hsuf_n
    have hact_b : isActive s_r b = true := by
      cases hkind with
      | inl hg =>
        obtain ⟨v, hv⟩ := hg
        rw [hv] at hns_r'
        have h2 := isActive_of_get_step hns_r'
        rw [hreader] at h2
        exact h2
      | inr hs =>
        obtain ⟨lo, hi, r, hr⟩ := hs
        rw [hr] at hns_r'
        have h2 := isActive_of_scan_step hns_r'
        rw [hreader] at h2
        exact h2
    have hspec := mkRead_anchor_spec s_r ids_r f_r ev.reader
      ev.key
    rw [← hev_mk] at hspec
    cases hspec with
    | inl hnone =>
      have h2 : ev.anchorVisible = false := by
        have hev_eq2 : ev = ⟨ev.reader, ev.key,
            snapshotOf s_r ev.reader, none, false, 0⟩ := by
          rw [hev_mk, mkRead_eq, hnone.2]
        rw [hev_eq2]
      rw [h2] at hev2
      cases hev2
    | inr hsome =>
      obtain ⟨id₀, vis, hanchor, hvis_eq, hcre_eq, hw⟩ := hsome
      have hvis : vis = true := hvis_eq.symm.trans hev2
      rw [hvis] at hw
      obtain ⟨hvis_creator, hid₀mem⟩ :=
        walkChain_visible_creator hw
      have hsnap_ev : ev.snap = snapshotOf s_r ev.reader := by
        have h4 := mkRead_snap s_r ids_r f_r ev.reader ev.key
        rw [← hev_mk] at h4
        exact h4
      have hcre_id : P1.creOf f_r id₀ = a :=
        hcre_eq.symm.trans hcreator
      rw [← hsnap_ev, hcre_id] at hvis_creator
      have h3 : ev.snap = P1.snapOf (P1.factsOf ls) b := by
        have h4 := read_snap_eq hev_mem
        rw [hreader] at h4
        exact h4
      cases creatorVisible_cases hvis_creator
          (by rw [hreader]; exact hab) with
      | inr hcom =>
        obtain ⟨cs, hst, hle⟩ := hcom
        obtain ⟨-, -, -, hC2r, -, -, -, -, -, -, -⟩ :=
          hI_r.2.2.2.1
        have hcs : cs = P1.csnOf (P1.factsOf ls) a := by
          have h1 : (a, cs) ∈ (P1.factsOf ls).commits :=
            commits_persist hI_r hreach_r hsuf_r
              (mem_of_alookup (hC2r a cs (by exact hst)))
          exact (csnOf_eq_of_alookup
            (alookup_of_mem hkndC_F h1)).symm
        rw [hcs] at hle
        rw [← h3]
        exact hle
      | inl hunk =>
        have hst_unk : statusOf s_r a = .unknown := hunk
        by_cases hmem_r : (a, P1.csnOf (P1.factsOf ls) a)
            ∈ f_r.commits
        · obtain ⟨hkndC_r, -, -, -, hC3r, hC4r, -, -, -, -,
            -⟩ := hI_r.2.2.2.1
          have hlk : alookup f_r.commits a
              = some (P1.csnOf (P1.factsOf ls) a) :=
            alookup_of_mem hkndC_r hmem_r
          cases hC3r a _ hlk with
          | inl hcom =>
            rw [hst_unk] at hcom
            cases hcom
          | inr hnotin =>
            have hle := (hC4r a _ hlk hnotin).2 b hact_b
            rw [← h3, hsnap_ev, hreader]
            exact hle
        · cases commits_origin hI_r hreach_r hsuf_r haF with
          | inl hin => exact absurd hin hmem_r
          | inr horig =>
            obtain ⟨ls₁', ls₂', s_x, ids_x, f_x, -, hpre_x, -,
              -, -, hact_x⟩ := horig
            have hburned_a : a ∈ s_r.burned := by
              obtain ⟨-, -, hM2r, -, -, -, -, -, hM8r, -, -⟩ :=
                hI_r.2.2.1
              obtain ⟨hent, -⟩ := hM2r ev.key id₀ hid₀mem
              rw [hcre_id] at hent
              exact (hM8r _ hent).2
            exact absurd hact_x
              (statusOf_unknown_ne_active hI_r hreach_r hpre_x
                hst_unk hburned_a)

/-- (RW) (§6.1.5): an rw edge `a →rw b` implies
`S(a) < csn(b)`.  The three read-side shapes of the
amended `rwRaw`: the next committed creator after the
anchor (A1: the anchor's chain successor in creation
order was already created at the read point and skipped
as invisible, or was created later, or its creator had
already resolved), the deleter arm (A2: the mark stands
in the read facts and does not apply at the snapshot —
the S0.4 gate — or the delete happened after the read),
and the absent-anchor / scan shapes (A0/B: the
`firstAfterCsnIn` cut is definitional).  Staged-overlay
observations never produce a read event at all
(`stepFacts` records none for staged keys, and scan
events exclude staged keys), so they cannot fire an rw
edge. -/
theorem rw_snap_lt_csn (ls : List Label) (a b : TxId)
    (h : P1.edgeRW ls a b = true) :
    P1.snapOf (P1.factsOf ls) a
      < P1.csnOf (P1.factsOf ls) b := by
  have hcomp : ((P1.isVertex (P1.factsOf ls) a = true
      ∧ P1.isVertex (P1.factsOf ls) b = true) ∧ (a != b) = true)
      ∧ P1.rwRaw (P1.factsOf ls) a b = true := by
    have h' := h
    simp only [P1.edgeRW, Bool.and_eq_true] at h'
    exact h'
  have hva : P1.isVertex (P1.factsOf ls) a = true := hcomp.1.1.1
  have hvb : P1.isVertex (P1.factsOf ls) b = true := hcomp.1.1.2
  have hne_b : (a != b) = true := hcomp.1.2
  have hraw : P1.rwRaw (P1.factsOf ls) a b = true := hcomp.2
  have ha_v : a ∈ P1.committedList (P1.factsOf ls) :=
    of_decide_eq_true hva
  have hb_v : b ∈ P1.committedList (P1.factsOf ls) :=
    of_decide_eq_true hvb
  have hab : a ≠ b := by
    intro hh
    rw [hh] at hne_b
    simp at hne_b
  obtain ⟨s_F, ids_F, ls₀, -, hexec, hI_F, htrF⟩ :=
    factsOf_trace_setup ls
  have hreach_F : Reachable s_F := ⟨ls₀, hexec⟩
  have hI₀ : TraceInv initialState [] P1.emptyFacts :=
    traceInv_initial
  have hreach₀ : Reachable initialState := ⟨[], rfl⟩
  have hkndC_F : (akeys (P1.factsOf ls).commits).Nodup :=
    hI_F.2.2.2.1.1
  have hbF : (b, P1.csnOf (P1.factsOf ls) b)
      ∈ (P1.factsOf ls).commits := by
    obtain ⟨c, hc⟩ := mem_committedList.mp hb_v
    rw [csnOf_eq_of_alookup (alookup_of_mem hkndC_F hc)]
    exact hc
  have hb0 : b ≠ 0 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hC10F⟩ := hI_F.2.2.2.1
    exact burned_ne_zero hreach_F
      (hC10F b _ (alookup_of_mem hkndC_F hbF))
  have hraw2 : ((P1.factsOf ls).reads.any (fun ev =>
      ev.reader == a &&
        match ev.anchor with
        | some id =>
          (P1.nextAfterIn (P1.factsOf ls) id
            (P1.keyCreations (P1.factsOf ls) ev.key) == some b)
          || (ev.anchorVisible
            && P1.delOf (P1.factsOf ls) id != 0
            && P1.delOf (P1.factsOf ls) id == b)
        | none =>
          P1.firstAfterCsnIn (P1.factsOf ls) ev.snap
            (P1.keyCreations (P1.factsOf ls) ev.key) == some b)
    || (P1.factsOf ls).scans.any (fun sev =>
      sev.reader == a && (P1.creationKeys (P1.factsOf ls)).any
        (fun k =>
          decide (sev.lo ≤ k ∧ k < sev.hi)
          && !(sev.contentKeys.contains k)
          && !(sev.stagedKeys.contains k)
          && P1.firstAfterCsnIn (P1.factsOf ls) sev.snap
            (P1.keyCreations (P1.factsOf ls) k)
            == some b))) = true := hraw
  have hor : ((P1.factsOf ls).reads.any (fun ev =>
      ev.reader == a &&
        match ev.anchor with
        | some id =>
          (P1.nextAfterIn (P1.factsOf ls) id
            (P1.keyCreations (P1.factsOf ls) ev.key) == some b)
          || (ev.anchorVisible
            && P1.delOf (P1.factsOf ls) id != 0
            && P1.delOf (P1.factsOf ls) id == b)
        | none =>
          P1.firstAfterCsnIn (P1.factsOf ls) ev.snap
            (P1.keyCreations (P1.factsOf ls) ev.key)
            == some b)) = true
    ∨ ((P1.factsOf ls).scans.any (fun sev =>
      sev.reader == a && (P1.creationKeys (P1.factsOf ls)).any
        (fun k =>
          decide (sev.lo ≤ k ∧ k < sev.hi)
          && !(sev.contentKeys.contains k)
          && !(sev.stagedKeys.contains k)
          && P1.firstAfterCsnIn (P1.factsOf ls) sev.snap
            (P1.keyCreations (P1.factsOf ls) k)
            == some b))) = true := by
    simpa only [Bool.or_eq_true] using hraw2
  cases hor with
  | inr hscans =>
    obtain ⟨sev, hsev_mem, hsev_eq⟩ := List.any_eq_true.mp hscans
    have hreader_s : sev.reader = a := by
      have h' := hsev_eq
      simp only [Bool.and_eq_true] at h'
      exact beq_iff_eq.mp h'.1
    have hrest : (P1.creationKeys (P1.factsOf ls)).any (fun k =>
        decide (sev.lo ≤ k ∧ k < sev.hi)
        && !(sev.contentKeys.contains k)
        && !(sev.stagedKeys.contains k)
        && P1.firstAfterCsnIn (P1.factsOf ls) sev.snap
          (P1.keyCreations (P1.factsOf ls) k)
          == some b) = true := by
      have h' := hsev_eq
      simp only [Bool.and_eq_true] at h'
      exact h'.2
    obtain ⟨k, -, hk_eq⟩ := List.any_eq_true.mp hrest
    have hk_last : (P1.firstAfterCsnIn (P1.factsOf ls) sev.snap
        (P1.keyCreations (P1.factsOf ls) k) == some b)
        = true := by
      have h' := hk_eq
      simp only [Bool.and_eq_true] at h'
      exact h'.2
    have hnxt : P1.firstAfterCsnIn (P1.factsOf ls) sev.snap
        (P1.keyCreations (P1.factsOf ls) k) = some b :=
      beq_iff_eq.mp hk_last
    obtain ⟨e, -, -, -, hgt⟩ := firstAfterCsnIn_some hnxt
    have h3 : sev.snap = P1.snapOf (P1.factsOf ls) a := by
      have h4 := scan_snap_eq hsev_mem
      rw [hreader_s] at h4
      exact h4
    rw [← h3]
    exact hgt
  | inl hreads =>
    obtain ⟨ev, hev_mem, hev_eq⟩ := List.any_eq_true.mp hreads
    have hreader : ev.reader = a := by
      have h' := hev_eq
      simp only [Bool.and_eq_true] at h'
      exact beq_iff_eq.mp h'.1
    have hmatch : (match ev.anchor with
        | some id =>
          (P1.nextAfterIn (P1.factsOf ls) id
            (P1.keyCreations (P1.factsOf ls) ev.key) == some b)
          || (ev.anchorVisible
            && P1.delOf (P1.factsOf ls) id != 0
            && P1.delOf (P1.factsOf ls) id == b)
        | none =>
          P1.firstAfterCsnIn (P1.factsOf ls) ev.snap
            (P1.keyCreations (P1.factsOf ls) ev.key)
            == some b) = true := by
      have h' := hev_eq
      simp only [Bool.and_eq_true] at h'
      exact h'.2
    cases reads_origin hI₀ hreach₀ htrF hev_mem with
    | inl hin =>
      simp [P1.emptyFacts] at hin
    | inr horig =>
      obtain ⟨ls₁, l_r, ls₂, s_r, ids_r, f_r, hdecomp, hpre_r,
        hI_r, hreach_r, -, hev_mk, hkind⟩ := horig
      obtain ⟨s_r', ids_r', f_r', s_n, ids_n, f_n, hpre_r',
        hns_r', hsf_r, hsuf_n⟩ :=
        traceFrom_split_step (hdecomp ▸ htrF)
      have hidr : (s_r, ids_r, f_r) = (s_r', ids_r', f_r') :=
        Option.some.inj (hpre_r.symm.trans hpre_r')
      cases hidr
      have hstep1 : traceFrom s_r ids_r f_r [l_r]
          = some (s_n, ids_n, f_n) := by
        simp [traceFrom, hns_r', hsf_r]
      have hsuf_r : traceFrom s_r ids_r f_r (l_r :: ls₂)
          = some (s_F, ids_F, P1.factsOf ls) :=
        traceFrom_append hI_r hreach_r hstep1 hsuf_n
      have hact_ev : isActive s_r ev.reader = true := by
        cases hkind with
        | inl hg =>
          obtain ⟨v, hv⟩ := hg
          rw [hv] at hns_r'
          exact isActive_of_get_step hns_r'
        | inr hs =>
          obtain ⟨lo, hi, r, hr⟩ := hs
          rw [hr] at hns_r'
          exact isActive_of_scan_step hns_r'
      have hsnap_le : ev.snap ≤ s_r.commitSeq :=
        snap_le_commitSeq_of_read hI_r hev_mk hact_ev
      have hgoal_snap : ev.snap
          = P1.snapOf (P1.factsOf ls) a := by
        have h4 := read_snap_eq hev_mem
        rw [hreader] at h4
        exact h4
      have hsnap_ev : ev.snap = snapshotOf s_r ev.reader := by
        have h4 := mkRead_snap s_r ids_r f_r ev.reader ev.key
        rw [← hev_mk] at h4
        exact h4
      cases hanchor : ev.anchor with
      | none =>
        rw [hanchor] at hmatch
        have hnxt : P1.firstAfterCsnIn (P1.factsOf ls) ev.snap
            (P1.keyCreations (P1.factsOf ls) ev.key)
            = some b := by
          have h' := hmatch
          dsimp only at h'
          exact beq_iff_eq.mp h'
        obtain ⟨e, -, -, -, hgt⟩ := firstAfterCsnIn_some hnxt
        rw [← hgoal_snap]
        exact hgt
      | some id₀ =>
        rw [hanchor] at hmatch
        have hmatch2 : ((P1.nextAfterIn (P1.factsOf ls) id₀
            (P1.keyCreations (P1.factsOf ls) ev.key) == some b)
          || (ev.anchorVisible
            && P1.delOf (P1.factsOf ls) id₀ != 0
            && P1.delOf (P1.factsOf ls) id₀ == b)) = true := by
          have h' := hmatch
          dsimp only at h'
          exact h'
        have hor2 : (P1.nextAfterIn (P1.factsOf ls) id₀
            (P1.keyCreations (P1.factsOf ls) ev.key)
            == some b) = true
          ∨ (ev.anchorVisible
            && P1.delOf (P1.factsOf ls) id₀ != 0
            && P1.delOf (P1.factsOf ls) id₀ == b) = true := by
          simpa only [Bool.or_eq_true] using hmatch2
        -- the walkChain stop for this anchor
        have hspec := mkRead_anchor_spec s_r ids_r f_r
          ev.reader ev.key
        rw [← hev_mk] at hspec
        have hw : ∃ vis, P1.walkChain s_r.status ev.snap a f_r
            (P1.chainIds ids_r ev.key) = some (id₀, vis)
            ∧ ev.anchorVisible = vis := by
          cases hspec with
          | inl hnone =>
            rw [hanchor] at hnone
            cases hnone.1
          | inr hsome =>
            obtain ⟨id, vis, hanchor_eq, hvis_eq, -, hw0⟩ :=
              hsome
            rw [hanchor] at hanchor_eq
            have hid : id = id₀ := (Option.some.inj
              hanchor_eq).symm
            subst hid
            refine ⟨vis, ?_, hvis_eq⟩
            rw [← hsnap_ev, hreader] at hw0
            exact hw0
        obtain ⟨vis, hw, hvis_eq⟩ := hw
        cases hor2 with
        | inl hnxt_b =>
          -- (A1) next committed creator after the anchor
          have hnxt : P1.nextAfterIn (P1.factsOf ls) id₀
              (P1.keyCreations (P1.factsOf ls) ev.key)
              = some b := beq_iff_eq.mp hnxt_b
          obtain ⟨pre, a₀, mid, e, post, hform, he2, hb_mem,
            hmid⟩ := nextAfterIn_some hnxt
          have he_e : e ∈ P1.keyCreations (P1.factsOf ls)
              ev.key := by
            rw [hform]
            simp
          have he_id₀ : (id₀, a₀)
              ∈ P1.keyCreations (P1.factsOf ls) ev.key := by
            rw [hform]
            simp
          have hEc : (e.1, ev.key, b)
              ∈ (P1.factsOf ls).creations := by
            have h1 := keyCreations_mem he_e
            rw [he2] at h1
            exact h1
          have hbeforeF : BeforeIn (id₀, ev.key, a₀)
              (e.1, ev.key, b) (P1.factsOf ls).creations := by
            have h1 := keyCreations_beforeIn
              (⟨pre, mid, post, hform⟩ : BeforeIn (id₀, a₀) e
                (P1.keyCreations (P1.factsOf ls) ev.key))
            rw [he2] at h1
            exact h1
          have hlt_id : id₀ < e.1 := by
            obtain ⟨-, -, -, -, -, -, -, hM7F, -, -, -⟩ :=
              hI_F.2.2.1
            exact pairwise_beforeIn hM7F hbeforeF
          by_cases hmem_e : (e.1, ev.key, b) ∈ f_r.creations
          · obtain ⟨vals_r, hM1r, hM2r, -, -, hM5r, hM6r, -,
              -, hM9r, hM10r⟩ := hI_r.2.2.1
            cases hM5r _ hmem_e with
            | inl hchain_e =>
              have hid₀mem : id₀ ∈ P1.chainIds ids_r ev.key := by
                obtain ⟨pre_w, post_w, hdecomp_w, -, -⟩ :=
                  walkChain_stop hw
                rw [hdecomp_w]
                exact List.mem_append.mpr
                  (Or.inr List.mem_cons_self)
              have hbefore_chain : BeforeIn e.1 id₀
                  (P1.chainIds ids_r ev.key) := by
                obtain ⟨pre₁, post₁, hsplit⟩ := mem_split'
                  hchain_e
                rw [hsplit] at hid₀mem
                cases List.mem_append.mp hid₀mem with
                | inl hin =>
                  obtain ⟨q₁, q₂, hq⟩ := mem_split' hin
                  have hb1 : BeforeIn id₀ e.1
                      (P1.chainIds ids_r ev.key) :=
                    ⟨q₁, q₂, post₁, by simp [hsplit, hq]⟩
                  have h2 : e.1 < id₀ :=
                    pairwise_beforeIn (hM6r ev.key) hb1
                  exact (Nat.not_lt.mpr
                    (Nat.le_of_lt hlt_id) h2).elim
                | inr hin =>
                  cases List.mem_cons.mp hin with
                  | inl heq =>
                    exact absurd heq (Nat.ne_of_lt hlt_id)
                  | inr hin2 =>
                    obtain ⟨q₁, q₂, hq⟩ := mem_split' hin2
                    exact ⟨pre₁, q₁, q₂, by simp [hsplit, hq]⟩
              have hinv : Model.creatorVisible s_r.status
                  ev.snap a (P1.creOf f_r e.1) = false :=
                walkChain_skipped_invisible (hM10r ev.key) hw
                  hbefore_chain
              have hcre_e : P1.creOf f_r e.1 = b :=
                creOf_eq_of_mem hM9r hmem_e
              rw [hcre_e] at hinv
              cases creatorVisible_false_cases hinv
                  (fun hh => hab hh.symm) with
              | inl hcom =>
                obtain ⟨cs, hst, hlt⟩ := hcom
                obtain ⟨-, -, -, hC2r, -, -, -, -, -, -,
                  -⟩ := hI_r.2.2.2.1
                have hcs : cs = P1.csnOf (P1.factsOf ls) b := by
                  have h1 : (b, cs)
                      ∈ (P1.factsOf ls).commits :=
                    commits_persist hI_r hreach_r hsuf_r
                      (mem_of_alookup (hC2r b cs (by exact hst)))
                  exact (csnOf_eq_of_alookup
                    (alookup_of_mem hkndC_F h1)).symm
                rw [hcs] at hlt
                rw [← hgoal_snap]
                exact hlt
              | inr hrest =>
                cases hrest with
                | inl hact =>
                  have hact' : isActive s_r b = true :=
                    isActive_iff.mpr (by exact hact)
                  have hge := csn_ge_succ_of_commit_origin
                    hI_r hreach_r hsuf_r hbF
                    (commits_notin_of_active hI_r hact')
                  rw [← hgoal_snap]
                  exact Nat.lt_of_le_of_lt hsnap_le
                    (Nat.lt_of_succ_le hge)
                | inr hab2 =>
                  exact absurd hb_mem
                    (aborted_not_committed hI_r hreach_r hsuf_r
                      (by exact hab2))
            | inr hrest =>
              cases hrest with
              | inl hst_ab =>
                exact absurd hb_mem
                  (aborted_not_committed hI_r hreach_r hsuf_r
                    hst_ab)
              | inr hthird =>
                obtain ⟨-, hnotin_commits⟩ := hthird
                have hnotin : (b, P1.csnOf (P1.factsOf ls) b)
                    ∉ f_r.commits :=
                  fun hmem => hnotin_commits
                    (mem_committedList.mpr ⟨_, hmem⟩)
                have hge := csn_ge_succ_of_commit_origin hI_r
                  hreach_r hsuf_r hbF hnotin
                rw [← hgoal_snap]
                exact Nat.lt_of_le_of_lt hsnap_le
                  (Nat.lt_of_succ_le hge)
          · cases commits_origin hI_r hreach_r hsuf_r hbF with
            | inr horig =>
              obtain ⟨ls₁', ls₂', s_x, ids_x, f_x, -, hpre_x,
                -, -, hcsn, -⟩ := horig
              rw [← hgoal_snap, hcsn]
              exact Nat.lt_of_le_of_lt hsnap_le
                (Nat.lt_of_le_of_lt
                  (commitSeq_mono_traceFrom hpre_x)
                  (Nat.lt_succ_self _))
            | inl hmem_b =>
              cases creations_origin hI_r hreach_r hsuf_r hEc
                with
              | inl hin => exact absurd hin hmem_e
              | inr horig =>
                obtain ⟨ls₁', ls₂', s_y, ids_y, f_y, hdecomp_y,
                  hpre_y, hI_y, hreach_y, -, -, -, -⟩ := horig
                obtain ⟨s_y', ids_y', f_y', s_yn, ids_yn, f_yn,
                  hpre_y', hns_y, hsf_y, hsuf_yn⟩ :=
                  traceFrom_split_step (hdecomp_y ▸ hsuf_r)
                have hidy : (s_y, ids_y, f_y)
                    = (s_y', ids_y', f_y') :=
                  Option.some.inj (hpre_y.symm.trans hpre_y')
                cases hidy
                have hact_y : statusOf s_y b = .active :=
                  isActive_iff.mp
                    (isActive_of_applyWrite_step hns_y)
                obtain ⟨hkndC_r, -, -, -, hC3r, -, -, -, -,
                  -, hC10r⟩ := hI_r.2.2.2.1
                have hlk : alookup f_r.commits b
                    = some (P1.csnOf (P1.factsOf ls) b) :=
                  alookup_of_mem hkndC_r hmem_b
                cases hC3r b _ hlk with
                | inl hcom =>
                  exact absurd hact_y
                    (statusOf_committed_ne_active hI_r hreach_r
                      hpre_y hcom)
                | inr hnotin =>
                  have hst_unk : statusOf s_r b
                      = .unknown := by
                    have hlk2 : alookup s_r.status b
                        = none :=
                      alookup_eq_none_of_forall_ne
                        (fun p hp hh =>
                          hnotin (hh ▸ mem_akeys_of_mem hp))
                    show (alookup s_r.status b).getD
                        TxStatus.unknown = TxStatus.unknown
                    simp [hlk2]
                  have hburned_b : b ∈ s_r.burned :=
                    hC10r b _ hlk
                  exact absurd hact_y
                    (statusOf_unknown_ne_active hI_r hreach_r
                      hpre_y hst_unk hburned_b)
        | inr hdel_arm =>
          -- (A2) the deleter arm (S0.4 gate: anchorVisible)
          have hvis : ev.anchorVisible = true := by
            have h' := hdel_arm
            simp only [Bool.and_eq_true] at h'
            exact h'.1.1
          have hne0_b : (P1.delOf (P1.factsOf ls) id₀ != 0)
              = true := by
            have h' := hdel_arm
            simp only [Bool.and_eq_true] at h'
            exact h'.1.2
          have hdel_b : (P1.delOf (P1.factsOf ls) id₀ == b)
              = true := by
            have h' := hdel_arm
            simp only [Bool.and_eq_true] at h'
            exact h'.2
          have hdelF : P1.delOf (P1.factsOf ls) id₀ = b :=
            beq_iff_eq.mp hdel_b
          have hne0 : P1.delOf (P1.factsOf ls) id₀ ≠ 0 := by
            intro hh
            rw [hh] at hne0_b
            simp at hne0_b
          have hmarks_F : (id₀, b) ∈ (P1.factsOf ls).marks := by
            have hlkF : alookup (P1.factsOf ls).marks id₀
                = some b := by
              cases h2 : alookup (P1.factsOf ls).marks id₀ with
              | none =>
                have h3 : P1.delOf (P1.factsOf ls) id₀
                    = 0 := by
                  show (alookup (P1.factsOf ls).marks
                    id₀).getD 0 = 0
                  simp [h2]
                exact absurd (hdelF.symm.trans h3) hb0
              | some d =>
                have h3 : P1.delOf (P1.factsOf ls) id₀
                    = d := by
                  show (alookup (P1.factsOf ls).marks
                    id₀).getD 0 = d
                  simp [h2]
                have h4 : b = d := hdelF.symm.trans h3
                rw [h4]
            exact mem_of_alookup hlkF
          cases marks_origin hI_r hreach_r hsuf_r hmarks_F with
          | inl hmarks_r =>
            have hdel_r : P1.delOf f_r id₀ = b := by
              obtain ⟨-, -, hkndM_r, -, -, -, -, -, -, -,
                -⟩ := hI_r.2.2.2.1
              have hlk : alookup f_r.marks id₀ = some b :=
                alookup_of_mem hkndM_r hmarks_r
              show (alookup f_r.marks id₀).getD 0 = b
              simp [hlk]
            have hw_true : P1.walkChain s_r.status ev.snap a
                f_r (P1.chainIds ids_r ev.key)
                = some (id₀, true) := by
              rw [hvis] at hvis_eq
              rw [← hvis_eq] at hw
              exact hw
            have hda := walkChain_visible_deleter hw_true
              (by rw [hdel_r]; exact hb0)
            rw [hdel_r] at hda
            cases deleterApplies_false_cases hda with
            | inl hcom =>
              obtain ⟨cs, hst, hlt⟩ := hcom
              obtain ⟨-, -, -, hC2r, -, -, -, -, -, -,
                -⟩ := hI_r.2.2.2.1
              have hcs : cs = P1.csnOf (P1.factsOf ls) b := by
                have h1 : (b, cs) ∈ (P1.factsOf ls).commits :=
                  commits_persist hI_r hreach_r hsuf_r
                    (mem_of_alookup (hC2r b cs (by exact hst)))
                exact (csnOf_eq_of_alookup
                  (alookup_of_mem hkndC_F h1)).symm
              rw [hcs] at hlt
              rw [← hgoal_snap]
              exact hlt
            | inr hrest =>
              cases hrest with
              | inl hact =>
                have hact' : isActive s_r b = true :=
                  isActive_iff.mpr (by exact hact)
                have hge := csn_ge_succ_of_commit_origin hI_r
                  hreach_r hsuf_r hbF
                  (commits_notin_of_active hI_r hact')
                rw [← hgoal_snap]
                exact Nat.lt_of_le_of_lt hsnap_le
                  (Nat.lt_of_succ_le hge)
              | inr hab2 =>
                exact absurd hb_v
                  (aborted_not_committed hI_r hreach_r hsuf_r
                    (by exact hab2))
          | inr horig_d =>
            obtain ⟨ls₁d, ls₂d, s_d, ids_d, f_d, k_d, restIds,
              hdecomp_d, hpre_d, hI_d, hreach_d, -, -,
              -⟩ := horig_d
            obtain ⟨s_d', ids_d', f_d', s_dn, ids_dn, f_dn,
              hpre_d', hns_d, hsf_d, hsuf_dn⟩ :=
              traceFrom_split_step (hdecomp_d ▸ hsuf_r)
            have hidd : (s_d, ids_d, f_d)
                = (s_d', ids_d', f_d') :=
              Option.some.inj (hpre_d.symm.trans hpre_d')
            cases hidd
            have hact_d : isActive s_d b = true :=
              isActive_of_applyWrite_step hns_d
            cases commits_origin hI_r hreach_r hsuf_r hbF with
            | inr horig_c =>
              obtain ⟨ls₁', ls₂', s_x, ids_x, f_x, -, hpre_x,
                -, -, hcsn, -⟩ := horig_c
              rw [← hgoal_snap, hcsn]
              exact Nat.lt_of_le_of_lt hsnap_le
                (Nat.lt_of_le_of_lt
                  (commitSeq_mono_traceFrom hpre_x)
                  (Nat.lt_succ_self _))
            | inl hmem_b =>
              obtain ⟨hkndC_r, -, -, -, hC3r, -, -, -, -,
                -, hC10r⟩ := hI_r.2.2.2.1
              have hlk : alookup f_r.commits b
                  = some (P1.csnOf (P1.factsOf ls) b) :=
                alookup_of_mem hkndC_r hmem_b
              cases hC3r b _ hlk with
              | inl hcom =>
                exact absurd (isActive_iff.mp hact_d)
                  (statusOf_committed_ne_active hI_r hreach_r
                    hpre_d hcom)
              | inr hnotin =>
                have hst_unk : statusOf s_r b
                    = .unknown := by
                  have hlk2 : alookup s_r.status b
                      = none :=
                    alookup_eq_none_of_forall_ne
                      (fun p hp hh =>
                        hnotin (hh ▸ mem_akeys_of_mem hp))
                  show (alookup s_r.status b).getD
                      TxStatus.unknown = TxStatus.unknown
                  simp [hlk2]
                have hburned_b : b ∈ s_r.burned :=
                  hC10r b _ hlk
                exact absurd (isActive_iff.mp hact_d)
                  (statusOf_unknown_ne_active hI_r hreach_r
                    hpre_d hst_unk hburned_b)
