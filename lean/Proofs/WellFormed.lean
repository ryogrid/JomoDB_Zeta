/-
  WellFormed — state well-formedness and its preservation
  (PROOF-PLAN.md §6.1.1, TODO-PROOF.md S2.1).

  §6.1.1 asks for the state well-formedness predicate behind
  design `01` §9's invariants 1–2 and 4 — chain order by
  creation; creator/deleter written once; at most one active
  creator/deleter at a chain head while its lock is held —
  and a proof that every step preserves it. This module
  defines the predicate, proves `WellFormed initialState`,
  preservation under every label, and the reachability
  corollary (every `Execution` ends in a well-formed state).

  ## What the predicate contains, per invariant

  - **Representation sanity** (the precondition for reasoning
    about the association-list state at all): every
    association list (`content`, `status`, `infos`, `locks`,
    `waiting`) has distinct keys; `registry` and `tickets`
    are duplicate-free; every staged overlay has distinct
    keys; no key maps to an empty chain (`setChain`'s normal
    form); and the registry names exactly the active
    transactions.
  - **Invariant 1 (chain order by creation).** In this model
    a version enters a chain only as the new head of an
    `applyWrite`, and leaves (or has its deleter mark
    cleared) only through `eraseTxEffects`' filter — neither
    operation ever reorders a chain, so creation order *is*
    the chain order by construction. The state-predicate
    content is the normal form above (unique keys, no empty
    chains); the order itself is a frame property of the two
    content-changing steps, visible in their definitions and
    used as such by S2.2's lock lemmas.
  - **Invariant 2 (creator/deleter written once).** A
    version's creator is fixed at creation and the only
    in-place change any step makes to an existing version is
    the deleter's `0 → T` transition (and abort's clearing
    of the aborting transaction's own marks). The
    state-predicate shadow proved here: no version in any
    chain has an *aborted* creator, and no version's delete
    mark names an aborted transaction — abort's atomic
    erasure is exactly what makes "written once" readable
    from the state — and every creator is nonzero (only a
    begun transaction creates; `0` is the sentinel).
  - **Invariant 4 (single active creator/deleter at a
    locked head) is included**, carried in two steps. The
    inductive facts are the lock-holding components: an
    active creator (resp. nonzero deleter) of any version
    holds that key's lock — it created (resp. marked) the
    version under the lock, and locks are released only at
    the terminal step, when it stops being active.
    Invariant 4 itself is then a component too, derived
    from the lock-holding facts at every step
    (`lockedHeadActive_of_holds`). Invariant 4 was *false*
    for the model as first formalised — `begin`'s freshness
    test was state-local and `dropOutcome` erases exactly
    that evidence, so a dropped ID could begin a second
    episode while its first episode's versions were still
    in the chains (the implementation's allocator is
    monotone, so this was a formalisation gap, not an
    implementation discrepancy). Per Ryo's decision
    (2026-12-05) the model now carries a burned-ID
    component (`State.burned`); the old counterexample is
    pinned at the end of this module as a *non-execution*
    (`lockedHeadActive_counterexample_historical`).
  - **Burned coherence.** Every transaction ID mentioned
    anywhere in the state (chain creators and nonzero
    deleters, `status`, `infos`, lock holders, `waiting`,
    the registry, the round-start aborted set, deferral
    IDs) is in the burned set. This is what makes
    `begin`'s `T ∉ burned` test usable in the preservation
    proof: a freshly begun ID names no version, holds no
    lock, and appears nowhere. (Op tickets — `tickets`,
    and the second component of `deferrals` — are
    operation numbers, not transaction IDs, and are
    deliberately not part of this component.)
-/

import Proofs.Model

namespace Model

/-! ### Association-list lemmas

The generic facts about `alookup`/`aset`/`aremove`/`akeys`
that every preservation case below is built from. None of
the lookup lemmas needs key-distinctness; the entry-membership
characterisation of `aset` does (it is the only place a
replaced value could otherwise shadow a duplicate). -/

theorem alookup_aset_self {α β : Type} [DecidableEq α]
    (l : List (α × β)) (k : α) (v : β) :
    alookup (aset l k v) k = some v := by
  induction l with
  | nil => simp [aset, alookup]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : a = k
    · subst h; simp [aset, alookup]
    · simp [aset, alookup, h, ih]

theorem alookup_aset_of_ne {α β : Type} [DecidableEq α]
    (l : List (α × β)) {k x : α} (v : β) (h : x ≠ k) :
    alookup (aset l k v) x = alookup l x := by
  induction l with
  | nil =>
    have hkx : k ≠ x := fun hh => h hh.symm
    simp [aset, alookup, hkx]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    by_cases hak : a = k
    · subst hak
      have hax : a ≠ x := fun hh => h hh.symm
      simp [aset, alookup, hax]
    · by_cases hax : a = x
      · subst hax; simp [aset, alookup, hak]
      · simp [aset, alookup, hak, hax, ih]

theorem alookup_aremove_self {α β : Type} [DecidableEq α]
    (l : List (α × β)) (k : α) :
    alookup (aremove l k) k = none := by
  induction l with
  | nil => simp [aremove, alookup]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : a = k
    · subst h; simp [aremove, ih]
    · simp [aremove, alookup, h, ih]

theorem alookup_aremove_of_ne {α β : Type} [DecidableEq α]
    (l : List (α × β)) {k x : α} (h : x ≠ k) :
    alookup (aremove l k) x = alookup l x := by
  induction l with
  | nil => simp [aremove, alookup]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    by_cases hak : a = k
    · subst hak
      have hax : a ≠ x := fun hh => h hh.symm
      simp [aremove, alookup, hax, ih]
    · by_cases hax : a = x
      · subst hax; simp [aremove, alookup, hak]
      · simp [aremove, alookup, hak, hax, ih]

theorem mem_of_alookup {α β : Type} [DecidableEq α]
    {l : List (α × β)} {k : α} {v : β} :
    alookup l k = some v → (k, v) ∈ l := by
  induction l with
  | nil => simp [alookup]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    intro h
    by_cases hak : a = k
    · subst hak
      have hvb : b = v := by simpa [alookup] using h
      subst hvb; exact List.mem_cons_self
    · have h' : alookup t k = some v := by simpa [alookup, hak] using h
      exact List.mem_cons_of_mem _ (ih h')

theorem akeys_aset_of_mem {α β : Type} [DecidableEq α]
    {l : List (α × β)} {k : α} (v : β) (h : k ∈ akeys l) :
    akeys (aset l k v) = akeys l := by
  induction l with
  | nil => simp [akeys] at h
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    by_cases hak : a = k
    · subst hak; simp [aset, akeys]
    · have ht : k ∈ akeys t := by
        have h' := h
        simp only [akeys, List.mem_cons] at h'
        exact h'.resolve_left (fun hh => hak hh.symm)
      simp [aset, akeys, hak, ih ht]

theorem akeys_aset_of_not_mem {α β : Type} [DecidableEq α]
    {l : List (α × β)} {k : α} (v : β) (h : k ∉ akeys l) :
    akeys (aset l k v) = akeys l ++ [k] := by
  induction l with
  | nil => simp [aset, akeys]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    have hak : a ≠ k := by
      intro hh
      apply h
      simp only [akeys, List.mem_cons]
      exact Or.inl hh.symm
    have ht : k ∉ akeys t := by
      intro hh
      apply h
      simp only [akeys, List.mem_cons]
      exact Or.inr hh
    simp [aset, akeys, hak, ih ht, List.cons_append]

theorem mem_akeys_aset {α β : Type} [DecidableEq α]
    {l : List (α × β)} {k x : α} (v : β) :
    x ∈ akeys (aset l k v) ↔ x ∈ akeys l ∨ x = k := by
  by_cases hm : k ∈ akeys l
  · rw [akeys_aset_of_mem v hm]
    constructor
    · intro h; exact Or.inl h
    · intro h; exact h.elim id (fun hh => hh ▸ hm)
  · rw [akeys_aset_of_not_mem v hm]
    simp [List.mem_append, List.mem_singleton]

theorem nodup_append_singleton {α : Type} {l : List α} {k : α} :
    l.Nodup → k ∉ l → (l ++ [k]).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    intro hnd hk
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons, not_or] at hk
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hnd.2 hk.2⟩
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hnd.1, fun hh => hk.1 hh.symm⟩

theorem nodup_akeys_aset {α β : Type} [DecidableEq α]
    {l : List (α × β)} {k : α} (v : β) :
    (akeys l).Nodup → (akeys (aset l k v)).Nodup := by
  intro h
  by_cases hm : k ∈ akeys l
  · rwa [akeys_aset_of_mem v hm]
  · rw [akeys_aset_of_not_mem v hm]
    exact nodup_append_singleton h hm

theorem akeys_aremove_sublist {α β : Type} [DecidableEq α]
    (l : List (α × β)) (k : α) :
    (akeys (aremove l k)).Sublist (akeys l) := by
  induction l with
  | nil => simp [aremove, akeys]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : a = k
    · subst h
      simp only [aremove, if_true]
      exact ih.cons _
    · simp only [aremove, h, if_false, akeys]
      exact ih.cons_cons _

theorem nodup_akeys_aremove {α β : Type} [DecidableEq α]
    {l : List (α × β)} (k : α) :
    (akeys l).Nodup → (akeys (aremove l k)).Nodup :=
  fun h => (akeys_aremove_sublist l k).nodup h

theorem mem_akeys_aremove {α β : Type} [DecidableEq α]
    {l : List (α × β)} {k x : α} :
    x ∈ akeys (aremove l k) ↔ x ∈ akeys l ∧ x ≠ k := by
  induction l with
  | nil => simp [aremove, akeys]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    by_cases hak : a = k
    · subst hak
      simp only [aremove, if_true, akeys, List.mem_cons]
      constructor
      · intro h
        have := ih.mp h
        exact ⟨Or.inr this.1, this.2⟩
      · intro h
        exact ih.mpr ⟨h.1.resolve_left (fun hh => h.2 hh), h.2⟩
    · simp only [aremove, hak, if_false, akeys, List.mem_cons]
      constructor
      · intro h
        rcases h with rfl | h
        · exact ⟨Or.inl rfl, hak⟩
        · have := ih.mp h
          exact ⟨Or.inr this.1, this.2⟩
      · intro h
        rcases h.1 with rfl | h'
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr ⟨h', h.2⟩)

theorem mem_akeys_of_mem {α β : Type} {l : List (α × β)}
    {a : α} {b : β} :
    (a, b) ∈ l → a ∈ akeys l := by
  intro h
  induction h with
  | head _ => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih

theorem mem_aset {α β : Type} [DecidableEq α]
    {l : List (α × β)} (hnd : (akeys l).Nodup) {a k : α} {b v : β} :
    (a, b) ∈ aset l k v ↔ (a = k ∧ b = v) ∨ ((a, b) ∈ l ∧ a ≠ k) := by
  induction l with
  | nil => simp [aset]
  | cons p t ih =>
    obtain ⟨x, y⟩ := p
    have hndt : (akeys t).Nodup := by
      have := hnd
      simp only [akeys, List.nodup_cons] at this
      exact this.2
    have hxnot : x ∉ akeys t := by
      have := hnd
      simp only [akeys, List.nodup_cons] at this
      exact this.1
    by_cases hxk : x = k
    · subst hxk
      simp only [aset, if_true, List.mem_cons]
      constructor
      · intro h
        rcases h with h | h
        · exact Or.inl ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
        · right
          refine ⟨Or.inr h, ?_⟩
          intro hak
          apply hxnot
          rw [← hak]
          exact mem_akeys_of_mem h
      · intro h
        rcases h with ⟨rfl, rfl⟩ | ⟨h, hak'⟩
        · exact Or.inl rfl
        · rcases h with h | h
          · exact (hak' (Prod.mk.inj h).1).elim
          · exact Or.inr h
    · simp only [aset, hxk, if_false, List.mem_cons]
      constructor
      · intro h
        rcases h with h | h
        · right
          exact ⟨Or.inl h, by
            have := (Prod.mk.inj h).1
            rw [this]; exact fun hh => hxk hh⟩
        · have := (ih hndt).mp h
          rcases this with ⟨rfl, rfl⟩ | ⟨h', hak⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨Or.inr h', hak⟩
      · intro h
        rcases h with ⟨rfl, rfl⟩ | ⟨h, hak⟩
        · right
          exact (ih hndt).mpr (Or.inl ⟨rfl, rfl⟩)
        · rcases h with h | h'
          · exact Or.inl h
          · exact Or.inr ((ih hndt).mpr (Or.inr ⟨h', hak⟩))

theorem mem_aremove {α β : Type} [DecidableEq α]
    {l : List (α × β)} {k a : α} {b : β} :
    (a, b) ∈ aremove l k ↔ (a, b) ∈ l ∧ a ≠ k := by
  induction l with
  | nil => simp [aremove]
  | cons p t ih =>
    obtain ⟨x, y⟩ := p
    by_cases hxk : x = k
    · subst hxk
      simp only [aremove, if_true, List.mem_cons]
      constructor
      · intro h
        have := ih.mp h
        exact ⟨Or.inr this.1, this.2⟩
      · intro h
        apply ih.mpr
        exact ⟨h.1.resolve_left (fun hh => h.2 (Prod.mk.inj hh).1), h.2⟩
    · simp only [aremove, hxk, if_false, List.mem_cons]
      constructor
      · intro h
        rcases h with h | h
        · exact ⟨Or.inl h, fun hh => hxk ((Prod.mk.inj h).1.symm.trans hh)⟩
        · have := ih.mp h
          exact ⟨Or.inr this.1, this.2⟩
      · intro h
        rcases h.1 with h | h'
        · exact Or.inl h
        · exact Or.inr (ih.mpr ⟨h', h.2⟩)

theorem akeys_filter_sublist {α β : Type} {l : List (α × β)}
    (p : α × β → Bool) :
    (akeys (l.filter p)).Sublist (akeys l) := by
  induction l with
  | nil => simp
  | cons e t ih =>
    by_cases h : p e
    · simp only [List.filter, h, if_true, akeys]
      exact ih.cons_cons _
    · simp only [List.filter, h, if_false, akeys]
      exact ih.cons _

theorem nodup_akeys_filter {α β : Type} {l : List (α × β)}
    (p : α × β → Bool) :
    (akeys l).Nodup → (akeys (l.filter p)).Nodup :=
  fun h => (akeys_filter_sublist p).nodup h

theorem alookup_of_mem {α β : Type} [DecidableEq α]
    {l : List (α × β)} (hnd : (akeys l).Nodup) {k : α} {ch : β} :
    (k, ch) ∈ l → alookup l k = some ch := by
  induction l with
  | nil => simp
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    intro h
    have hnd' : a ∉ akeys t ∧ (akeys t).Nodup := by
      have h2 := hnd
      simp only [akeys, List.nodup_cons] at h2
      exact h2
    have hmem : (k, ch) = (a, b) ∨ (k, ch) ∈ t := List.mem_cons.mp h
    by_cases hak : a = k
    · subst hak
      rcases hmem with h | h
      · have hch : ch = b := (Prod.mk.inj h).2
        subst hch; simp [alookup]
      · exact absurd (mem_akeys_of_mem h) hnd'.1
    · have h' : (k, ch) ∈ t := by
        rcases hmem with h | h
        · exact absurd (Prod.mk.inj h).1 (fun hh => hak hh.symm)
        · exact h
      simp [alookup, hak, ih hnd'.2 h']

/-! ### Accessor lemmas

How `statusOf` / `infoOf` / `chainOf` read through the
model's update operations. The `statusOf` facts are the
workhorse: the semantic well-formedness components are all
statements about `statusOf` over the chains, and every step
changes `status` in at most one controlled way. -/

theorem isActive_iff {s : State} {T : TxId} :
    isActive s T = true ↔ statusOf s T = .active := by
  cases h : statusOf s T <;> simp [isActive, h]

theorem statusOf_setStatus (s : State) (T : TxId) (st : TxStatus)
    (x : TxId) :
    statusOf (setStatus s T st) x =
      if x = T then st else statusOf s x := by
  show (alookup (aset s.status T st) x).getD .unknown = _
  by_cases h : x = T
  · subst h; rw [alookup_aset_self]; simp
  · rw [alookup_aset_of_ne _ _ h]; simp [h, statusOf]

theorem statusOf_clearStatus (s : State) (T x : TxId) :
    statusOf (clearStatus s T) x =
      if x = T then .unknown else statusOf s x := by
  show (alookup (aremove s.status T) x).getD .unknown = _
  by_cases h : x = T
  · subst h; rw [alookup_aremove_self]; simp
  · rw [alookup_aremove_of_ne _ h]; simp [h, statusOf]

theorem statusOf_terminate (s : State) (T : TxId) (st : TxStatus)
    (x : TxId) :
    statusOf (terminate s T st) x =
      if x = T then st else statusOf s x := by
  show (alookup (aset s.status T st) x).getD .unknown = _
  by_cases h : x = T
  · subst h; rw [alookup_aset_self]; simp
  · rw [alookup_aset_of_ne _ _ h]; simp [h, statusOf]

theorem statusOf_eraseTxEffects (s : State) (T x : TxId) :
    statusOf (eraseTxEffects s T) x = statusOf s x := rfl

theorem statusOf_setChain (s : State) (k : Key) (ch : List Version)
    (x : TxId) :
    statusOf (setChain s k ch) x = statusOf s x := by
  cases ch with
  | nil => rfl
  | cons v t => rfl

theorem statusOf_updateInfo (s : State) (T : TxId)
    (f : TxInfo → TxInfo) (x : TxId) :
    statusOf (updateInfo s T f) x = statusOf s x := rfl

theorem statusOf_grantLock (s : State) (T : TxId) (k : Key)
    (fresh : Bool) (x : TxId) :
    statusOf (grantLock s T k fresh) x = statusOf s x := by
  cases fresh <;> rfl

theorem infoOf_setInfo (s : State) (T : TxId) (info : TxInfo)
    (x : TxId) :
    infoOf (setInfo s T info) x =
      if x = T then info else infoOf s x := by
  show (alookup (aset s.infos T info) x).getD _ = _
  by_cases h : x = T
  · subst h; rw [alookup_aset_self]; simp
  · rw [alookup_aset_of_ne _ _ h]; simp [h, infoOf]

theorem infoOf_updateInfo (s : State) (T : TxId)
    (f : TxInfo → TxInfo) (x : TxId) :
    infoOf (updateInfo s T f) x =
      if x = T then f (infoOf s T) else infoOf s x := by
  have h := infoOf_setInfo s T (f (infoOf s T)) x
  simpa [updateInfo] using h

theorem chainOf_setChain (s : State) (k : Key) (ch : List Version) :
    chainOf (setChain s k ch) k = ch := by
  cases ch with
  | nil => simp [setChain, chainOf, alookup_aremove_self]
  | cons v t => simp [setChain, chainOf, alookup_aset_self]

theorem chainOf_setChain_of_ne (s : State) {k k' : Key}
    (ch : List Version) (h : k' ≠ k) :
    chainOf (setChain s k ch) k' = chainOf s k' := by
  cases ch with
  | nil => simp [setChain, chainOf, alookup_aremove_of_ne _ h]
  | cons v t => simp [setChain, chainOf, alookup_aset_of_ne _ _ h]

theorem mem_of_chainOf_ne {s : State} {k : Key}
    (h : chainOf s k ≠ []) :
    (k, chainOf s k) ∈ s.content := by
  cases ha : alookup s.content k with
  | none =>
    have hch : chainOf s k = [] := by simp [chainOf, ha]
    exact (h hch).elim
  | some ch =>
    have hch : chainOf s k = ch := by simp [chainOf, ha]
    rw [hch]
    exact mem_of_alookup ha

theorem statusOf_setInfo (s : State) (T : TxId) (info : TxInfo)
    (x : TxId) :
    statusOf (setInfo s T info) x = statusOf s x := rfl

theorem infoOf_staged_nodup {s : State} (hWF : ∀ e ∈ s.infos,
    (akeys e.2.staged).Nodup) (T : TxId) :
    (akeys (infoOf s T).staged).Nodup := by
  cases h : alookup s.infos T with
  | none => simpa [infoOf, h, akeys] using (List.nodup_nil (α := Key))
  | some i =>
    have hmem : (T, i) ∈ s.infos := mem_of_alookup h
    have h2 := hWF (T, i) hmem
    simpa [infoOf, h] using h2

/-! ### Burned coherence and the lock-holding facts

The state components behind the S2.1 amendment: the
burned set's coherence (every mentioned ID has been
begun), and the two lock-holding facts from which design
invariant 4 is derived. -/

/-- Membership in `akeys` comes from an entry. -/
theorem exists_of_mem_akeys {α β : Type} {l : List (α × β)}
    {x : α} : x ∈ akeys l → ∃ b, (x, b) ∈ l := by
  induction l with
  | nil => intro h; simp [akeys] at h
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    intro h
    simp only [akeys, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨b, List.mem_cons_self⟩
    · obtain ⟨b', hb'⟩ := ih h
      exact ⟨b', List.mem_cons_of_mem _ hb'⟩

/-- Filtering a lock table by "holder ≠ `T`" keeps the
entry of a key whose holder is not `T` (the fact
`terminate`'s lock release needs). -/
theorem alookup_filter_holder_ne {l : List (Key × TxId)}
    {k : Key} {T c : TxId} (hc : c ≠ T) :
    alookup l k = some c →
    alookup (l.filter (fun p => p.2 != T)) k = some c := by
  induction l with
  | nil => intro h; simp [alookup] at h
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    intro h
    by_cases hak : a = k
    · subst hak
      have hbc : b = c := by
        simpa [alookup] using h
      subst hbc
      have hbt : (b != T) = true := by
        rw [bne_iff_ne]; exact hc
      simp [List.filter, hbt, alookup]
    · have h' : alookup t k = some c := by
        simpa [alookup, hak] using h
      by_cases hbt : (b != T) = true
      · simp [List.filter, hbt, alookup, hak, ih h']
      · have hbf : (b != T) = false := by
          cases hb : (b != T) with
          | true => exact absurd hb hbt
          | false => rfl
        simp [List.filter, hbf, ih h']

/-- `grantLock` sets `k`'s holder to `T` and leaves every
other key's holder alone (a fresh grant's counter bump is
in `infos`, which `lockHolder` does not read). -/
theorem lockHolder_grantLock (s : State) (T : TxId) (k k' : Key)
    (fresh : Bool) :
    lockHolder (grantLock s T k fresh) k' =
      if k' = k then some T else lockHolder s k' := by
  have h1 : lockHolder (grantLock s T k fresh) k' =
      alookup (aset s.locks k T) k' := by
    cases fresh with
    | false => rfl
    | true => rfl
  rw [h1]
  by_cases h : k' = k
  · subst h; rw [if_pos rfl, alookup_aset_self]
  · rw [if_neg h]
    exact alookup_aset_of_ne _ _ h

/-- **Burned coherence.** Every transaction ID mentioned
anywhere in the state has been begun: it sits in the
burned set. (Op tickets — `tickets` and the second
component of `deferrals` — are operation numbers, not
transaction IDs, and are not mentioned here.) -/
def BurnedCoherent (s : State) : Prop :=
  (∀ e ∈ s.content, ∀ v ∈ e.2, v.creator ∈ s.burned ∧
    (v.deleter ≠ 0 → v.deleter ∈ s.burned)) ∧
  (∀ e ∈ s.status, e.1 ∈ s.burned) ∧
  (∀ e ∈ s.infos, e.1 ∈ s.burned) ∧
  (∀ e ∈ s.locks, e.2 ∈ s.burned) ∧
  (∀ e ∈ s.waiting, e.1 ∈ s.burned) ∧
  (∀ T ∈ s.registry, T ∈ s.burned) ∧
  (∀ T ∈ s.roundAborted, T ∈ s.burned) ∧
  (∀ e ∈ s.deferrals, e.1 ∈ s.burned)

theorem BurnedCoherent.content {s : State} (h : BurnedCoherent s) :
    ∀ e ∈ s.content, ∀ v ∈ e.2, v.creator ∈ s.burned ∧
      (v.deleter ≠ 0 → v.deleter ∈ s.burned) := h.1

theorem BurnedCoherent.status {s : State} (h : BurnedCoherent s) :
    ∀ e ∈ s.status, e.1 ∈ s.burned := h.2.1

theorem BurnedCoherent.infos {s : State} (h : BurnedCoherent s) :
    ∀ e ∈ s.infos, e.1 ∈ s.burned := h.2.2.1

theorem BurnedCoherent.locks {s : State} (h : BurnedCoherent s) :
    ∀ e ∈ s.locks, e.2 ∈ s.burned := h.2.2.2.1

theorem BurnedCoherent.waiting {s : State} (h : BurnedCoherent s) :
    ∀ e ∈ s.waiting, e.1 ∈ s.burned := h.2.2.2.2.1

theorem BurnedCoherent.registry {s : State} (h : BurnedCoherent s) :
    ∀ T ∈ s.registry, T ∈ s.burned := h.2.2.2.2.2.1

theorem BurnedCoherent.roundAborted {s : State}
    (h : BurnedCoherent s) :
    ∀ T ∈ s.roundAborted, T ∈ s.burned := h.2.2.2.2.2.2.1

theorem BurnedCoherent.deferrals {s : State} (h : BurnedCoherent s) :
    ∀ e ∈ s.deferrals, e.1 ∈ s.burned := h.2.2.2.2.2.2.2

/-- Design invariant 4, verbatim: at a locked head, an
active head creator — or an active nonzero head deleter
— is the lock holder. -/
def LockedHeadActive (s : State) : Prop :=
  ∀ (k : Key) (h : TxId), lockHolder s k = some h →
    ∀ v, (chainOf s k).head? = some v →
      (isActive s v.creator = true → v.creator = h) ∧
      (v.deleter ≠ 0 → isActive s v.deleter = true → v.deleter = h)

/-- Invariant 4 follows from the two lock-holding facts:
an active head creator (or nonzero deleter) holds the
key's lock, and a lock has one holder. -/
theorem lockedHeadActive_of_holds {s : State}
    (hC : ∀ e ∈ s.content, ∀ v ∈ e.2,
      isActive s v.creator = true → lockHolder s e.1 = some v.creator)
    (hD : ∀ e ∈ s.content, ∀ v ∈ e.2, v.deleter ≠ 0 →
      isActive s v.deleter = true → lockHolder s e.1 = some v.deleter) :
    LockedHeadActive s := by
  intro k h hlock v hhead
  have hch : chainOf s k ≠ [] := by
    cases hcv : chainOf s k with
    | nil => rw [hcv] at hhead; simp at hhead
    | cons v' vs => exact List.cons_ne_nil _ _
  have hentry : (k, chainOf s k) ∈ s.content := mem_of_chainOf_ne hch
  have hv : v ∈ chainOf s k := by
    cases hcv : chainOf s k with
    | nil => rw [hcv] at hhead; simp at hhead
    | cons v' vs =>
      rw [hcv] at hhead
      have hvv : v' = v := Option.some.inj (by simpa using hhead)
      subst hvv
      exact List.mem_cons_self
  constructor
  · intro hact
    have h1 := hC _ hentry v hv hact
    rw [hlock] at h1
    exact (Option.some.inj h1).symm
  · intro hd0 hact
    have h1 := hD _ hentry v hv hd0 hact
    rw [hlock] at h1
    exact (Option.some.inj h1).symm

/-! ### The well-formedness predicate (plan §6.1.1)

The components are grouped as in the module header:
representation sanity first, then the state shadows of
design invariants 1–2, then registry coherence, then —
with the S2.1 amendment — burned coherence, the two
lock-holding facts, and invariant 4 itself. -/

structure WellFormed (s : State) : Prop where
  /-- `content` is a function-like association list. -/
  contentNodup : (akeys s.content).Nodup
  /-- `status` is a function-like association list. -/
  statusNodup : (akeys s.status).Nodup
  /-- `infos` is a function-like association list. -/
  infosNodup : (akeys s.infos).Nodup
  /-- `locks` is a function-like association list. -/
  locksNodup : (akeys s.locks).Nodup
  /-- `waiting` is a function-like association list. -/
  waitingNodup : (akeys s.waiting).Nodup
  /-- The registry names each active transaction once. -/
  registryNodup : s.registry.Nodup
  /-- Op tickets are issued at most once each. -/
  ticketsNodup : s.tickets.Nodup
  /-- Every staged overlay is a function-like association
  list. -/
  stagedNodup : ∀ e ∈ s.infos, (akeys e.2.staged).Nodup
  /-- No key maps to an empty chain (`setChain`'s normal
  form; invariant 1's state content). -/
  chainsNonempty : ∀ e ∈ s.content, e.2 ≠ []
  /-- Every version's creator is a real (nonzero)
  transaction. -/
  creatorNonzero : ∀ e ∈ s.content, ∀ v ∈ e.2, v.creator ≠ 0
  /-- No version in any chain has an aborted creator
  (invariant 2's state shadow: abort erases atomically). -/
  creatorNotAborted :
    ∀ e ∈ s.content, ∀ v ∈ e.2, statusOf s v.creator ≠ .aborted
  /-- No version's delete mark names an aborted
  transaction (invariant 2's state shadow, deleter arm). -/
  deleterNotAborted :
    ∀ e ∈ s.content, ∀ v ∈ e.2,
      v.deleter = 0 ∨ statusOf s v.deleter ≠ .aborted
  /-- The sentinel `0` is never active (so an active
  transaction is always nonzero). -/
  zeroNotActive : statusOf s 0 ≠ .active
  /-- The registry names exactly the active transactions. -/
  registryActive : ∀ T, T ∈ s.registry ↔ isActive s T = true
  /-- Burned coherence: every ID mentioned in the state
  has been begun (the S2.1 amendment's component). -/
  burnedCoherence : BurnedCoherent s
  /-- An active creator of any version holds that key's
  lock (it created the version under the lock, and locks
  are released only at the terminal step, together with
  the creator's active status). -/
  creatorHoldsLock : ∀ e ∈ s.content, ∀ v ∈ e.2,
    isActive s v.creator = true → lockHolder s e.1 = some v.creator
  /-- An active nonzero deleter of any version holds that
  key's lock (the same argument, for the delete mark). -/
  deleterHoldsLock : ∀ e ∈ s.content, ∀ v ∈ e.2,
    v.deleter ≠ 0 →
    isActive s v.deleter = true → lockHolder s e.1 = some v.deleter
  /-- Design invariant 4: at a locked head, an active head
  creator/deleter is the holder. Derived from the two
  lock-holding components at every step
  (`lockedHeadActive_of_holds`); carried as a component
  so later stages can use it directly. -/
  lockedHeadActive : LockedHeadActive s

theorem wellFormed_initial : WellFormed initialState where
  contentNodup := by simp [initialState, akeys]
  statusNodup := by simp [initialState, akeys]
  infosNodup := by simp [initialState, akeys]
  locksNodup := by simp [initialState, akeys]
  waitingNodup := by simp [initialState, akeys]
  registryNodup := by simp [initialState]
  ticketsNodup := by simp [initialState]
  stagedNodup := by intro e h; simp [initialState] at h
  chainsNonempty := by intro e h; simp [initialState] at h
  creatorNonzero := by intro e h; simp [initialState] at h
  creatorNotAborted := by intro e h; simp [initialState] at h
  deleterNotAborted := by intro e h; simp [initialState] at h
  zeroNotActive := by decide
  registryActive := by
    intro T
    constructor
    · intro h; simp [initialState] at h
    · intro h
      have h0 : statusOf initialState T = .unknown := rfl
      rw [isActive_iff, h0] at h
      cases h
  burnedCoherence := by
    refine ⟨fun e h => by simp [initialState] at h,
      fun e h => by simp [initialState] at h,
      fun e h => by simp [initialState] at h,
      fun e h => by simp [initialState] at h,
      fun e h => by simp [initialState] at h,
      fun T h => by simp [initialState] at h,
      fun T h => by simp [initialState] at h,
      fun e h => by simp [initialState] at h⟩
  creatorHoldsLock := by
    intro e h
    simp [initialState] at h
  deleterHoldsLock := by
    intro e h
    simp [initialState] at h
  lockedHeadActive := by
    intro k h hlock v hhead
    have : chainOf initialState k = [] := rfl
    rw [this] at hhead
    simp at hhead

/-- An active transaction has a `status` entry, so burned
coherence puts it in the burned set. (Used at every step
whose effect mentions the acting transaction in a new
place.) -/
theorem mem_burned_of_active {s : State} (hWF : WellFormed s)
    {T : TxId} (h : isActive s T = true) : T ∈ s.burned := by
  have hst : statusOf s T = .active := isActive_iff.mp h
  cases hlk : alookup s.status T with
  | none => simp [statusOf, hlk] at hst
  | some st =>
    have hmem : (T, st) ∈ s.status := mem_of_alookup hlk
    have hsteq : st = .active := by
      have h2 : statusOf s T = st := by simp [statusOf, hlk]
      rw [hst] at h2
      exact h2.symm
    subst hsteq
    exact hWF.burnedCoherence.status _ hmem

/-- The branch conditions of `nextState`, negated, give
activeness: if `(!a || b) = true` is false, then
`a = true`. -/
theorem isActive_of_not_or {a b : Bool}
    (h : ¬((!a || b) = true)) : a = true := by
  cases ha : a with
  | true => rfl
  | false => simp [ha] at h

/-- Likewise for the bare `(!a) = true` shape. -/
theorem isActive_of_not_not {a : Bool}
    (h : ¬((!a) = true)) : a = true := by
  cases ha : a with
  | true => rfl
  | false => simp [ha] at h

/-! ### Preservation

One helper per step family, assembled into
`wellFormed_step` at the end. The pattern throughout:
`split at h` on the step equation exposes the enabled
branch's successor verbatim (the disabled branches close
by constructor discrimination), and each well-formedness
component is then discharged either by defeq (the step does
not touch that projection) or by the accessor lemmas. -/

/-- Steps whose whole effect is `updateInfo` (the read and
staging steps) preserve well-formedness, given the one
nontrivial component: the new entry's staged overlay stays
duplicate-free. -/
theorem wf_updateInfo {s : State} (hWF : WellFormed s) (T : TxId)
    (f : TxInfo → TxInfo)
    (hf : (akeys (f (infoOf s T)).staged).Nodup)
    (hT : T ∈ s.burned) :
    WellFormed (updateInfo s T f) where
  contentNodup := hWF.contentNodup
  statusNodup := hWF.statusNodup
  infosNodup := by
    show (akeys (aset s.infos T (f (infoOf s T)))).Nodup
    exact nodup_akeys_aset _ hWF.infosNodup
  locksNodup := hWF.locksNodup
  waitingNodup := hWF.waitingNodup
  registryNodup := hWF.registryNodup
  ticketsNodup := hWF.ticketsNodup
  stagedNodup := by
    intro e he
    obtain ⟨a, i⟩ := e
    have he' : (a, i) ∈ aset s.infos T (f (infoOf s T)) := he
    rcases (mem_aset hWF.infosNodup).mp he' with ⟨rfl, rfl⟩ | ⟨he'', -⟩
    · exact hf
    · exact hWF.stagedNodup _ he''
  chainsNonempty := hWF.chainsNonempty
  creatorNonzero := hWF.creatorNonzero
  creatorNotAborted := hWF.creatorNotAborted
  deleterNotAborted := hWF.deleterNotAborted
  zeroNotActive := hWF.zeroNotActive
  registryActive := hWF.registryActive
  burnedCoherence := by
    refine ⟨hWF.burnedCoherence.content, hWF.burnedCoherence.status,
      ?_, hWF.burnedCoherence.locks, hWF.burnedCoherence.waiting,
      hWF.burnedCoherence.registry, hWF.burnedCoherence.roundAborted,
      hWF.burnedCoherence.deferrals⟩
    intro e he
    obtain ⟨a, i⟩ := e
    have he' : (a, i) ∈ aset s.infos T (f (infoOf s T)) := he
    rcases (mem_aset hWF.infosNodup).mp he' with ⟨rfl, rfl⟩ | ⟨he'', -⟩
    · exact hT
    · exact hWF.burnedCoherence.infos _ he''
  creatorHoldsLock := hWF.creatorHoldsLock
  deleterHoldsLock := hWF.deleterHoldsLock
  lockedHeadActive := hWF.lockedHeadActive

/-- The acting transaction of a read/staging step is
active (else the step is disabled), hence burned. Shared
by the four `updateInfo` steps below: if `isActive s T`
were `false`, the step function would return `none`. -/
theorem isActive_of_updateInfo_step {s s' : State} {T : TxId}
    {l : Label} (h : Step s l s')
    (hn : isActive s T = false → nextState s l = none) :
    isActive s T = true := by
  cases ha : isActive s T with
  | true => rfl
  | false =>
    exfalso
    have h' : nextState s l = some s' := h
    rw [hn ha] at h'
    cases h'

theorem wf_step_get {s s' : State} (hWF : WellFormed s)
    {T : TxId} {k : Key} {v : Option Value}
    (h : Step s (.get T k v) s') : WellFormed s' := by
  have hT : T ∈ s.burned := mem_burned_of_active hWF
    (isActive_of_updateInfo_step h (fun ha => by simp [nextState, ha]))
  unfold Step at h
  simp only [nextState] at h
  split at h
  · have hs' : s' = updateInfo s T
        (fun i => { i with opCount := i.opCount + 1 }) :=
      (Option.some.inj h).symm
    subst hs'
    exact wf_updateInfo hWF T _ (infoOf_staged_nodup hWF.stagedNodup T) hT
  · cases h

theorem wf_step_scan {s s' : State} (hWF : WellFormed s)
    {T : TxId} {lo hi : Key} {result : List (Key × Value)}
    (h : Step s (.scan T lo hi result) s') : WellFormed s' := by
  have hT : T ∈ s.burned := mem_burned_of_active hWF
    (isActive_of_updateInfo_step h (fun ha => by simp [nextState, ha]))
  unfold Step at h
  simp only [nextState] at h
  split at h
  · have hs' : s' = updateInfo s T
        (fun i => { i with opCount := i.opCount + 1 }) :=
      (Option.some.inj h).symm
    subst hs'
    exact wf_updateInfo hWF T _ (infoOf_staged_nodup hWF.stagedNodup T) hT
  · cases h

theorem wf_step_stage {s s' : State} (hWF : WellFormed s)
    {T : TxId} {k : Key} {v : Value}
    (h : Step s (.stage T k v) s') : WellFormed s' := by
  have hT : T ∈ s.burned := mem_burned_of_active hWF
    (isActive_of_updateInfo_step h (fun ha => by simp [nextState, ha]))
  unfold Step at h
  simp only [nextState] at h
  split at h
  · have hs' : s' = updateInfo s T (fun i => { i with
        staged := aset i.staged k (some v),
        opCount := i.opCount + 1 }) :=
      (Option.some.inj h).symm
    subst hs'
    refine wf_updateInfo hWF T _ ?_ hT
    exact nodup_akeys_aset _ (infoOf_staged_nodup hWF.stagedNodup T)
  · cases h

theorem wf_step_stageDelete {s s' : State} (hWF : WellFormed s)
    {T : TxId} {k : Key}
    (h : Step s (.stageDelete T k) s') : WellFormed s' := by
  have hT : T ∈ s.burned := mem_burned_of_active hWF
    (isActive_of_updateInfo_step h (fun ha => by simp [nextState, ha]))
  unfold Step at h
  simp only [nextState] at h
  split at h
  · have hs' : s' = updateInfo s T (fun i => { i with
        staged := aset i.staged k none,
        opCount := i.opCount + 1 }) :=
      (Option.some.inj h).symm
    subst hs'
    refine wf_updateInfo hWF T _ ?_ hT
    exact nodup_akeys_aset _ (infoOf_staged_nodup hWF.stagedNodup T)
  · cases h

/-- The successor state of a `begin` step (registry and
burned set gain `T`; `T` becomes active with a fresh
info entry) is well-formed. The one non-defeq point:
`T` names no version, lock, or entry of the old state —
burned coherence plus `T \notin s.burned` — so the status
change at `T` is invisible to the chains. -/
theorem wf_begin_state {s : State} (hWF : WellFormed s) {T : TxId}
    (hT0 : T ≠ 0) (hTburn : T ∉ s.burned) (hTreg : T ∉ s.registry) :
    WellFormed (setInfo
      (setStatus { { s with registry := T :: s.registry } with burned := T :: s.burned } T .active)
      T ⟨s.commitSeq, [], 0, 0, 0⟩) := by
  have hso : ∀ x, statusOf (setInfo
      (setStatus { { s with registry := T :: s.registry } with burned := T :: s.burned } T .active)
      T ⟨s.commitSeq, [], 0, 0, 0⟩) x =
      if x = T then TxStatus.active else statusOf s x := by
    intro x
    rw [statusOf_setInfo, statusOf_setStatus]
    by_cases hx : x = T
    · simp [hx]
    · have hproj : statusOf { { s with registry := T :: s.registry } with burned := T :: s.burned } x = statusOf s x := rfl
      rw [if_neg hx, if_neg hx, hproj]
  have hBC : BurnedCoherent (setInfo
      (setStatus { { s with registry := T :: s.registry } with burned := T :: s.burned } T .active)
      T ⟨s.commitSeq, [], 0, 0, 0⟩) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he v hv
      have hbc := hWF.burnedCoherence.content e he v hv
      exact ⟨List.mem_cons_of_mem _ hbc.1,
        fun hd => List.mem_cons_of_mem _ (hbc.2 hd)⟩
    · intro e he
      obtain ⟨a, st⟩ := e
      have he' : (a, st) ∈ aset s.status T TxStatus.active := he
      rcases (mem_aset hWF.statusNodup).mp he' with ⟨rfl, rfl⟩ | ⟨he'', -⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hWF.burnedCoherence.status _ he'')
    · intro e he
      obtain ⟨a, i⟩ := e
      have he' : (a, i) ∈ aset s.infos T ⟨s.commitSeq, [], 0, 0, 0⟩ := he
      rcases (mem_aset hWF.infosNodup).mp he' with ⟨rfl, rfl⟩ | ⟨he'', -⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hWF.burnedCoherence.infos _ he'')
    · intro e he
      exact List.mem_cons_of_mem _ (hWF.burnedCoherence.locks e he)
    · intro e he
      exact List.mem_cons_of_mem _ (hWF.burnedCoherence.waiting e he)
    · intro x hx
      have hx' : x ∈ T :: s.registry := hx
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _
          (hWF.burnedCoherence.registry x hx')
    · intro x hx
      exact List.mem_cons_of_mem _ (hWF.burnedCoherence.roundAborted x hx)
    · intro e he
      exact List.mem_cons_of_mem _ (hWF.burnedCoherence.deferrals e he)
  have hCHL : ∀ e ∈ s.content, ∀ v ∈ e.2,
      isActive (setInfo
      (setStatus { { s with registry := T :: s.registry } with burned := T :: s.burned } T .active)
      T ⟨s.commitSeq, [], 0, 0, 0⟩) v.creator = true →
      lockHolder s e.1 = some v.creator := by
    intro e he v hv hact
    have hcB : v.creator ∈ s.burned :=
      (hWF.burnedCoherence.content e he v hv).1
    have hcT : v.creator ≠ T := fun hh => hTburn (hh ▸ hcB)
    have hactS : isActive s v.creator = true := by
      rw [isActive_iff] at hact ⊢
      rw [hso, if_neg hcT] at hact
      exact hact
    exact hWF.creatorHoldsLock e he v hv hactS
  have hDHL : ∀ e ∈ s.content, ∀ v ∈ e.2, v.deleter ≠ 0 →
      isActive (setInfo
      (setStatus { { s with registry := T :: s.registry } with burned := T :: s.burned } T .active)
      T ⟨s.commitSeq, [], 0, 0, 0⟩) v.deleter = true →
      lockHolder s e.1 = some v.deleter := by
    intro e he v hv hd0 hact
    have hdB : v.deleter ∈ s.burned :=
      (hWF.burnedCoherence.content e he v hv).2 hd0
    have hdT : v.deleter ≠ T := fun hh => hTburn (hh ▸ hdB)
    have hactS : isActive s v.deleter = true := by
      rw [isActive_iff] at hact ⊢
      rw [hso, if_neg hdT] at hact
      exact hact
    exact hWF.deleterHoldsLock e he v hv hd0 hactS
  refine ⟨hWF.contentNodup, ?_, ?_, hWF.locksNodup,
    hWF.waitingNodup, ?_, hWF.ticketsNodup, ?_,
    hWF.chainsNonempty, hWF.creatorNonzero, ?_, ?_, ?_, ?_,
    hBC, hCHL, hDHL, lockedHeadActive_of_holds hCHL hDHL⟩
  · show (akeys (aset s.status T TxStatus.active)).Nodup
    exact nodup_akeys_aset _ hWF.statusNodup
  · show (akeys (aset s.infos T ⟨s.commitSeq, [], 0, 0, 0⟩)).Nodup
    exact nodup_akeys_aset _ hWF.infosNodup
  · show (T :: s.registry).Nodup
    exact List.nodup_cons.mpr ⟨hTreg, hWF.registryNodup⟩
  · intro e he
    obtain ⟨a, i⟩ := e
    have he' : (a, i) ∈ aset s.infos T ⟨s.commitSeq, [], 0, 0, 0⟩ := he
    rcases (mem_aset hWF.infosNodup).mp he' with ⟨rfl, rfl⟩ | ⟨he'', -⟩
    · exact List.nodup_nil
    · exact hWF.stagedNodup _ he''
  · intro e he v hv
    have he' : e ∈ s.content := he
    rw [hso]
    by_cases hc : v.creator = T
    · simp [hc]
    · simp [hc, hWF.creatorNotAborted e he' v hv]
  · intro e he v hv
    have he' : e ∈ s.content := he
    rcases hWF.deleterNotAborted e he' v hv with h0 | hna
    · exact Or.inl h0
    · right
      rw [hso]
      by_cases hd : v.deleter = T
      · simp [hd]
      · simp [hd, hna]
  · rw [hso]
    have h0T : (0 : TxId) ≠ T := fun hh => hT0 hh.symm
    simp [h0T, hWF.zeroNotActive]
  · intro x
    have hia : ∀ x, x ≠ T → isActive (setInfo
      (setStatus { { s with registry := T :: s.registry } with burned := T :: s.burned } T .active)
      T ⟨s.commitSeq, [], 0, 0, 0⟩) x =
        isActive s x := by
      intro x hxT
      unfold isActive
      rw [hso]
      simp [hxT]
    constructor
    · intro hx
      have hx' : x ∈ T :: s.registry := hx
      rw [List.mem_cons] at hx'
      rcases hx' with rfl | hx'
      · rw [isActive_iff, hso]; simp
      · have hxT : x ≠ T := fun hh => hTreg (hh ▸ hx')
        rw [hia x hxT]
        exact (hWF.registryActive x).mp hx'
    · intro hx
      have hx' : x ∈ T :: s.registry ↔ x = T ∨ x ∈ s.registry :=
        List.mem_cons
      apply hx'.mpr
      by_cases hxx : x = T
      · exact Or.inl hxx
      · right
        rw [hia x hxx] at hx
        exact (hWF.registryActive x).mpr hx

theorem wf_step_begin {s s' : State} (hWF : WellFormed s)
    {T : TxId} (h : Step s (.begin T) s') : WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond : T ≠ 0 ∧ T ∉ s.burned ∧ T ∉ akeys s.status
      ∧ T ∉ akeys s.infos
      ∧ T ∉ s.registry ∧ s.registry.length < 1000
  · rw [if_pos hcond] at h
    obtain ⟨hT0, hTburn, -, -, hTreg, -⟩ := hcond
    have hs' : s' = setInfo
        (setStatus { { s with registry := T :: s.registry } with burned := T :: s.burned } T .active)
        T ⟨s.commitSeq, [], 0, 0, 0⟩ := (Option.some.inj h).symm
    subst hs'
    exact wf_begin_state hWF hT0 hTburn hTreg
  · rw [if_neg hcond] at h
    cases h

/-- The lock-holding facts for a `grantLock` successor,
given the grant is legitimate — the key was free or
already the grantee's (hLH), which is exactly the
`acquire` step's grant branches. An active creator at
the granted key would, by the old state's lock-holding
component, hold the key itself, contradicting hLH;
every other key is untouched. (The `fresh` case split
comes first so the successor's `content` reduces.) -/
theorem holdsLock_of_grantLock {s : State} (hWF : WellFormed s)
    (T : TxId) (k : Key) (fresh : Bool)
    (hLH : lockHolder s k = none ∨ lockHolder s k = some T) :
    (∀ e ∈ (grantLock s T k fresh).content, ∀ v ∈ e.2,
      isActive (grantLock s T k fresh) v.creator = true →
      lockHolder (grantLock s T k fresh) e.1 = some v.creator) ∧
    (∀ e ∈ (grantLock s T k fresh).content, ∀ v ∈ e.2,
      v.deleter ≠ 0 →
      isActive (grantLock s T k fresh) v.deleter = true →
      lockHolder (grantLock s T k fresh) e.1 = some v.deleter) := by
  have hC : ∀ (f : Bool) (e : Key × List Version),
      e ∈ (grantLock s T k f).content → ∀ v ∈ e.2,
      isActive (grantLock s T k f) v.creator = true →
      lockHolder (grantLock s T k f) e.1 = some v.creator := by
    intro f e he v hv hact
    have he' : e ∈ s.content := by
      cases f with
      | false => exact he
      | true => exact he
    have hactS : isActive s v.creator = true := by
      rw [isActive_iff] at hact ⊢
      rw [statusOf_grantLock] at hact
      exact hact
    by_cases ha : e.1 = k
    · subst ha
      rw [lockHolder_grantLock, if_pos rfl]
      have h1 := hWF.creatorHoldsLock e he' v hv hactS
      rcases hLH with hnone | hsome
      · rw [hnone] at h1; cases h1
      · rw [hsome] at h1; exact h1
    · rw [lockHolder_grantLock, if_neg ha]
      exact hWF.creatorHoldsLock e he' v hv hactS
  have hD : ∀ (f : Bool) (e : Key × List Version),
      e ∈ (grantLock s T k f).content → ∀ v ∈ e.2, v.deleter ≠ 0 →
      isActive (grantLock s T k f) v.deleter = true →
      lockHolder (grantLock s T k f) e.1 = some v.deleter := by
    intro f e he v hv hd0 hact
    have he' : e ∈ s.content := by
      cases f with
      | false => exact he
      | true => exact he
    have hactS : isActive s v.deleter = true := by
      rw [isActive_iff] at hact ⊢
      rw [statusOf_grantLock] at hact
      exact hact
    by_cases ha : e.1 = k
    · subst ha
      rw [lockHolder_grantLock, if_pos rfl]
      have h1 := hWF.deleterHoldsLock e he' v hv hd0 hactS
      rcases hLH with hnone | hsome
      · rw [hnone] at h1; cases h1
      · rw [hsome] at h1; exact h1
    · rw [lockHolder_grantLock, if_neg ha]
      exact hWF.deleterHoldsLock e he' v hv hd0 hactS
  exact ⟨hC fresh, hD fresh⟩

/-- Granting a lock (fresh or as the awaited grant) preserves
well-formedness: the lock table gains one `aset`, the wait
is cleared by `aremove`, and a fresh grant only bumps a
counter in `infos`. -/
theorem wf_grantLock {s : State} (hWF : WellFormed s) (T : TxId)
    (k : Key) (fresh : Bool) (hT : T ∈ s.burned)
    (hLH : lockHolder s k = none ∨ lockHolder s k = some T) :
    WellFormed (grantLock s T k fresh) := by
  have hHD := holdsLock_of_grantLock hWF T k fresh hLH
  cases fresh with
  | false =>
    refine ⟨hWF.contentNodup, hWF.statusNodup, hWF.infosNodup, ?_,
      ?_, hWF.registryNodup, hWF.ticketsNodup, hWF.stagedNodup,
      hWF.chainsNonempty, hWF.creatorNonzero, hWF.creatorNotAborted,
      hWF.deleterNotAborted, hWF.zeroNotActive, hWF.registryActive,
      ?_, hHD.1, hHD.2, lockedHeadActive_of_holds hHD.1 hHD.2⟩
    · show (akeys (aset s.locks k T)).Nodup
      exact nodup_akeys_aset _ hWF.locksNodup
    · show (akeys (aremove s.waiting T)).Nodup
      exact nodup_akeys_aremove _ hWF.waitingNodup
    · refine ⟨hWF.burnedCoherence.content, hWF.burnedCoherence.status,
        hWF.burnedCoherence.infos, ?_, ?_,
        hWF.burnedCoherence.registry,
        hWF.burnedCoherence.roundAborted,
        hWF.burnedCoherence.deferrals⟩
      · intro e he
        obtain ⟨a, x⟩ := e
        have he' : (a, x) ∈ aset s.locks k T := he
        rcases (mem_aset hWF.locksNodup).mp he' with ⟨rfl, rfl⟩ | ⟨he'', -⟩
        · exact hT
        · exact hWF.burnedCoherence.locks _ he''
      · intro e he
        obtain ⟨a, kk⟩ := e
        have he' : (a, kk) ∈ aremove s.waiting T := he
        exact hWF.burnedCoherence.waiting _ (mem_aremove.mp he').1
  | true =>
    refine ⟨hWF.contentNodup, hWF.statusNodup, ?_, ?_,
      ?_, hWF.registryNodup, hWF.ticketsNodup, ?_,
      hWF.chainsNonempty, hWF.creatorNonzero, hWF.creatorNotAborted,
      hWF.deleterNotAborted, hWF.zeroNotActive, hWF.registryActive,
      ?_, hHD.1, hHD.2, lockedHeadActive_of_holds hHD.1 hHD.2⟩
    · show (akeys (aset s.infos T
        ((fun i : TxInfo => { i with lockCount := i.lockCount + 1 })
          (infoOf s T)))).Nodup
      exact nodup_akeys_aset _ hWF.infosNodup
    · show (akeys (aset s.locks k T)).Nodup
      exact nodup_akeys_aset _ hWF.locksNodup
    · show (akeys (aremove s.waiting T)).Nodup
      exact nodup_akeys_aremove _ hWF.waitingNodup
    · intro e he
      obtain ⟨a, i⟩ := e
      have he' : (a, i) ∈ aset s.infos T
          ((fun i : TxInfo => { i with lockCount := i.lockCount + 1 })
            (infoOf s T)) := he
      rcases (mem_aset hWF.infosNodup).mp he' with ⟨rfl, rfl⟩ | ⟨he'', -⟩
      · exact infoOf_staged_nodup hWF.stagedNodup _
      · exact hWF.stagedNodup _ he''
    · refine ⟨hWF.burnedCoherence.content, hWF.burnedCoherence.status,
        ?_, ?_, ?_,
        hWF.burnedCoherence.registry,
        hWF.burnedCoherence.roundAborted,
        hWF.burnedCoherence.deferrals⟩
      · intro e he
        obtain ⟨a, i⟩ := e
        have he' : (a, i) ∈ aset s.infos T
            ((fun i : TxInfo => { i with lockCount := i.lockCount + 1 })
              (infoOf s T)) := he
        rcases (mem_aset hWF.infosNodup).mp he' with ⟨rfl, rfl⟩ | ⟨he'', -⟩
        · exact hT
        · exact hWF.burnedCoherence.infos _ he''
      · intro e he
        obtain ⟨a, x⟩ := e
        have he' : (a, x) ∈ aset s.locks k T := he
        rcases (mem_aset hWF.locksNodup).mp he' with ⟨rfl, rfl⟩ | ⟨he'', -⟩
        · exact hT
        · exact hWF.burnedCoherence.locks _ he''
      · intro e he
        obtain ⟨a, kk⟩ := e
        have he' : (a, kk) ∈ aremove s.waiting T := he
        exact hWF.burnedCoherence.waiting _ (mem_aremove.mp he').1

/-- For a nonempty chain, `setChain` is the plain `aset`
update of `content`. -/
theorem setChain_eq_aset (s : State) (k : Key) (ch : List Version)
    (hne : ch ≠ []) :
    setChain s k ch = { s with content := aset s.content k ch } := by
  cases ch with
  | nil => exact absurd rfl hne
  | cons v vs => rfl

/-- Replacing a chain by a nonempty list of versions that
are themselves well-formed (nonzero, non-aborted creator;
zero or non-aborted deleter; creators and nonzero
deleters burned; active creators/deleters holding the
key's lock) preserves well-formedness. -/
theorem wf_setChain {s : State} (hWF : WellFormed s) (k : Key)
    (ch : List Version) (hne : ch ≠ [])
    (hcr : ∀ v ∈ ch, v.creator ≠ 0)
    (hcna : ∀ v ∈ ch, statusOf s v.creator ≠ TxStatus.aborted)
    (hdna : ∀ v ∈ ch, v.deleter = 0 ∨
      statusOf s v.deleter ≠ TxStatus.aborted)
    (hbc : ∀ v ∈ ch, v.creator ∈ s.burned ∧
      (v.deleter ≠ 0 → v.deleter ∈ s.burned))
    (hholdC : ∀ v ∈ ch, isActive s v.creator = true →
      lockHolder s k = some v.creator)
    (hholdD : ∀ v ∈ ch, v.deleter ≠ 0 →
      isActive s v.deleter = true → lockHolder s k = some v.deleter) :
    WellFormed (setChain s k ch) := by
  rw [setChain_eq_aset s k ch hne]
  have hCHL : ∀ e ∈ aset s.content k ch, ∀ v ∈ e.2,
      isActive s v.creator = true → lockHolder s e.1 = some v.creator := by
    intro e he v hv hact
    obtain ⟨a, c⟩ := e
    rcases (mem_aset hWF.contentNodup).mp he with ⟨rfl, rfl⟩ | ⟨he'', -⟩
    · exact hholdC v hv hact
    · exact hWF.creatorHoldsLock _ he'' v hv hact
  have hDHL : ∀ e ∈ aset s.content k ch, ∀ v ∈ e.2, v.deleter ≠ 0 →
      isActive s v.deleter = true →
      lockHolder s e.1 = some v.deleter := by
    intro e he v hv hd0 hact
    obtain ⟨a, c⟩ := e
    rcases (mem_aset hWF.contentNodup).mp he with ⟨rfl, rfl⟩ | ⟨he'', -⟩
    · exact hholdD v hv hd0 hact
    · exact hWF.deleterHoldsLock _ he'' v hv hd0 hact
  refine ⟨?_, hWF.statusNodup, hWF.infosNodup, hWF.locksNodup,
    hWF.waitingNodup, hWF.registryNodup, hWF.ticketsNodup,
    hWF.stagedNodup, ?_, ?_, ?_, ?_, hWF.zeroNotActive,
    hWF.registryActive, ?_, hCHL, hDHL,
    lockedHeadActive_of_holds hCHL hDHL⟩
  · show (akeys (aset s.content k ch)).Nodup
    exact nodup_akeys_aset _ hWF.contentNodup
  · intro e he
    obtain ⟨a, c⟩ := e
    have he' : (a, c) ∈ aset s.content k ch := he
    rcases (mem_aset hWF.contentNodup).mp he' with ⟨rfl, rfl⟩ | ⟨he'', -⟩
    · exact hne
    · exact hWF.chainsNonempty _ he''
  · intro e he v hv
    obtain ⟨a, c⟩ := e
    have he' : (a, c) ∈ aset s.content k ch := he
    rcases (mem_aset hWF.contentNodup).mp he' with ⟨rfl, rfl⟩ | ⟨he'', -⟩
    · exact hcr v hv
    · exact hWF.creatorNonzero _ he'' v hv
  · intro e he v hv
    obtain ⟨a, c⟩ := e
    have he' : (a, c) ∈ aset s.content k ch := he
    rcases (mem_aset hWF.contentNodup).mp he' with ⟨rfl, rfl⟩ | ⟨he'', -⟩
    · exact hcna v hv
    · exact hWF.creatorNotAborted _ he'' v hv
  · intro e he v hv
    obtain ⟨a, c⟩ := e
    have he' : (a, c) ∈ aset s.content k ch := he
    rcases (mem_aset hWF.contentNodup).mp he' with ⟨rfl, rfl⟩ | ⟨he'', -⟩
    · exact hdna v hv
    · exact hWF.deleterNotAborted _ he'' v hv
  · refine ⟨?_, hWF.burnedCoherence.status, hWF.burnedCoherence.infos,
      hWF.burnedCoherence.locks, hWF.burnedCoherence.waiting,
      hWF.burnedCoherence.registry, hWF.burnedCoherence.roundAborted,
      hWF.burnedCoherence.deferrals⟩
    intro e he v hv
    obtain ⟨a, c⟩ := e
    have he' : (a, c) ∈ aset s.content k ch := he
    rcases (mem_aset hWF.contentNodup).mp he' with ⟨rfl, rfl⟩ | ⟨he'', -⟩
    · exact hbc v hv
    · exact hWF.burnedCoherence.content _ he'' v hv

/-- Consuming a staged entry (the bookkeeping half of
`applyWrite`) preserves well-formedness. -/
theorem wf_consumeStaged {s : State} (hWF : WellFormed s)
    (T : TxId) (k : Key) (hT : T ∈ s.burned) :
    WellFormed (consumeStaged s T k) := by
  unfold consumeStaged
  refine wf_updateInfo hWF T _ ?_ hT
  exact nodup_akeys_aremove _ (infoOf_staged_nodup hWF.stagedNodup T)

theorem wf_step_applyWrite {s s' : State} (hWF : WellFormed s)
    {T : TxId} {k : Key}
    (h : Step s (.applyWrite T k) s') : WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond1 : (!isActive s T || isWaiting s T) = true
  · rw [if_pos hcond1] at h; cases h
  rw [if_neg hcond1] at h
  have hact : isActive s T = true := by
    cases ha : isActive s T with
    | true => rfl
    | false => exact absurd (by simp [ha]) hcond1
  have hTne : statusOf s T = TxStatus.active := isActive_iff.mp hact
  have hT0 : T ≠ 0 := by
    intro hh; rw [hh] at hTne; exact hWF.zeroNotActive hTne
  have hmem : ∀ w ∈ chainOf s k, w.creator ≠ 0 ∧
      statusOf s w.creator ≠ TxStatus.aborted ∧
      (w.deleter = 0 ∨ statusOf s w.deleter ≠ TxStatus.aborted) := by
    intro w hw
    by_cases hch : chainOf s k = []
    · rw [hch] at hw; exact (List.not_mem_nil hw).elim
    · have hentry : (k, chainOf s k) ∈ s.content := mem_of_chainOf_ne hch
      exact ⟨hWF.creatorNonzero _ hentry w hw,
        hWF.creatorNotAborted _ hentry w hw,
        hWF.deleterNotAborted _ hentry w hw⟩
  have hT : T ∈ s.burned := mem_burned_of_active hWF hact
  have hmemB : ∀ w ∈ chainOf s k, w.creator ∈ s.burned ∧
      (w.deleter ≠ 0 → w.deleter ∈ s.burned) := by
    intro w hw
    by_cases hch : chainOf s k = []
    · rw [hch] at hw; exact (List.not_mem_nil hw).elim
    · exact hWF.burnedCoherence.content _ (mem_of_chainOf_ne hch) w hw
  have hholdOld : ∀ w ∈ chainOf s k, isActive s w.creator = true →
      lockHolder s k = some w.creator := by
    intro w hw hactW
    by_cases hch : chainOf s k = []
    · rw [hch] at hw; exact (List.not_mem_nil hw).elim
    · exact hWF.creatorHoldsLock _ (mem_of_chainOf_ne hch) w hw hactW
  have hholdOldD : ∀ w ∈ chainOf s k, w.deleter ≠ 0 →
      isActive s w.deleter = true →
      lockHolder s k = some w.deleter := by
    intro w hw hd0 hactW
    by_cases hch : chainOf s k = []
    · rw [hch] at hw; exact (List.not_mem_nil hw).elim
    · exact hWF.deleterHoldsLock _ (mem_of_chainOf_ne hch) w hw hd0 hactW
  cases hst : alookup (infoOf s T).staged k with
  | none =>
    simp only [hst] at h; cases h
  | some sv =>
    simp only [hst] at h
    by_cases hcond2 : lockHolder s k ≠ some T
    · rw [if_pos hcond2] at h; cases h
    rw [if_neg hcond2] at h
    have hlock : lockHolder s k = some T := by
      cases hlk : lockHolder s k with
      | none => exact (hcond2 (by simp [hlk])).elim
      | some u =>
        by_cases hu : u = T
        · rw [hu]
        · exact (hcond2 (by simp [hlk, hu])).elim
    by_cases hcond3 : (!fcwCreatorOk s T (chainOf s k)) = true
    · rw [if_pos hcond3] at h; cases h
    rw [if_neg hcond3] at h
    cases sv with
    | some v =>
      dsimp only at h
      by_cases hcond4 : (!fcwDeleterOk s T (chainOf s k)) = true
      · rw [if_pos hcond4] at h; cases h
      · rw [if_neg hcond4] at h
        have hs' : s' = consumeStaged
            (setChain s k (⟨T, 0, v⟩ :: chainOf s k)) T k :=
          (Option.some.inj h).symm
        subst hs'
        refine wf_consumeStaged (wf_setChain hWF k _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
          T k ?_
        · exact List.cons_ne_nil _ _
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact hT0
          · exact (hmem w hw).1
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · show statusOf s T ≠ TxStatus.aborted
            rw [hTne]; exact fun hh => TxStatus.noConfusion hh
          · exact (hmem w hw).2.1
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact Or.inl rfl
          · exact (hmem w hw).2.2
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact ⟨hT, fun hd => (hd rfl).elim⟩
          · exact hmemB w hw
        · intro w hw hactW
          rcases List.mem_cons.mp hw with rfl | hw
          · exact hlock
          · exact hholdOld w hw hactW
        · intro w hw hd0 hactW
          rcases List.mem_cons.mp hw with rfl | hw
          · exact (hd0 rfl).elim
          · exact hholdOldD w hw hd0 hactW
        · exact hT
    | none =>
      dsimp only at h
      cases hch : chainOf s k with
      | nil =>
        simp only [hch] at h
        have hs' : s' = consumeStaged s T k := (Option.some.inj h).symm
        subst hs'; exact wf_consumeStaged hWF T k hT
      | cons v rest =>
        simp only [hch] at h
        by_cases hcond5 : v.deleter ≠ 0 ∧ v.deleter ≠ T
        · rw [if_pos hcond5] at h; cases h
        · rw [if_neg hcond5] at h
          have hs' : s' = consumeStaged
              (setChain s k ({ v with deleter := T } :: rest)) T k :=
            (Option.some.inj h).symm
          subst hs'
          have hvIn : v ∈ chainOf s k := by
            rw [hch]; exact List.mem_cons_self
          have hrestIn : ∀ w ∈ rest, w ∈ chainOf s k := by
            intro w hw; rw [hch]; exact List.mem_cons_of_mem v hw
          refine wf_consumeStaged (wf_setChain hWF k _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
            T k ?_
          · exact List.cons_ne_nil _ _
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · exact (hmem v hvIn).1
            · exact (hmem w (hrestIn w hw)).1
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · exact (hmem v hvIn).2.1
            · exact (hmem w (hrestIn w hw)).2.1
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · refine Or.inr ?_
              show statusOf s T ≠ TxStatus.aborted
              rw [hTne]; exact fun hh => TxStatus.noConfusion hh
            · exact (hmem w (hrestIn w hw)).2.2
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · exact ⟨(hmemB v hvIn).1, fun _ => hT⟩
            · exact hmemB w (hrestIn w hw)
          · intro w hw hactW
            rcases List.mem_cons.mp hw with rfl | hw
            · exact hholdOld v hvIn hactW
            · exact hholdOld w (hrestIn w hw) hactW
          · intro w hw hd0 hactW
            rcases List.mem_cons.mp hw with rfl | hw
            · exact hlock
            · exact hholdOldD w (hrestIn w hw) hd0 hactW
          · exact hT

/-- Keys of a `filterMap` image are a sublist of the
original keys, for key-preserving partial maps. -/
theorem akeys_filterMap_sublist {α β γ : Type} {l : List (α × β)}
    (F : (α × β) → Option (α × γ))
    (hF : ∀ e x, F e = some x → x.1 = e.1) :
    (akeys (l.filterMap F)).Sublist (akeys l) := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons e t ih =>
    cases hFe : F e with
    | none =>
      simp only [List.filterMap, hFe, akeys]
      exact ih.cons _
    | some x =>
      simp only [List.filterMap, hFe, akeys]
      rw [hF e x hFe]
      exact ih.cons_cons _

/-- Membership in an erased chain: exactly the versions
whose creator is not the aborting transaction, with the
aborting transaction's deleter marks cleared. -/
theorem mem_filterMap_erase {T : TxId} {ch : List Version}
    {w : Version} :
    w ∈ ch.filterMap (fun v => if v.creator = T then none
      else some (if v.deleter = T then { v with deleter := 0 }
        else v)) ↔
    ∃ v ∈ ch, v.creator ≠ T ∧
      w = (if v.deleter = T then { v with deleter := 0 } else v) := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨v, hv, hG⟩
    by_cases hc : v.creator = T
    · rw [if_pos hc] at hG; cases hG
    · rw [if_neg hc] at hG
      exact ⟨v, hv, hc, (Option.some.inj hG).symm⟩
  · rintro ⟨v, hv, hc, rfl⟩
    refine ⟨v, hv, ?_⟩
    rw [if_neg hc]

/-- Membership in the content after `eraseTxEffects`:
an entry survives, with its chain erased version-wise,
exactly when the erased chain is nonempty. -/
theorem mem_eraseTxEffects {s : State} {T : TxId} {a : Key}
    {c : List Version} :
    (a, c) ∈ (eraseTxEffects s T).content ↔
    ∃ ch, (a, ch) ∈ s.content ∧
      c = ch.filterMap (fun v => if v.creator = T then none
        else some (if v.deleter = T then { v with deleter := 0 }
          else v)) ∧
      c ≠ [] := by
  constructor
  · intro h
    have h' : (a, c) ∈ s.content.filterMap (fun (k, ch) =>
        let ch' := ch.filterMap (fun v =>
          if v.creator = T then none
          else some (if v.deleter = T then { v with deleter := 0 }
            else v))
        if ch'.isEmpty then none else some (k, ch')) := h
    rw [List.mem_filterMap] at h'
    obtain ⟨e, he, hFe⟩ := h'
    obtain ⟨a', ch⟩ := e
    dsimp only at hFe
    by_cases hempty : (ch.filterMap (fun v =>
        if v.creator = T then none
        else some (if v.deleter = T then { v with deleter := 0 }
          else v))).isEmpty = true
    · rw [if_pos hempty] at hFe; cases hFe
    · rw [if_neg hempty] at hFe
      have hinj := Option.some.inj hFe
      rcases Prod.mk.inj hinj with ⟨rfl, rfl⟩
      exact ⟨ch, he, rfl, fun h0 => hempty (by simp [h0])⟩
  · rintro ⟨ch, he, rfl, hne⟩
    have hne' : ¬ ((ch.filterMap (fun v =>
        if v.creator = T then none
        else some (if v.deleter = T then { v with deleter := 0 }
          else v))).isEmpty = true) := by
      intro hh
      apply hne
      cases hfm : ch.filterMap (fun v =>
        if v.creator = T then none
        else some (if v.deleter = T then { v with deleter := 0 }
          else v)) with
      | nil => rfl
      | cons v vs => simp [hfm] at hh
    have h' : (a, ch.filterMap (fun v =>
        if v.creator = T then none
        else some (if v.deleter = T then { v with deleter := 0 }
          else v))) ∈
        s.content.filterMap (fun (k, ch) =>
          let ch' := ch.filterMap (fun v =>
            if v.creator = T then none
            else some (if v.deleter = T then { v with deleter := 0 }
              else v))
          if ch'.isEmpty then none else some (k, ch')) := by
      rw [List.mem_filterMap]
      refine ⟨(a, ch), he, ?_⟩
      dsimp only
      rw [if_neg hne']
    exact h'

/-- Undo (`eraseTxEffects`) preserves well-formedness:
the surviving versions are the old ones minus the
aborting transaction's own, with its marks cleared. -/
theorem wf_eraseTxEffects {s : State} (hWF : WellFormed s)
    (T : TxId) : WellFormed (eraseTxEffects s T) := by
  have hF : ∀ (e x : Key × List Version), (fun (k, ch) =>
      let ch' := ch.filterMap (fun v =>
        if v.creator = T then none
        else some (if v.deleter = T then { v with deleter := 0 }
          else v))
      if ch'.isEmpty then none else some (k, ch')) e = some x →
      x.1 = e.1 := by
    intro e x hx
    obtain ⟨a, ch⟩ := e
    dsimp only at hx
    by_cases hempty : (ch.filterMap (fun v =>
        if v.creator = T then none
        else some (if v.deleter = T then { v with deleter := 0 }
          else v))).isEmpty = true
    · rw [if_pos hempty] at hx; cases hx
    · rw [if_neg hempty] at hx
      have hinj := Option.some.inj hx
      cases hinj
      rfl
  have hsub : (akeys (eraseTxEffects s T).content).Sublist
      (akeys s.content) := akeys_filterMap_sublist _ hF
  have hCHL : ∀ e ∈ (eraseTxEffects s T).content, ∀ v ∈ e.2,
      isActive (eraseTxEffects s T) v.creator = true →
      lockHolder (eraseTxEffects s T) e.1 = some v.creator := by
    intro e he v hv hact
    obtain ⟨a, c⟩ := e
    obtain ⟨ch, hch, rfl, -⟩ := mem_eraseTxEffects.mp he
    obtain ⟨v₀, hv₀, -, rfl⟩ := mem_filterMap_erase.mp hv
    by_cases hd : v₀.deleter = T
    · rw [if_pos hd] at hact ⊢
      have hactS : isActive s v₀.creator = true := by
        rw [isActive_iff, statusOf_eraseTxEffects] at hact
        rw [isActive_iff]
        exact hact
      exact hWF.creatorHoldsLock _ hch v₀ hv₀ hactS
    · rw [if_neg hd] at hact ⊢
      have hactS : isActive s v₀.creator = true := by
        rw [isActive_iff, statusOf_eraseTxEffects] at hact
        rw [isActive_iff]
        exact hact
      exact hWF.creatorHoldsLock _ hch v₀ hv₀ hactS
  have hDHL : ∀ e ∈ (eraseTxEffects s T).content, ∀ v ∈ e.2,
      v.deleter ≠ 0 →
      isActive (eraseTxEffects s T) v.deleter = true →
      lockHolder (eraseTxEffects s T) e.1 = some v.deleter := by
    intro e he v hv hd0 hact
    obtain ⟨a, c⟩ := e
    obtain ⟨ch, hch, rfl, -⟩ := mem_eraseTxEffects.mp he
    obtain ⟨v₀, hv₀, -, rfl⟩ := mem_filterMap_erase.mp hv
    by_cases hd : v₀.deleter = T
    · rw [if_pos hd] at hd0
      exact (hd0 rfl).elim
    · rw [if_neg hd] at hd0 hact
      rw [if_neg hd]
      have hactS : isActive s v₀.deleter = true := by
        rw [isActive_iff, statusOf_eraseTxEffects] at hact
        rw [isActive_iff]
        exact hact
      exact hWF.deleterHoldsLock _ hch v₀ hv₀ hd0 hactS
  refine ⟨hsub.nodup hWF.contentNodup, hWF.statusNodup,
    hWF.infosNodup, hWF.locksNodup, hWF.waitingNodup,
    hWF.registryNodup, hWF.ticketsNodup, hWF.stagedNodup, ?_, ?_,
    ?_, ?_, hWF.zeroNotActive, hWF.registryActive, ?_, hCHL, hDHL,
    lockedHeadActive_of_holds hCHL hDHL⟩
  · intro e he
    obtain ⟨a, c⟩ := e
    obtain ⟨ch, -, rfl, hne⟩ := mem_eraseTxEffects.mp he
    exact hne
  · intro e he v hv
    obtain ⟨a, c⟩ := e
    obtain ⟨ch, hch, rfl, -⟩ := mem_eraseTxEffects.mp he
    obtain ⟨v₀, hv₀, -, rfl⟩ := mem_filterMap_erase.mp hv
    by_cases hd : v₀.deleter = T
    · rw [if_pos hd]
      exact hWF.creatorNonzero _ hch v₀ hv₀
    · rw [if_neg hd]
      exact hWF.creatorNonzero _ hch v₀ hv₀
  · intro e he v hv
    obtain ⟨a, c⟩ := e
    obtain ⟨ch, hch, rfl, -⟩ := mem_eraseTxEffects.mp he
    obtain ⟨v₀, hv₀, -, rfl⟩ := mem_filterMap_erase.mp hv
    by_cases hd : v₀.deleter = T
    · rw [if_pos hd]
      exact hWF.creatorNotAborted _ hch v₀ hv₀
    · rw [if_neg hd]
      exact hWF.creatorNotAborted _ hch v₀ hv₀
  · intro e he v hv
    obtain ⟨a, c⟩ := e
    obtain ⟨ch, hch, rfl, -⟩ := mem_eraseTxEffects.mp he
    obtain ⟨v₀, hv₀, -, rfl⟩ := mem_filterMap_erase.mp hv
    by_cases hd : v₀.deleter = T
    · rw [if_pos hd]
      exact Or.inl rfl
    · rw [if_neg hd]
      exact hWF.deleterNotAborted _ hch v₀ hv₀
  · refine ⟨?_, hWF.burnedCoherence.status, hWF.burnedCoherence.infos,
      hWF.burnedCoherence.locks, hWF.burnedCoherence.waiting,
      hWF.burnedCoherence.registry, hWF.burnedCoherence.roundAborted,
      hWF.burnedCoherence.deferrals⟩
    intro e he v hv
    obtain ⟨a, c⟩ := e
    obtain ⟨ch, hch, rfl, -⟩ := mem_eraseTxEffects.mp he
    obtain ⟨v₀, hv₀, -, rfl⟩ := mem_filterMap_erase.mp hv
    by_cases hd : v₀.deleter = T
    · rw [if_pos hd]
      exact ⟨(hWF.burnedCoherence.content _ hch v₀ hv₀).1,
        fun h0 => (h0 rfl).elim⟩
    · rw [if_neg hd]
      exact hWF.burnedCoherence.content _ hch v₀ hv₀

/-- Terminal bookkeeping preserves well-formedness,
provided the recorded outcome is not `active`, and no
version in the (already undone, if aborting) state would
name `T` as creator — or as a nonzero deleter — against
an `aborted` outcome. -/
theorem wf_terminate_gen {s : State} (hWF : WellFormed s)
    (T : TxId) (hTb : T ∈ s.burned) (st : TxStatus)
    (hsta : st ≠ TxStatus.active)
    (hT : ∀ e ∈ s.content, ∀ v ∈ e.2,
      (v.creator = T → st ≠ TxStatus.aborted) ∧
      (v.deleter ≠ 0 → v.deleter = T → st ≠ TxStatus.aborted)) :
    WellFormed (terminate s T st) := by
  have hCHL : ∀ e ∈ (terminate s T st).content, ∀ v ∈ e.2,
      isActive (terminate s T st) v.creator = true →
      lockHolder (terminate s T st) e.1 = some v.creator := by
    intro e he v hv hact
    by_cases hvc : v.creator = T
    · rw [hvc, isActive_iff, statusOf_terminate, if_pos rfl] at hact
      exact absurd hact hsta
    · have hactS : isActive s v.creator = true := by
        rw [isActive_iff, statusOf_terminate, if_neg hvc] at hact
        rw [isActive_iff]
        exact hact
      exact alookup_filter_holder_ne hvc
        (hWF.creatorHoldsLock e he v hv hactS)
  have hDHL : ∀ e ∈ (terminate s T st).content, ∀ v ∈ e.2,
      v.deleter ≠ 0 →
      isActive (terminate s T st) v.deleter = true →
      lockHolder (terminate s T st) e.1 = some v.deleter := by
    intro e he v hv hd0 hact
    by_cases hvd : v.deleter = T
    · rw [hvd, isActive_iff, statusOf_terminate, if_pos rfl] at hact
      exact absurd hact hsta
    · have hactS : isActive s v.deleter = true := by
        rw [isActive_iff, statusOf_terminate, if_neg hvd] at hact
        rw [isActive_iff]
        exact hact
      exact alookup_filter_holder_ne hvd
        (hWF.deleterHoldsLock e he v hv hd0 hactS)
  refine ⟨hWF.contentNodup, ?_, ?_, ?_, ?_, ?_, hWF.ticketsNodup,
    ?_, hWF.chainsNonempty, hWF.creatorNonzero, ?_, ?_, ?_, ?_,
    ?_, hCHL, hDHL, lockedHeadActive_of_holds hCHL hDHL⟩
  · show (akeys (aset s.status T st)).Nodup
    exact nodup_akeys_aset _ hWF.statusNodup
  · show (akeys (aremove s.infos T)).Nodup
    exact nodup_akeys_aremove _ hWF.infosNodup
  · show (akeys (s.locks.filter (fun p => p.2 != T))).Nodup
    exact nodup_akeys_filter _ hWF.locksNodup
  · show (akeys (aremove s.waiting T)).Nodup
    exact nodup_akeys_aremove _ hWF.waitingNodup
  · show (s.registry.filter (fun x => x != T)).Nodup
    exact hWF.registryNodup.filter _
  · intro e he
    obtain ⟨a, i⟩ := e
    have he' : (a, i) ∈ aremove s.infos T := he
    exact hWF.stagedNodup _ (mem_aremove.mp he').1
  · intro e he v hv
    rw [statusOf_terminate]
    by_cases hvc : v.creator = T
    · rw [if_pos hvc]; exact (hT e he v hv).1 hvc
    · rw [if_neg hvc]; exact hWF.creatorNotAborted e he v hv
  · intro e he v hv
    by_cases h0 : v.deleter = 0
    · exact Or.inl h0
    · right
      rw [statusOf_terminate]
      by_cases hvd : v.deleter = T
      · rw [if_pos hvd]; exact (hT e he v hv).2 h0 hvd
      · rw [if_neg hvd]
        exact (hWF.deleterNotAborted e he v hv).resolve_left h0
  · rw [statusOf_terminate]
    by_cases h0T : (0 : TxId) = T
    · rw [if_pos h0T]; exact hsta
    · rw [if_neg h0T]; exact hWF.zeroNotActive
  · intro x
    constructor
    · intro hx
      have hx' : x ∈ s.registry.filter (fun x => x != T) := hx
      rw [List.mem_filter] at hx'
      obtain ⟨hxreg, hb⟩ := hx'
      rw [isActive_iff, statusOf_terminate]
      by_cases hxx : x = T
      · subst hxx; simp at hb
      · rw [if_neg hxx]
        exact isActive_iff.mp ((hWF.registryActive x).mp hxreg)
    · intro hx
      have hx' : x ∈ s.registry.filter (fun x => x != T) := by
        rw [List.mem_filter]
        rw [isActive_iff, statusOf_terminate] at hx
        by_cases hxx : x = T
        · rw [if_pos hxx] at hx; exact absurd hx hsta
        · rw [if_neg hxx] at hx
          refine ⟨(hWF.registryActive x).mpr (isActive_iff.mpr hx), ?_⟩
          show (x != T) = true
          simp [hxx]
      exact hx'
  · refine ⟨hWF.burnedCoherence.content, ?_, ?_, ?_, ?_, ?_,
      hWF.burnedCoherence.roundAborted,
      hWF.burnedCoherence.deferrals⟩
    · intro e he
      obtain ⟨a, st'⟩ := e
      have he' : (a, st') ∈ aset s.status T st := he
      rcases (mem_aset hWF.statusNodup).mp he' with ⟨h1, -⟩ | ⟨he'', -⟩
      · rw [h1]; exact hTb
      · exact hWF.burnedCoherence.status _ he''
    · intro e he
      obtain ⟨a, i⟩ := e
      have he' : (a, i) ∈ aremove s.infos T := he
      exact hWF.burnedCoherence.infos _ (mem_aremove.mp he').1
    · intro e he
      obtain ⟨a, x⟩ := e
      have he' : (a, x) ∈ s.locks.filter (fun p => p.2 != T) := he
      exact hWF.burnedCoherence.locks _ (List.mem_filter.mp he').1
    · intro e he
      obtain ⟨a, kk⟩ := e
      have he' : (a, kk) ∈ aremove s.waiting T := he
      exact hWF.burnedCoherence.waiting _ (mem_aremove.mp he').1
    · intro x hx
      have hx' : x ∈ s.registry.filter (fun x => x != T) := hx
      exact hWF.burnedCoherence.registry x (List.mem_filter.mp hx').1

theorem wf_step_commit {s s' : State} (hWF : WellFormed s)
    {T : TxId} (h : Step s (.commit T) s') : WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond1 : (!isActive s T || isWaiting s T) = true
  · rw [if_pos hcond1] at h; cases h
  rw [if_neg hcond1] at h
  by_cases hcond2 : (!(infoOf s T).staged.isEmpty) = true
  · rw [if_pos hcond2] at h; cases h
  rw [if_neg hcond2] at h
  have hs' : s' = terminate { s with commitSeq := s.commitSeq + 1 } T
      (.committed (s.commitSeq + 1)) := (Option.some.inj h).symm
  subst hs'
  have hWF' : WellFormed { s with commitSeq := s.commitSeq + 1 } :=
    ⟨hWF.contentNodup, hWF.statusNodup, hWF.infosNodup, hWF.locksNodup,
     hWF.waitingNodup, hWF.registryNodup, hWF.ticketsNodup,
     hWF.stagedNodup, hWF.chainsNonempty, hWF.creatorNonzero,
     hWF.creatorNotAborted, hWF.deleterNotAborted, hWF.zeroNotActive,
     hWF.registryActive, hWF.burnedCoherence, hWF.creatorHoldsLock,
     hWF.deleterHoldsLock, hWF.lockedHeadActive⟩
  refine wf_terminate_gen hWF' T ?_ (.committed (s.commitSeq + 1))
    (fun hh => TxStatus.noConfusion hh) ?_
  · exact mem_burned_of_active hWF (isActive_of_not_or hcond1)
  · intro e he v hv
    exact ⟨fun _ hh => TxStatus.noConfusion hh,
      fun _ _ hh => TxStatus.noConfusion hh⟩

/-- The whole abort effect (undo, then terminal
bookkeeping with outcome `aborted`) preserves
well-formedness: after undo, no surviving version names
the aborting transaction as creator or nonzero deleter. -/
theorem wf_abortEffect {s : State} (hWF : WellFormed s)
    (T : TxId) (hT : T ∈ s.burned) : WellFormed (abortEffect s T) := by
  have hE := wf_eraseTxEffects hWF T
  have hNoSurv : ∀ e ∈ (eraseTxEffects s T).content, ∀ v ∈ e.2,
      (v.creator = T → TxStatus.aborted ≠ TxStatus.aborted) ∧
      (v.deleter ≠ 0 → v.deleter = T →
        TxStatus.aborted ≠ TxStatus.aborted) := by
    intro e he v hv
    obtain ⟨a, c⟩ := e
    obtain ⟨ch, hch, rfl, -⟩ := mem_eraseTxEffects.mp he
    obtain ⟨v₀, hv₀, hc0, hveq⟩ := mem_filterMap_erase.mp hv
    constructor
    · intro hvc
      exfalso
      apply hc0
      by_cases hd : v₀.deleter = T
      · rw [hveq, if_pos hd] at hvc; exact hvc
      · rw [hveq, if_neg hd] at hvc; exact hvc
    · intro hd0 hvd
      exfalso
      by_cases hd : v₀.deleter = T
      · rw [hveq, if_pos hd] at hd0; exact hd0 rfl
      · rw [hveq, if_neg hd] at hvd; exact hd hvd
  unfold abortEffect
  exact wf_terminate_gen hE T hT .aborted
    (fun hh => TxStatus.noConfusion hh) hNoSurv

theorem wf_step_abort {s s' : State} (hWF : WellFormed s)
    {T : TxId} (h : Step s (.abort T) s') : WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond1 : (!isActive s T) = true
  · rw [if_pos hcond1] at h; cases h
  · rw [if_neg hcond1] at h
    have hs' : s' = abortEffect s T := (Option.some.inj h).symm
    subst hs'
    exact wf_abortEffect hWF T
      (mem_burned_of_active hWF (isActive_of_not_not hcond1))

theorem wf_step_timeoutAbort {s s' : State} (hWF : WellFormed s)
    {T : TxId} (h : Step s (.timeoutAbort T) s') : WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond1 : (!isActive s T || !isWaiting s T) = true
  · rw [if_pos hcond1] at h; cases h
  · rw [if_neg hcond1] at h
    have hs' : s' = abortEffect s T := (Option.some.inj h).symm
    subst hs'
    exact wf_abortEffect hWF T
      (mem_burned_of_active hWF (isActive_of_not_or hcond1))

theorem wf_step_deadlockAbort {s s' : State} (hWF : WellFormed s)
    {T : TxId} (h : Step s (.deadlockAbort T) s') :
    WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond1 : (!isActive s T || !victimOk s T) = true
  · rw [if_pos hcond1] at h; cases h
  · rw [if_neg hcond1] at h
    have hs' : s' = abortEffect s T := (Option.some.inj h).symm
    subst hs'
    exact wf_abortEffect hWF T
      (mem_burned_of_active hWF (isActive_of_not_or hcond1))

/-- Forgetting an outcome (`clearStatus`) preserves
well-formedness, provided the transaction is not in the
registry (in a `dropOutcome` step its outcome is
committed or aborted, so it is not active). -/
theorem wf_clearStatus {s : State} (hWF : WellFormed s)
    (T : TxId) (hT : T ∉ s.registry) :
    WellFormed (clearStatus s T) := by
  have hCHL : ∀ e ∈ (clearStatus s T).content, ∀ v ∈ e.2,
      isActive (clearStatus s T) v.creator = true →
      lockHolder (clearStatus s T) e.1 = some v.creator := by
    intro e he v hv hact
    have hactS : isActive s v.creator = true := by
      rw [isActive_iff, statusOf_clearStatus] at hact
      rw [isActive_iff]
      by_cases hvc : v.creator = T
      · rw [if_pos hvc] at hact
        exact absurd hact (fun hh => TxStatus.noConfusion hh)
      · rw [if_neg hvc] at hact; exact hact
    exact hWF.creatorHoldsLock e he v hv hactS
  have hDHL : ∀ e ∈ (clearStatus s T).content, ∀ v ∈ e.2,
      v.deleter ≠ 0 →
      isActive (clearStatus s T) v.deleter = true →
      lockHolder (clearStatus s T) e.1 = some v.deleter := by
    intro e he v hv hd0 hact
    have hactS : isActive s v.deleter = true := by
      rw [isActive_iff, statusOf_clearStatus] at hact
      rw [isActive_iff]
      by_cases hvd : v.deleter = T
      · rw [if_pos hvd] at hact
        exact absurd hact (fun hh => TxStatus.noConfusion hh)
      · rw [if_neg hvd] at hact; exact hact
    exact hWF.deleterHoldsLock e he v hv hd0 hactS
  refine ⟨hWF.contentNodup, ?_, hWF.infosNodup, hWF.locksNodup,
    hWF.waitingNodup, hWF.registryNodup, hWF.ticketsNodup,
    hWF.stagedNodup, hWF.chainsNonempty, hWF.creatorNonzero, ?_, ?_,
    ?_, ?_, ?_, hCHL, hDHL, lockedHeadActive_of_holds hCHL hDHL⟩
  · show (akeys (aremove s.status T)).Nodup
    exact nodup_akeys_aremove _ hWF.statusNodup
  · intro e he v hv
    rw [statusOf_clearStatus]
    by_cases hvc : v.creator = T
    · rw [if_pos hvc]
      exact fun hh => TxStatus.noConfusion hh
    · rw [if_neg hvc]; exact hWF.creatorNotAborted e he v hv
  · intro e he v hv
    by_cases h0 : v.deleter = 0
    · exact Or.inl h0
    · right
      rw [statusOf_clearStatus]
      by_cases hvd : v.deleter = T
      · rw [if_pos hvd]
        exact fun hh => TxStatus.noConfusion hh
      · rw [if_neg hvd]
        exact (hWF.deleterNotAborted e he v hv).resolve_left h0
  · rw [statusOf_clearStatus]
    by_cases h0T : (0 : TxId) = T
    · rw [if_pos h0T]
      exact fun hh => TxStatus.noConfusion hh
    · rw [if_neg h0T]; exact hWF.zeroNotActive
  · intro x
    constructor
    · intro hx
      rw [isActive_iff, statusOf_clearStatus]
      by_cases hxx : x = T
      · subst hxx; exact absurd hx hT
      · rw [if_neg hxx]
        exact isActive_iff.mp ((hWF.registryActive x).mp hx)
    · intro hx
      rw [isActive_iff, statusOf_clearStatus] at hx
      by_cases hxx : x = T
      · rw [if_pos hxx] at hx
        exact absurd hx (fun hh => TxStatus.noConfusion hh)
      · rw [if_neg hxx] at hx
        exact (hWF.registryActive x).mpr (isActive_iff.mpr hx)
  · refine ⟨hWF.burnedCoherence.content, ?_, hWF.burnedCoherence.infos,
      hWF.burnedCoherence.locks, hWF.burnedCoherence.waiting,
      hWF.burnedCoherence.registry, hWF.burnedCoherence.roundAborted,
      hWF.burnedCoherence.deferrals⟩
    intro e he
    obtain ⟨a, st'⟩ := e
    have he' : (a, st') ∈ aremove s.status T := he
    exact hWF.burnedCoherence.status _ (mem_aremove.mp he').1

theorem wf_step_dropOutcome {s s' : State} (hWF : WellFormed s)
    {T : TxId} (h : Step s (.dropOutcome T) s') : WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  cases hst : statusOf s T with
  | committed csn =>
    simp only [hst] at h
    have hT : T ∉ s.registry := by
      intro hreg
      have hact : statusOf s T = .active :=
        isActive_iff.mp ((hWF.registryActive T).mp hreg)
      rw [hst] at hact
      exact TxStatus.noConfusion hact
    by_cases hcond : csn ≤ horizon s
    · rw [if_pos hcond] at h
      have hs' : s' = clearStatus s T := (Option.some.inj h).symm
      subst hs'; exact wf_clearStatus hWF T hT
    · rw [if_neg hcond] at h; cases h
  | aborted =>
    simp only [hst] at h
    have hT : T ∉ s.registry := by
      intro hreg
      have hact : statusOf s T = .active :=
        isActive_iff.mp ((hWF.registryActive T).mp hreg)
      rw [hst] at hact
      exact TxStatus.noConfusion hact
    by_cases hcond : (decide (T ∈ s.roundAborted) && s.passComplete
        && deferralsDrained s T) = true
    · rw [if_pos hcond] at h
      have hs' : s' = clearStatus s T := (Option.some.inj h).symm
      subst hs'; exact wf_clearStatus hWF T hT
    · rw [if_neg hcond] at h; cases h
  | active =>
    simp only [hst] at h; cases h
  | unknown =>
    simp only [hst] at h; cases h

theorem wf_step_beginCollectionRound {s s' : State}
    (hWF : WellFormed s) (h : Step s .beginCollectionRound s') :
    WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  have hs' : s' = { s with
      roundAborted := (akeys s.status).filter (fun x =>
        match statusOf s x with
        | .aborted => true
        | _ => false),
      passComplete := false } := (Option.some.inj h).symm
  subst hs'
  refine ⟨hWF.contentNodup, hWF.statusNodup, hWF.infosNodup,
    hWF.locksNodup, hWF.waitingNodup, hWF.registryNodup,
    hWF.ticketsNodup, hWF.stagedNodup, hWF.chainsNonempty,
    hWF.creatorNonzero, hWF.creatorNotAborted, hWF.deleterNotAborted,
    hWF.zeroNotActive, hWF.registryActive, ?_,
    hWF.creatorHoldsLock, hWF.deleterHoldsLock, hWF.lockedHeadActive⟩
  refine ⟨hWF.burnedCoherence.content, hWF.burnedCoherence.status,
    hWF.burnedCoherence.infos, hWF.burnedCoherence.locks,
    hWF.burnedCoherence.waiting, hWF.burnedCoherence.registry, ?_,
    hWF.burnedCoherence.deferrals⟩
  intro x hx
  have hx' : x ∈ (akeys s.status).filter (fun x =>
      match statusOf s x with
      | .aborted => true
      | _ => false) := hx
  obtain ⟨b, hb⟩ := exists_of_mem_akeys (List.mem_filter.mp hx').1
  exact hWF.burnedCoherence.status (x, b) hb

theorem wf_step_completeCollectionPass {s s' : State}
    (hWF : WellFormed s) (h : Step s .completeCollectionPass s') :
    WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  have hs' : s' = { s with passComplete := true } :=
    (Option.some.inj h).symm
  subst hs'
  exact ⟨hWF.contentNodup, hWF.statusNodup, hWF.infosNodup,
    hWF.locksNodup, hWF.waitingNodup, hWF.registryNodup,
    hWF.ticketsNodup, hWF.stagedNodup, hWF.chainsNonempty,
    hWF.creatorNonzero, hWF.creatorNotAborted, hWF.deleterNotAborted,
    hWF.zeroNotActive, hWF.registryActive, hWF.burnedCoherence,
    hWF.creatorHoldsLock, hWF.deleterHoldsLock, hWF.lockedHeadActive⟩

theorem wf_step_recordDeferral {s s' : State} (hWF : WellFormed s)
    {T : TxId} {n : Nat}
    (h : Step s (.recordDeferral T n) s') : WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond : (decide (T ∈ s.roundAborted)
      && decide (n ∈ s.tickets)) = true
  · rw [if_pos hcond] at h
    have hs' : s' = { s with deferrals := s.deferrals ++ [(T, n)] } :=
      (Option.some.inj h).symm
    subst hs'
    refine ⟨hWF.contentNodup, hWF.statusNodup, hWF.infosNodup,
      hWF.locksNodup, hWF.waitingNodup, hWF.registryNodup,
      hWF.ticketsNodup, hWF.stagedNodup, hWF.chainsNonempty,
      hWF.creatorNonzero, hWF.creatorNotAborted,
      hWF.deleterNotAborted, hWF.zeroNotActive, hWF.registryActive,
      ?_, hWF.creatorHoldsLock, hWF.deleterHoldsLock,
      hWF.lockedHeadActive⟩
    refine ⟨hWF.burnedCoherence.content, hWF.burnedCoherence.status,
      hWF.burnedCoherence.infos, hWF.burnedCoherence.locks,
      hWF.burnedCoherence.waiting, hWF.burnedCoherence.registry,
      hWF.burnedCoherence.roundAborted, ?_⟩
    intro e he
    have he' : e ∈ s.deferrals ++ [(T, n)] := he
    rcases List.mem_append.mp he' with he'' | he''
    · exact hWF.burnedCoherence.deferrals e he''
    · have hTeq : e = (T, n) := List.mem_singleton.mp he''
      subst hTeq
      have hTra : T ∈ s.roundAborted := by
        have h1 : decide (T ∈ s.roundAborted) = true := by
          cases hd : decide (T ∈ s.roundAborted) with
          | false => simp [hd] at hcond
          | true => rfl
        exact of_decide_eq_true h1
      exact hWF.burnedCoherence.roundAborted T hTra
  · rw [if_neg hcond] at h; cases h

theorem wf_step_issueTicket {s s' : State} (hWF : WellFormed s)
    {n : Nat} (h : Step s (.issueTicket n) s') : WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond : (decide (n ∉ s.tickets)) = true
  · rw [if_pos hcond] at h
    have hs' : s' = { s with tickets := n :: s.tickets } :=
      (Option.some.inj h).symm
    subst hs'
    refine ⟨hWF.contentNodup, hWF.statusNodup, hWF.infosNodup,
      hWF.locksNodup, hWF.waitingNodup, hWF.registryNodup, ?_,
      hWF.stagedNodup, hWF.chainsNonempty, hWF.creatorNonzero,
      hWF.creatorNotAborted, hWF.deleterNotAborted,
      hWF.zeroNotActive, hWF.registryActive, hWF.burnedCoherence,
      hWF.creatorHoldsLock, hWF.deleterHoldsLock, hWF.lockedHeadActive⟩
    show (n :: s.tickets).Nodup
    exact List.nodup_cons.mpr
      ⟨of_decide_eq_true hcond, hWF.ticketsNodup⟩
  · rw [if_neg hcond] at h; cases h

theorem wf_step_retireTicket {s s' : State} (hWF : WellFormed s)
    {n : Nat} (h : Step s (.retireTicket n) s') : WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond : (decide (n ∈ s.tickets)) = true
  · rw [if_pos hcond] at h
    have hs' : s' = { s with
        tickets := s.tickets.filter (fun m => m != n) } :=
      (Option.some.inj h).symm
    subst hs'
    refine ⟨hWF.contentNodup, hWF.statusNodup, hWF.infosNodup,
      hWF.locksNodup, hWF.waitingNodup, hWF.registryNodup, ?_,
      hWF.stagedNodup, hWF.chainsNonempty, hWF.creatorNonzero,
      hWF.creatorNotAborted, hWF.deleterNotAborted,
      hWF.zeroNotActive, hWF.registryActive, hWF.burnedCoherence,
      hWF.creatorHoldsLock, hWF.deleterHoldsLock, hWF.lockedHeadActive⟩
    show (s.tickets.filter (fun m => m != n)).Nodup
    exact hWF.ticketsNodup.filter _
  · rw [if_neg hcond] at h; cases h

/-- If an `acquire` step's successor is a `grantLock`
state, the granted key was free or already held by the
acquirer before the step: the grant branches of
`nextState`'s `acquire` case are exactly the free-key
grant, the holder's re-grant of its awaited key, and
the fresh grant on a free key. The remaining branches
either do not step or produce a non-`grantLock`
successor whose lock table is unchanged, which the
`grantLock` equation contradicts. -/
theorem lockHolder_of_acquire_grant {s s' : State} {T : TxId}
    {k : Key} (fresh : Bool) (hstep : Step s (.acquire T k) s')
    (hs' : s' = grantLock s T k fresh) :
    lockHolder s k = none ∨ lockHolder s k = some T := by
  unfold Step at hstep
  simp only [nextState] at hstep
  split at hstep
  · cases hstep
  · split at hstep
    · -- `T` waiting: the grant is of the awaited key.
      split at hstep
      · cases hstep
      · split at hstep
        · exact Or.inl ‹lockHolder s k = none›
        · split at hstep
          · have h1 : ∃ u, lockHolder s k = some u ∧ u = T :=
              ⟨_, ‹lockHolder s k = some _›, ‹_ = T›⟩
            obtain ⟨u, hu1, hu2⟩ := h1
            rw [hu2] at hu1
            exact Or.inr hu1
          · cases hstep
    · -- `T` not waiting.
      split at hstep
      · exact Or.inl ‹lockHolder s k = none›
      · split at hstep
        · -- Successor is `s` itself, which `hs'` equates
          -- with a `grantLock` state holding `T` at `k`.
          have h2 : lockHolder s' k = some T := by
            rw [hs', lockHolder_grantLock, if_pos rfl]
          have hss : s' = s := (Option.some.inj hstep).symm
          rw [hss] at h2
          exact Or.inr h2
        · -- Successor only records the wait; its lock
          -- table is `s`'s, held by another ID (the
          -- split hypotheses name it `u`, with `u ≠ T`).
          exfalso
          rename_i _hna _xw _hwe _xh u heq hne
          have h2 : lockHolder s' k = some T := by
            rw [hs', lockHolder_grantLock, if_pos rfl]
          have hss : s' = { s with waiting := aset s.waiting T k } :=
            (Option.some.inj hstep).symm
          rw [hss] at h2
          have h2' : lockHolder s k = some T := h2
          rw [heq] at h2'
          exact hne (Option.some.inj h2')

theorem wf_step_acquire {s s' : State} (hWF : WellFormed s)
    {T : TxId} {k : Key}
    (h : Step s (.acquire T k) s') : WellFormed s' := by
  have hstep : Step s (.acquire T k) s' := h
  have hact : isActive s T = true :=
    isActive_of_updateInfo_step h (fun ha => by simp [nextState, ha])
  have hT : T ∈ s.burned := mem_burned_of_active hWF hact
  unfold Step at h
  simp only [nextState] at h
  split at h
  · cases h
  · split at h
    · -- `T` is waiting: only the awaited key's grant is a step.
      split at h
      · cases h
      · split at h
        · have hs' : s' = grantLock s T k false := (Option.some.inj h).symm
          have hLH := lockHolder_of_acquire_grant false hstep hs'
          subst hs'; exact wf_grantLock hWF T k false hT hLH
        · split at h
          · have hs' : s' = grantLock s T k false := (Option.some.inj h).symm
            have hLH := lockHolder_of_acquire_grant false hstep hs'
            subst hs'; exact wf_grantLock hWF T k false hT hLH
          · cases h
    · -- `T` is not waiting.
      split at h
      · have hs' : s' = grantLock s T k true := (Option.some.inj h).symm
        have hLH := lockHolder_of_acquire_grant true hstep hs'
        subst hs'; exact wf_grantLock hWF T k true hT hLH
      · split at h
        · have hs' : s' = s := (Option.some.inj h).symm
          subst hs'; exact hWF
        · have hs' : s' = { s with waiting := aset s.waiting T k } :=
            (Option.some.inj h).symm
          subst hs'
          refine ⟨hWF.contentNodup, hWF.statusNodup, hWF.infosNodup,
            hWF.locksNodup, ?_, hWF.registryNodup, hWF.ticketsNodup,
            hWF.stagedNodup, hWF.chainsNonempty, hWF.creatorNonzero,
            hWF.creatorNotAborted, hWF.deleterNotAborted,
            hWF.zeroNotActive, hWF.registryActive, ?_,
            hWF.creatorHoldsLock, hWF.deleterHoldsLock,
            hWF.lockedHeadActive⟩
          · show (akeys (aset s.waiting T k)).Nodup
            exact nodup_akeys_aset _ hWF.waitingNodup
          · refine ⟨hWF.burnedCoherence.content,
              hWF.burnedCoherence.status, hWF.burnedCoherence.infos,
              hWF.burnedCoherence.locks, ?_,
              hWF.burnedCoherence.registry,
              hWF.burnedCoherence.roundAborted,
              hWF.burnedCoherence.deferrals⟩
            intro e he
            obtain ⟨a, kk⟩ := e
            have he' : (a, kk) ∈ aset s.waiting T k := he
            rcases (mem_aset hWF.waitingNodup).mp he' with
              ⟨rfl, rfl⟩ | ⟨he'', -⟩
            · exact hT
            · exact hWF.burnedCoherence.waiting _ he''

/-! ### Assembly: preservation over all labels -/

/-- **Well-formedness preservation (S2.1).** Every step
from a well-formed state lands in a well-formed state.
The proof dispatches to the per-label lemmas above, each
of which follows `nextState`'s branch structure. -/
theorem wellFormed_step {s s' : State} (hWF : WellFormed s)
    (l : Label) (h : Step s l s') : WellFormed s' := by
  cases l with
  | begin T => exact wf_step_begin hWF h
  | get T k v => exact wf_step_get hWF h
  | scan T lo hi result => exact wf_step_scan hWF h
  | stage T k v => exact wf_step_stage hWF h
  | stageDelete T k => exact wf_step_stageDelete hWF h
  | acquire T k => exact wf_step_acquire hWF h
  | applyWrite T k => exact wf_step_applyWrite hWF h
  | commit T => exact wf_step_commit hWF h
  | abort T => exact wf_step_abort hWF h
  | timeoutAbort T => exact wf_step_timeoutAbort hWF h
  | deadlockAbort T => exact wf_step_deadlockAbort hWF h
  | dropOutcome T => exact wf_step_dropOutcome hWF h
  | beginCollectionRound => exact wf_step_beginCollectionRound hWF h
  | completeCollectionPass =>
    exact wf_step_completeCollectionPass hWF h
  | recordDeferral T n => exact wf_step_recordDeferral hWF h
  | issueTicket n => exact wf_step_issueTicket hWF h
  | retireTicket n => exact wf_step_retireTicket hWF h

/-- Every state reached by an execution from the initial
state is well-formed. -/
theorem wellFormed_of_execution {ls : List Label} {s : State}
    (h : Execution ls s) : WellFormed s := by
  have key : ∀ (ls : List Label) (s₀ s : State),
      WellFormed s₀ → runFrom s₀ ls = some s → WellFormed s := by
    intro ls
    induction ls with
    | nil =>
      intro s₀ s hWF hr
      have hss : s₀ = s := Option.some.inj hr
      subst hss
      exact hWF
    | cons l ls ih =>
      intro s₀ s hWF hr
      cases hnext : nextState s₀ l with
      | none =>
        simp only [runFrom, hnext] at hr
        cases hr
      | some s₁ =>
        simp only [runFrom, hnext] at hr
        exact ih s₁ s
          (wellFormed_step hWF l (show Step s₀ l s₁ from hnext)) hr
  exact key ls initialState s wellFormed_initial h

/-- Design invariant 4 is a component of well-formedness
(S2.1, as amended): every well-formed state — hence
every state an execution reaches — satisfies it. -/
theorem wellFormed_lockedHeadActive {s : State}
    (hWF : WellFormed s) : LockedHeadActive s :=
  hWF.lockedHeadActive

/-! ### Historical record: invariant 4 falsified the
pre-amendment formalisation; the burned-ID amendment

As first landed, S2.1 proved well-formedness without
design invariant 4 (`LockedHeadActive`, plan §6.1.1):
it was FALSE for the model as then formalised. The
counterexample was kernel-checked: transaction `1`
writes key `7` and commits; its outcome is dropped;
`1` begins again — legal, because `begin`'s freshness
test was state-local (the ID absent from `status`,
`infos` and the registry) and `dropOutcome` erases
exactly that evidence; transaction `2` begins and
acquires key `7`. In the final state the head creator
`1` was active while the lock holder was `2`. The
implementation's allocator is monotone (IDs are never
reused), so this was a gap in the model's
formalisation, not an implementation discrepancy.

Resolution (Ryo's decision, 2026-12-05): `State`
gained the `burned` component — every ID ever begun —
and `begin` consults it (see `Model`). The label list
below is now a NON-execution, kernel-checked: the run
dies at the second `.begin 1`, because `1 ∈ burned`
after its first episode and `dropOutcome` does not
erase `burned`. Invariant 4 is a component of
`WellFormed` and holds of every reachable state
(`wellFormed_lockedHeadActive`); S2.2's lock lemmas
may rely on it across `dropOutcome`/`begin`
boundaries. -/

/-- The pre-amendment counterexample label list is a
non-execution under the amended model: the run dies
at the second `.begin 1`. -/
theorem lockedHeadActive_counterexample_historical :
    runFrom initialState
      [.begin 1, .acquire 1 7, .stage 1 7 ⟨#[65]⟩,
       .applyWrite 1 7, .commit 1, .dropOutcome 1, .begin 1,
       .begin 2, .acquire 2 7] = none := rfl

end Model
