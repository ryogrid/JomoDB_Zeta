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
    locked head) is NOT included — it is not preserved by
    the model as formalised.** See the blocker record at the
    end of this module: `begin`'s freshness test is
    state-local (no entry in `status`/`infos`/`registry`),
    and `dropOutcome` erases precisely that evidence, so a
    dropped ID can begin a second episode while its first
    episode's versions are still in the chains. The
    implementation's allocator is monotone (IDs are never
    reused), so this is a formalisation gap in the model,
    not an implementation discrepancy; closing it needs a
    model decision (e.g. `begin` requiring the ID to be
    unnamed in every chain, or a burned-ID component in
    `State`) that is above this task's pay grade. The
    counterexample execution is pinned below
    (`lockedHeadActive_counterexample`), kernel-checked.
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

/-! ### The well-formedness predicate (plan §6.1.1)

The components are grouped as in the module header:
representation sanity first, then the state shadows of
design invariants 1–2, then registry coherence. Design
invariant 4 is deliberately absent — see the blocker
record at the end of the module. -/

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
    (hf : (akeys (f (infoOf s T)).staged).Nodup) :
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

theorem wf_step_get {s s' : State} (hWF : WellFormed s)
    {T : TxId} {k : Key} {v : Option Value}
    (h : Step s (.get T k v) s') : WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  split at h
  · have hs' : s' = updateInfo s T
        (fun i => { i with opCount := i.opCount + 1 }) :=
      (Option.some.inj h).symm
    subst hs'
    exact wf_updateInfo hWF T _ (infoOf_staged_nodup hWF.stagedNodup T)
  · cases h

theorem wf_step_scan {s s' : State} (hWF : WellFormed s)
    {T : TxId} {lo hi : Key} {result : List (Key × Value)}
    (h : Step s (.scan T lo hi result) s') : WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  split at h
  · have hs' : s' = updateInfo s T
        (fun i => { i with opCount := i.opCount + 1 }) :=
      (Option.some.inj h).symm
    subst hs'
    exact wf_updateInfo hWF T _ (infoOf_staged_nodup hWF.stagedNodup T)
  · cases h

theorem wf_step_stage {s s' : State} (hWF : WellFormed s)
    {T : TxId} {k : Key} {v : Value}
    (h : Step s (.stage T k v) s') : WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  split at h
  · have hs' : s' = updateInfo s T (fun i => { i with
        staged := aset i.staged k (some v),
        opCount := i.opCount + 1 }) :=
      (Option.some.inj h).symm
    subst hs'
    refine wf_updateInfo hWF T _ ?_
    exact nodup_akeys_aset _ (infoOf_staged_nodup hWF.stagedNodup T)
  · cases h

theorem wf_step_stageDelete {s s' : State} (hWF : WellFormed s)
    {T : TxId} {k : Key}
    (h : Step s (.stageDelete T k) s') : WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  split at h
  · have hs' : s' = updateInfo s T (fun i => { i with
        staged := aset i.staged k none,
        opCount := i.opCount + 1 }) :=
      (Option.some.inj h).symm
    subst hs'
    refine wf_updateInfo hWF T _ ?_
    exact nodup_akeys_aset _ (infoOf_staged_nodup hWF.stagedNodup T)
  · cases h

theorem wf_step_begin {s s' : State} (hWF : WellFormed s)
    {T : TxId} (h : Step s (.begin T) s') : WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond : T ≠ 0 ∧ T ∉ akeys s.status ∧ T ∉ akeys s.infos
      ∧ T ∉ s.registry ∧ s.registry.length < 1000
  · rw [if_pos hcond] at h
    obtain ⟨hT0, -, -, hTreg, -⟩ := hcond
    have hs' : s' = setInfo
        (setStatus { s with registry := T :: s.registry } T .active)
        T ⟨s.commitSeq, [], 0, 0, 0⟩ := (Option.some.inj h).symm
    subst hs'
    have hso : ∀ x, statusOf (setInfo
        (setStatus { s with registry := T :: s.registry } T .active)
        T ⟨s.commitSeq, [], 0, 0, 0⟩) x =
        if x = T then TxStatus.active else statusOf s x := by
      intro x
      rw [statusOf_setInfo, statusOf_setStatus]
      by_cases hx : x = T
      · simp [hx]
      · have hproj : statusOf { s with registry := T :: s.registry } x =
            statusOf s x := rfl
        rw [if_neg hx, if_neg hx, hproj]
    refine ⟨hWF.contentNodup, ?_, ?_, hWF.locksNodup,
      hWF.waitingNodup, ?_, hWF.ticketsNodup, ?_,
      hWF.chainsNonempty, hWF.creatorNonzero, ?_, ?_, ?_, ?_⟩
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
          (setStatus { s with registry := T :: s.registry } T .active)
          T ⟨s.commitSeq, [], 0, 0, 0⟩) x = isActive s x := by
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
  · rw [if_neg hcond] at h
    cases h

/-- Granting a lock (fresh or as the awaited grant) preserves
well-formedness: the lock table gains one `aset`, the wait
is cleared by `aremove`, and a fresh grant only bumps a
counter in `infos`. -/
theorem wf_grantLock {s : State} (hWF : WellFormed s) (T : TxId)
    (k : Key) (fresh : Bool) :
    WellFormed (grantLock s T k fresh) := by
  cases fresh with
  | false =>
    refine ⟨hWF.contentNodup, hWF.statusNodup, hWF.infosNodup, ?_,
      ?_, hWF.registryNodup, hWF.ticketsNodup, hWF.stagedNodup,
      hWF.chainsNonempty, hWF.creatorNonzero, hWF.creatorNotAborted,
      hWF.deleterNotAborted, hWF.zeroNotActive, hWF.registryActive⟩
    · show (akeys (aset s.locks k T)).Nodup
      exact nodup_akeys_aset _ hWF.locksNodup
    · show (akeys (aremove s.waiting T)).Nodup
      exact nodup_akeys_aremove _ hWF.waitingNodup
  | true =>
    refine ⟨hWF.contentNodup, hWF.statusNodup, ?_, ?_,
      ?_, hWF.registryNodup, hWF.ticketsNodup, ?_,
      hWF.chainsNonempty, hWF.creatorNonzero, hWF.creatorNotAborted,
      hWF.deleterNotAborted, hWF.zeroNotActive, hWF.registryActive⟩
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
zero or non-aborted deleter) preserves well-formedness. -/
theorem wf_setChain {s : State} (hWF : WellFormed s) (k : Key)
    (ch : List Version) (hne : ch ≠ [])
    (hcr : ∀ v ∈ ch, v.creator ≠ 0)
    (hcna : ∀ v ∈ ch, statusOf s v.creator ≠ TxStatus.aborted)
    (hdna : ∀ v ∈ ch, v.deleter = 0 ∨
      statusOf s v.deleter ≠ TxStatus.aborted) :
    WellFormed (setChain s k ch) := by
  rw [setChain_eq_aset s k ch hne]
  refine ⟨?_, hWF.statusNodup, hWF.infosNodup, hWF.locksNodup,
    hWF.waitingNodup, hWF.registryNodup, hWF.ticketsNodup,
    hWF.stagedNodup, ?_, ?_, ?_, ?_, hWF.zeroNotActive,
    hWF.registryActive⟩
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

/-- Consuming a staged entry (the bookkeeping half of
`applyWrite`) preserves well-formedness. -/
theorem wf_consumeStaged {s : State} (hWF : WellFormed s)
    (T : TxId) (k : Key) : WellFormed (consumeStaged s T k) := by
  unfold consumeStaged
  refine wf_updateInfo hWF T _ ?_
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
  cases hst : alookup (infoOf s T).staged k with
  | none =>
    simp only [hst] at h; cases h
  | some sv =>
    simp only [hst] at h
    by_cases hcond2 : lockHolder s k ≠ some T
    · rw [if_pos hcond2] at h; cases h
    rw [if_neg hcond2] at h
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
        refine wf_consumeStaged (wf_setChain hWF k _ ?_ ?_ ?_ ?_) T k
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
    | none =>
      dsimp only at h
      cases hch : chainOf s k with
      | nil =>
        simp only [hch] at h
        have hs' : s' = consumeStaged s T k := (Option.some.inj h).symm
        subst hs'; exact wf_consumeStaged hWF T k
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
          refine wf_consumeStaged (wf_setChain hWF k _ ?_ ?_ ?_ ?_) T k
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
  refine ⟨hsub.nodup hWF.contentNodup, hWF.statusNodup,
    hWF.infosNodup, hWF.locksNodup, hWF.waitingNodup,
    hWF.registryNodup, hWF.ticketsNodup, hWF.stagedNodup, ?_, ?_,
    ?_, ?_, hWF.zeroNotActive, hWF.registryActive⟩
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

/-- Terminal bookkeeping preserves well-formedness,
provided the recorded outcome is not `active`, and no
version in the (already undone, if aborting) state would
name `T` as creator — or as a nonzero deleter — against
an `aborted` outcome. -/
theorem wf_terminate_gen {s : State} (hWF : WellFormed s)
    (T : TxId) (st : TxStatus) (hsta : st ≠ TxStatus.active)
    (hT : ∀ e ∈ s.content, ∀ v ∈ e.2,
      (v.creator = T → st ≠ TxStatus.aborted) ∧
      (v.deleter ≠ 0 → v.deleter = T → st ≠ TxStatus.aborted)) :
    WellFormed (terminate s T st) := by
  refine ⟨hWF.contentNodup, ?_, ?_, ?_, ?_, ?_, hWF.ticketsNodup,
    ?_, hWF.chainsNonempty, hWF.creatorNonzero, ?_, ?_, ?_, ?_⟩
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
     hWF.registryActive⟩
  refine wf_terminate_gen hWF' T (.committed (s.commitSeq + 1))
    (fun hh => TxStatus.noConfusion hh) ?_
  intro e he v hv
  exact ⟨fun _ hh => TxStatus.noConfusion hh,
    fun _ _ hh => TxStatus.noConfusion hh⟩

/-- The whole abort effect (undo, then terminal
bookkeeping with outcome `aborted`) preserves
well-formedness: after undo, no surviving version names
the aborting transaction as creator or nonzero deleter. -/
theorem wf_abortEffect {s : State} (hWF : WellFormed s)
    (T : TxId) : WellFormed (abortEffect s T) := by
  have hE := wf_eraseTxEffects hWF T
  have hT : ∀ e ∈ (eraseTxEffects s T).content, ∀ v ∈ e.2,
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
  exact wf_terminate_gen hE T .aborted
    (fun hh => TxStatus.noConfusion hh) hT

theorem wf_step_abort {s s' : State} (hWF : WellFormed s)
    {T : TxId} (h : Step s (.abort T) s') : WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond1 : (!isActive s T) = true
  · rw [if_pos hcond1] at h; cases h
  · rw [if_neg hcond1] at h
    have hs' : s' = abortEffect s T := (Option.some.inj h).symm
    subst hs'; exact wf_abortEffect hWF T

theorem wf_step_timeoutAbort {s s' : State} (hWF : WellFormed s)
    {T : TxId} (h : Step s (.timeoutAbort T) s') : WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond1 : (!isActive s T || !isWaiting s T) = true
  · rw [if_pos hcond1] at h; cases h
  · rw [if_neg hcond1] at h
    have hs' : s' = abortEffect s T := (Option.some.inj h).symm
    subst hs'; exact wf_abortEffect hWF T

theorem wf_step_deadlockAbort {s s' : State} (hWF : WellFormed s)
    {T : TxId} (h : Step s (.deadlockAbort T) s') :
    WellFormed s' := by
  unfold Step at h
  simp only [nextState] at h
  by_cases hcond1 : (!isActive s T || !victimOk s T) = true
  · rw [if_pos hcond1] at h; cases h
  · rw [if_neg hcond1] at h
    have hs' : s' = abortEffect s T := (Option.some.inj h).symm
    subst hs'; exact wf_abortEffect hWF T

/-- Forgetting an outcome (`clearStatus`) preserves
well-formedness, provided the transaction is not in the
registry (in a `dropOutcome` step its outcome is
committed or aborted, so it is not active). -/
theorem wf_clearStatus {s : State} (hWF : WellFormed s)
    (T : TxId) (hT : T ∉ s.registry) :
    WellFormed (clearStatus s T) := by
  refine ⟨hWF.contentNodup, ?_, hWF.infosNodup, hWF.locksNodup,
    hWF.waitingNodup, hWF.registryNodup, hWF.ticketsNodup,
    hWF.stagedNodup, hWF.chainsNonempty, hWF.creatorNonzero, ?_, ?_,
    ?_, ?_⟩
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
  exact ⟨hWF.contentNodup, hWF.statusNodup, hWF.infosNodup,
    hWF.locksNodup, hWF.waitingNodup, hWF.registryNodup,
    hWF.ticketsNodup, hWF.stagedNodup, hWF.chainsNonempty,
    hWF.creatorNonzero, hWF.creatorNotAborted, hWF.deleterNotAborted,
    hWF.zeroNotActive, hWF.registryActive⟩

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
    hWF.zeroNotActive, hWF.registryActive⟩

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
    exact ⟨hWF.contentNodup, hWF.statusNodup, hWF.infosNodup,
      hWF.locksNodup, hWF.waitingNodup, hWF.registryNodup,
      hWF.ticketsNodup, hWF.stagedNodup, hWF.chainsNonempty,
      hWF.creatorNonzero, hWF.creatorNotAborted,
      hWF.deleterNotAborted, hWF.zeroNotActive, hWF.registryActive⟩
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
      hWF.zeroNotActive, hWF.registryActive⟩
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
      hWF.zeroNotActive, hWF.registryActive⟩
    show (s.tickets.filter (fun m => m != n)).Nodup
    exact hWF.ticketsNodup.filter _
  · rw [if_neg hcond] at h; cases h

theorem wf_step_acquire {s s' : State} (hWF : WellFormed s)
    {T : TxId} {k : Key}
    (h : Step s (.acquire T k) s') : WellFormed s' := by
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
          subst hs'; exact wf_grantLock hWF T k false
        · split at h
          · have hs' : s' = grantLock s T k false := (Option.some.inj h).symm
            subst hs'; exact wf_grantLock hWF T k false
          · cases h
    · -- `T` is not waiting.
      split at h
      · have hs' : s' = grantLock s T k true := (Option.some.inj h).symm
        subst hs'; exact wf_grantLock hWF T k true
      · split at h
        · have hs' : s' = s := (Option.some.inj h).symm
          subst hs'; exact hWF
        · have hs' : s' = { s with waiting := aset s.waiting T k } :=
            (Option.some.inj h).symm
          subst hs'
          refine { hWF with waitingNodup := ?_ }
          show (akeys (aset s.waiting T k)).Nodup
          exact nodup_akeys_aset _ hWF.waitingNodup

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

/-! ### Blocker record: design invariant 4 is not
preserved by the model as formalised

Design `01` §9 invariant 4 says, in substance, that at a
locked chain head, the head version's creator (and its
deleter, if any), when active, is the lock holder.
`LockedHeadActive` states it verbatim over the model.
It is **not** a theorem of the model: the execution
below is a genuine execution (kernel-checked) whose
final state is well-formed but violates it. Root cause:
`begin`'s freshness test is state-local (the ID must be
absent from `status`, `infos` and the registry), and
`dropOutcome` erases exactly that evidence, so a dropped
ID can begin a second episode while its first episode's
versions still sit at a chain head — here the re-begun
transaction `1` is the active head creator of key `7`
while transaction `2` holds the lock. The
implementation's allocator is monotone (IDs are never
reused), so this is a gap in the model's formalisation,
not an implementation discrepancy. Closing it needs a
model decision above S2.1 (e.g. `begin` requiring the ID
to be unnamed in every chain, or a burned-ID component
in `State`); until then, S2.2's lock lemmas must not
rely on invariant 4 across `dropOutcome`/`begin`
boundaries. -/

/-- Design invariant 4, verbatim: at a locked head, an
active head creator — or an active nonzero head deleter
— is the lock holder. -/
def LockedHeadActive (s : State) : Prop :=
  ∀ (k : Key) (h : TxId), lockHolder s k = some h →
    ∀ v, (chainOf s k).head? = some v →
      (isActive s v.creator = true → v.creator = h) ∧
      (v.deleter ≠ 0 → isActive s v.deleter = true → v.deleter = h)

/-- The pinned counterexample: transaction `1` writes
key `7` and commits; its outcome is dropped; `1` begins
again (legal, since the drop erased its records);
transaction `2` begins and acquires key `7`. In the
final state the head creator `1` is active but the lock
holder is `2`. All state facts are kernel computations
over the execution. -/
theorem lockedHeadActive_counterexample :
    ∃ s, Execution
        [.begin 1, .acquire 1 7, .stage 1 7 ⟨#[65]⟩,
         .applyWrite 1 7, .commit 1, .dropOutcome 1, .begin 1,
         .begin 2, .acquire 2 7] s ∧
      WellFormed s ∧ ¬ LockedHeadActive s := by
  have hex : ∃ s, Execution
      [.begin 1, .acquire 1 7, .stage 1 7 ⟨#[65]⟩,
       .applyWrite 1 7, .commit 1, .dropOutcome 1, .begin 1,
       .begin 2, .acquire 2 7] s := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := hex
  refine ⟨s, hs, wellFormed_of_execution hs, ?_⟩
  intro hL
  have hlock : lockHolder s 7 = some 2 := by
    have hmap : (runFrom initialState
        [.begin 1, .acquire 1 7, .stage 1 7 ⟨#[65]⟩,
         .applyWrite 1 7, .commit 1, .dropOutcome 1, .begin 1,
         .begin 2, .acquire 2 7]).map (fun st => lockHolder st 7)
        = some (some 2) := rfl
    rw [hs] at hmap
    exact Option.some.inj hmap
  have hhead : (chainOf s 7).head? = some ⟨1, 0, ⟨#[65]⟩⟩ := by
    have hmap : (runFrom initialState
        [.begin 1, .acquire 1 7, .stage 1 7 ⟨#[65]⟩,
         .applyWrite 1 7, .commit 1, .dropOutcome 1, .begin 1,
         .begin 2, .acquire 2 7]).map
        (fun st => (chainOf st 7).head?)
        = some (some ⟨1, 0, ⟨#[65]⟩⟩) := rfl
    rw [hs] at hmap
    exact Option.some.inj hmap
  have hact : isActive s 1 = true := by
    have hmap : (runFrom initialState
        [.begin 1, .acquire 1 7, .stage 1 7 ⟨#[65]⟩,
         .applyWrite 1 7, .commit 1, .dropOutcome 1, .begin 1,
         .begin 2, .acquire 2 7]).map (fun st => isActive st 1)
        = some true := rfl
    rw [hs] at hmap
    exact Option.some.inj hmap
  have hcontra := (hL 7 2 hlock ⟨1, 0, ⟨#[65]⟩⟩ hhead).1 hact
  exact absurd hcontra (by decide)

end Model
