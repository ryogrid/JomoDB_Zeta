/-
  Visibility — visibility = `stateAt` (PROOF-PLAN.md §6.1.3,
  TODO-PROOF.md S2.3).

  Three groups of results about the §3.2 visibility function
  (`Model.visibleVersion`, with `Model.readKey` /
  `Model.scanResult` built on it):

  1. **Labels are the function.** A `get`/`scan` step is
     enabled only when the label's observation equals
     `readKey`/`scanResult` of the pre-state — read
     correctness is forced by the step function, not assumed
     (the `NoDirtyReads` pattern of plan §3.1).

  2. **`stateAt` and the read-your-writes decomposition.**
     `stateAt s snap` is the content a *bystander* reads at
     snapshot bound `snap`: the §3.2 walk with reader `0`
     (the genesis sentinel — no version is its own, and the
     hoisted self-deleter test can never fire for it). This
     is the "fold of committed versions with `csn' ≤ snap`"
     of §6.1.3, and it is definitionally the `contentAt`
     that `Proofs/P2Statement.lean` already uses
     (`contentAt_eq_stateAt` below).
     A transaction's own read decomposes exactly: the staged
     overlay wins; failing that, if the walk reaches a
     version the reader itself created or delete-marked,
     that version decides (an own version is never skipped:
     the creator test passes for its creator, the hoisted
     self-deleter test stops on its deleter); on chains the
     reader never touched, the read is exactly `stateAt` at
     the reader's snapshot (`readKey_decomp`,
     `readKey_eq_stateAtKey`).

     The decomposition carries one side hypothesis,
     `creatorCommittedLE s.status (snapshotOf s T) 0 = true`:
     the genesis creator `0` must pass the bystander's
     creator test. It holds whenever `0` has no status entry
     (`statusOfL status 0 = .unknown`), which is every
     reachable state — `begin` requires a nonzero ID, so no
     step ever records an outcome for `0`.

  3. **Anchor agreement.** `P1.walkChain` (the version-
     valued replay walk of `Proofs/P1Statement.lean`) stops
     at exactly the version `visibleVersion` stops at:
     `walkChain`'s anchor id corresponds, under any choice
     of values for the creation events, to the version whose
     value `visibleVersion` returns in the visible case, and
     to the tombstone version in the absent case
     (`walkChain_visibleVersion_agree` and its corollaries,
     including the `P1.mkRead` form). The further invariant
     that the replay's id chains mirror the state's chains
     along an execution is S3.2's, not this module's.

  No `sorry` anywhere; the headline theorems are registered
  in `Proofs/AxiomAudit.lean`.
-/

import Proofs.P1Statement
import Proofs.P2Statement

namespace Model

/-! ### The bystander creator test

`creatorVisible`'s status-driven part, with the reader's
identity removed: a creator *counts* at bound `snap` iff it
is `unknown` (committed at 0) or committed with
`csn ≤ snap`. -/

/-- The reader-independent part of the §3.2 creator test:
creator `x` counts at snapshot bound `snap` iff its outcome
is `unknown` or `committed csn` with `csn ≤ snap`. -/
def creatorCommittedLE (status : List (TxId × TxStatus)) (snap : Nat)
    (x : TxId) : Bool :=
  match statusOfL status x with
  | .unknown => true
  | .committed csn => csn ≤ snap
  | _ => false

/-- The creator test is "is the reader, or counts at the
bound". -/
theorem creatorVisible_eq (status : List (TxId × TxStatus))
    (snap self x : TxId) :
    creatorVisible status snap self x =
      (decide (x = self) || creatorCommittedLE status snap x) := by
  unfold creatorVisible creatorCommittedLE
  by_cases h : x = self
  · subst h
    rw [if_pos rfl]
    simp
  · rw [if_neg h]
    have hd : decide (x = self) = false := by simp [h]
    rw [hd, Bool.false_or]
    rfl

/-- The genesis creator passes the bystander test whenever
it has no status entry (every reachable state). -/
theorem creatorCommittedLE_of_statusOfL (status : List (TxId × TxStatus))
    (snap : Nat) (h : statusOfL status 0 = .unknown) :
    creatorCommittedLE status snap 0 = true := by
  unfold creatorCommittedLE
  rw [h]

/-- On a creator other than the reader itself, the creator
test is reader-independent — provided the genesis creator
passes for the bystander (the `hgen` hypothesis of this
module). -/
theorem creatorVisible_congr_of_ne (status : List (TxId × TxStatus))
    (snap : Nat) {T : TxId}
    (hgen : creatorCommittedLE status snap 0 = true)
    {x : TxId} (hx : x ≠ T) :
    creatorVisible status snap T x =
      creatorVisible status snap 0 x := by
  rw [creatorVisible_eq, creatorVisible_eq]
  by_cases hx0 : x = 0
  · subst hx0
    simp [hgen]
  · simp [hx, hx0]

/-! ### The version-valued walk

`visibleVersion` with the anchor retained: the walk returns
the version it stopped at and whether that version was the
reader's answer (`true`) or stopped the walk *absent* — the
reader's own delete mark, or an applying deleter mark
(`false`). `none` means the walk exhausted the chain. -/

/-- The §3.2 walk returning its anchor version. -/
def walkV (status : List (TxId × TxStatus)) (snap : Nat) (self : TxId) :
    List Version → Option (Version × Bool)
  | [] => none
  | v :: rest =>
    if v.deleter ≠ 0 ∧ v.deleter = self then some (v, false)
    else if creatorVisible status snap self v.creator then
      if v.deleter = 0 then some (v, true)
      else if deleterApplies status snap v.deleter then some (v, false)
      else some (v, true)
    else walkV status snap self rest

/-- `visibleVersion` is the value projection of `walkV`:
the anchor's value when the anchor stood, `none` when it
stopped the walk absent or the chain was exhausted. -/
theorem visibleVersion_eq_walkV (status : List (TxId × TxStatus))
    (snap self : TxId) :
    ∀ ch : List Version, visibleVersion status snap self ch =
      match walkV status snap self ch with
      | some (v, true) => some v.value
      | _ => none := by
  intro ch
  induction ch with
  | nil => rfl
  | cons v rest ih =>
    simp only [visibleVersion, walkV]
    by_cases h1 : v.deleter ≠ 0 ∧ v.deleter = self
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : creatorVisible status snap self v.creator = true
      · rw [if_pos h2, if_pos h2]
        by_cases h3 : v.deleter = 0
        · rw [if_pos h3, if_pos h3]
        · rw [if_neg h3, if_neg h3]
          by_cases h4 : deleterApplies status snap v.deleter = true
          · rw [if_pos h4, if_pos h4]
          · rw [if_neg h4, if_neg h4]
      · have h2' : ¬ (creatorVisible status snap self v.creator = true) := h2
        rw [if_neg h2', if_neg h2', ih]

/-! ### Skipping and congruence

The walk *skips* a version when neither stop condition
fires: the self-deleter test does not apply and the creator
test fails. On a prefix of versions the reader never
touched, the reader's walk and the bystander's walk proceed
in lockstep (the creator tests agree, by
`creatorVisible_congr_of_ne`, and neither self-deleter test
can fire). -/

/-- Does the walk skip `v` — neither the self-deleter test
nor a passing creator test stops it there? -/
def walkSkips (status : List (TxId × TxStatus)) (snap self : TxId)
    (v : Version) : Bool :=
  decide (¬ (v.deleter ≠ 0 ∧ v.deleter = self)) &&
    !creatorVisible status snap self v.creator

/-- A prefix of skipped versions is transparent to the
walk. -/
theorem walkV_append_of_forall_skips (status : List (TxId × TxStatus))
    (snap self : TxId) :
    ∀ (pre rest : List Version),
      (∀ v ∈ pre, walkSkips status snap self v = true) →
      walkV status snap self (pre ++ rest) =
        walkV status snap self rest := by
  intro pre
  induction pre with
  | nil => intro rest _; rfl
  | cons v pre ih =>
    intro rest hskip
    have hv : walkSkips status snap self v = true := hskip v (by simp)
    have hpre : ∀ u ∈ pre, walkSkips status snap self u = true :=
      fun u hu => hskip u (by simp [hu])
    simp only [walkSkips, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨hnsd, hncv⟩ := hv
    have hcv : creatorVisible status snap self v.creator = false := by
      cases hb : creatorVisible status snap self v.creator with
      | false => rfl
      | true => simp [hb] at hncv
    have hnc : ¬ (creatorVisible status snap self v.creator = true) := by
      rw [hcv]; simp
    simp only [List.cons_append, walkV]
    rw [if_neg hnsd, if_neg hnc]
    exact ih rest hpre

/-- **Lockstep on an untouched prefix.** Splitting the
chain at any point after a prefix of versions the reader
`T` never created or delete-marked: if the reader's walk
skips the whole prefix it continues into the rest of the
chain; if it stops inside the prefix, it stops exactly
where the bystander's walk over the whole chain stops. -/
theorem walkV_append_congr (status : List (TxId × TxStatus))
    (snap : Nat) {T : TxId}
    (hgen : creatorCommittedLE status snap 0 = true) :
    ∀ (pre rest : List Version),
      (∀ v ∈ pre, v.creator ≠ T ∧ v.deleter ≠ T) →
      walkV status snap T (pre ++ rest) =
        if pre.all (fun u => !creatorVisible status snap T u.creator)
        then walkV status snap T rest
        else walkV status snap 0 (pre ++ rest) := by
  intro pre
  induction pre with
  | nil => intro rest _; rfl
  | cons v pre ih =>
    intro rest hunt
    have hv : v.creator ≠ T ∧ v.deleter ≠ T := hunt v (by simp)
    have hpre : ∀ u ∈ pre, u.creator ≠ T ∧ u.deleter ≠ T :=
      fun u hu => hunt u (by simp [hu])
    have hsdT : ¬ (v.deleter ≠ 0 ∧ v.deleter = T) :=
      fun h => hv.2 h.2
    have hsd0 : ¬ (v.deleter ≠ 0 ∧ v.deleter = 0) :=
      fun h => h.1 h.2
    have hcc : creatorVisible status snap T v.creator =
        creatorVisible status snap 0 v.creator :=
      creatorVisible_congr_of_ne status snap hgen hv.1
    simp only [List.cons_append]
    by_cases hc : creatorVisible status snap T v.creator = true
    · -- The walk stops at `v` for both readers.
      have hc0 : creatorVisible status snap 0 v.creator = true := hcc ▸ hc
      have hall : ((v :: pre).all
          (fun u => !creatorVisible status snap T u.creator)) = false := by
        simp [List.all_cons, hc]
      rw [if_neg (by simp [hall])]
      simp only [walkV]
      rw [if_neg hsdT, if_neg hsd0, if_pos hc, if_pos hc0]
    · -- The walk skips `v` for both readers; recurse.
      have hcF : creatorVisible status snap T v.creator = false := by
        cases hb : creatorVisible status snap T v.creator with
        | false => rfl
        | true => exact absurd hb hc
      have hc0 : creatorVisible status snap 0 v.creator = false :=
        hcc ▸ hcF
      have hnc : ¬ (creatorVisible status snap T v.creator = true) := hc
      have hnc0 : ¬ (creatorVisible status snap 0 v.creator = true) :=
        fun h => hc (hcc ▸ h)
      simp only [walkV]
      rw [if_neg hsdT, if_neg hsd0, if_neg hnc, if_neg hnc0]
      have hall : ((v :: pre).all
            (fun u => !creatorVisible status snap T u.creator))
          = pre.all (fun u => !creatorVisible status snap T u.creator) := by
        simp [List.all_cons, hcF]
      rw [hall]
      exact ih rest hpre

/-- On a chain the reader never touched, the reader's walk
and the bystander's walk agree outright. -/
theorem walkV_self_eq_zero_of_untouched (status : List (TxId × TxStatus))
    (snap : Nat) {T : TxId}
    (hgen : creatorCommittedLE status snap 0 = true)
    (chain : List Version)
    (hunt : ∀ v ∈ chain, v.creator ≠ T ∧ v.deleter ≠ T) :
    walkV status snap T chain = walkV status snap 0 chain := by
  have h := walkV_append_congr status snap hgen chain [] hunt
  rw [List.append_nil] at h
  by_cases hall : chain.all (fun u => !creatorVisible status snap T u.creator) = true
  · rw [h, if_pos hall]
    -- Both walks exhaust the chain: the bystander's skips
    -- are the reader's (creator tests agree on untouched
    -- versions, and its self-deleter test never fires).
    have hskip0 : ∀ v ∈ chain, walkSkips status snap 0 v = true := by
      intro v hv
      have hvc : (!creatorVisible status snap T v.creator) = true :=
        List.all_eq_true.mp hall v hv
      have hcv0 : creatorVisible status snap 0 v.creator = false := by
        have hcc := creatorVisible_congr_of_ne status snap hgen (hunt v hv).1
        cases hb : creatorVisible status snap T v.creator with
        | false => exact hcc ▸ hb
        | true => simp [hb] at hvc
      simp only [walkSkips, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun hh => hh.1 hh.2, by simp [hcv0]⟩
    have h0 := walkV_append_of_forall_skips status snap 0 chain [] hskip0
    rw [List.append_nil] at h0
    calc walkV status snap T ([] : List Version) = none := rfl
      _ = walkV status snap 0 ([] : List Version) := rfl
      _ = walkV status snap 0 chain := h0.symm
  · rw [h, if_neg hall]

/-- The value-level form of the untouched-chain agreement:
on such a chain, `visibleVersion` for reader `T` is the
bystander reading. -/
theorem visibleVersion_self_eq_zero_of_untouched
    (status : List (TxId × TxStatus)) (snap : Nat) {T : TxId}
    (hgen : creatorCommittedLE status snap 0 = true)
    (chain : List Version)
    (hunt : ∀ v ∈ chain, v.creator ≠ T ∧ v.deleter ≠ T) :
    visibleVersion status snap T chain =
      visibleVersion status snap 0 chain := by
  rw [visibleVersion_eq_walkV, visibleVersion_eq_walkV,
    walkV_self_eq_zero_of_untouched status snap hgen chain hunt]

/-- **An own version always stops the walk.** A version
the reader created passes its creator test; a version the
reader delete-marked triggers the hoisted self-deleter
test. So the walk over `v :: post` is decided by `v`
alone. -/
theorem walkV_own (status : List (TxId × TxStatus)) (snap : Nat)
    {T : TxId} (hT : T ≠ 0) (v : Version) (post : List Version)
    (hown : v.creator = T ∨ v.deleter = T) :
    walkV status snap T (v :: post) = walkV status snap T [v] := by
  simp only [walkV]
  rcases hown with hc | hd
  · by_cases hsd : v.deleter ≠ 0 ∧ v.deleter = T
    · rw [if_pos hsd, if_pos hsd]
    · rw [if_neg hsd, if_neg hsd]
      have hcv : creatorVisible status snap T v.creator = true := by
        rw [hc]
        simp [creatorVisible]
      rw [if_pos hcv, if_pos hcv]
  · have hsd : v.deleter ≠ 0 ∧ v.deleter = T := ⟨by rw [hd]; exact hT, hd⟩
    rw [if_pos hsd, if_pos hsd]

end Model

namespace Model

/-! ### Splitting a chain at the reader's first own version -/

/-- Split a chain into the prefix of versions the reader
`T` never created or delete-marked, and the first own
version, if any. -/
def splitOwn (T : TxId) : List Version → List Version × Option Version
  | [] => ([], none)
  | v :: rest =>
    if v.creator = T ∨ v.deleter = T then ([], some v)
    else match splitOwn T rest with
      | (pre, o) => (v :: pre, o)

/-- The specification of `splitOwn`: the prefix is
untouched; in the `none` case it is the whole chain; in
the `some` case the split version is the reader's own and
the chain is prefix ++ version ++ rest. -/
theorem splitOwn_spec (T : TxId) :
    ∀ (chain : List Version) (pre : List Version) (o : Option Version),
      splitOwn T chain = (pre, o) →
      (∀ v ∈ pre, v.creator ≠ T ∧ v.deleter ≠ T) ∧
      match o with
      | none => chain = pre
      | some v => (v.creator = T ∨ v.deleter = T) ∧
          ∃ post, chain = pre ++ v :: post := by
  intro chain
  induction chain with
  | nil =>
    intro pre o h
    simp only [splitOwn] at h
    injection h with h1 h2
    subst h1; subst h2
    exact ⟨fun v hv => by simp at hv, rfl⟩
  | cons v rest ih =>
    intro pre o h
    simp only [splitOwn] at h
    by_cases hown : v.creator = T ∨ v.deleter = T
    · rw [if_pos hown] at h
      injection h with h1 h2
      subst h1; subst h2
      exact ⟨fun u hu => by simp at hu, hown, rest, rfl⟩
    · rw [if_neg hown] at h
      obtain ⟨pre', o', hrest⟩ :
          ∃ pre' o', splitOwn T rest = (pre', o') :=
        ⟨(splitOwn T rest).1, (splitOwn T rest).2, by simp⟩
      rw [hrest] at h
      injection h with h1 h2
      subst h1; subst h2
      obtain ⟨hpre, ho⟩ := ih pre' o' hrest
      refine ⟨?_, ?_⟩
      · intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact ⟨fun hh => hown (Or.inl hh), fun hh => hown (Or.inr hh)⟩
        · exact hpre u hu
      · cases o' with
        | none =>
          have ho' : rest = pre' := ho
          rw [ho']
        | some w =>
          obtain ⟨hownw, post, hpost⟩ := ho
          exact ⟨hownw, post, by simp [hpost]⟩

/-- **The walk decomposition** (at the `walkV` level):
the reader's walk over a chain is the bystander's walk,
except that when the walk skips the untouched prefix
before the reader's first own version, that own version
decides. -/
theorem walkV_decomp (status : List (TxId × TxStatus)) (snap : Nat)
    {T : TxId} (hT : T ≠ 0)
    (hgen : creatorCommittedLE status snap 0 = true)
    (chain : List Version) :
    walkV status snap T chain =
      match splitOwn T chain with
      | (_, none) => walkV status snap 0 chain
      | (pre, some v) =>
        if pre.all (fun u => !creatorVisible status snap T u.creator)
        then walkV status snap T [v]
        else walkV status snap 0 chain := by
  obtain ⟨pre, o, hspec⟩ : ∃ pre o, splitOwn T chain = (pre, o) :=
    ⟨(splitOwn T chain).1, (splitOwn T chain).2, by simp⟩
  obtain ⟨hpre, ho⟩ := splitOwn_spec T chain pre o hspec
  rw [hspec]
  cases o with
  | none =>
    have hch : chain = pre := ho
    rw [hch]
    exact walkV_self_eq_zero_of_untouched status snap hgen pre hpre
  | some v =>
    obtain ⟨hownv, post, hpost⟩ := ho
    dsimp only
    rw [hpost, walkV_append_congr status snap hgen pre (v :: post) hpre]
    by_cases hall :
        pre.all (fun u => !creatorVisible status snap T u.creator) = true
    · rw [if_pos hall, if_pos hall]
      exact walkV_own status snap hT v post hownv
    · rw [if_neg hall, if_neg hall]

/-- **The walk decomposition** (value level): the §3.2
function for reader `T` is the bystander reading of the
chain, except when the walk reaches `T`'s first own
version, which then decides alone. -/
theorem visibleVersion_decomp (status : List (TxId × TxStatus))
    (snap : Nat) {T : TxId} (hT : T ≠ 0)
    (hgen : creatorCommittedLE status snap 0 = true)
    (chain : List Version) :
    visibleVersion status snap T chain =
      match splitOwn T chain with
      | (_, none) => visibleVersion status snap 0 chain
      | (pre, some v) =>
        if pre.all (fun u => !creatorVisible status snap T u.creator)
        then visibleVersion status snap T [v]
        else visibleVersion status snap 0 chain := by
  have hw := walkV_decomp status snap hT hgen chain
  generalize hsp : splitOwn T chain = p at hw ⊢
  obtain ⟨pre, o⟩ := p
  cases o with
  | none =>
    simp only [] at hw ⊢
    rw [visibleVersion_eq_walkV, visibleVersion_eq_walkV, hw]
  | some v =>
    simp only [] at hw ⊢
    by_cases hall :
        pre.all (fun u => !creatorVisible status snap T u.creator) = true
    · rw [if_pos hall] at hw ⊢
      rw [visibleVersion_eq_walkV, visibleVersion_eq_walkV, hw]
    · rw [if_neg hall] at hw ⊢
      rw [visibleVersion_eq_walkV, visibleVersion_eq_walkV, hw]

/-- What an own version reads as, alone: its own delete
mark makes it absent; otherwise its value stands unless a
*foreign* applying deleter mark overrides it. -/
theorem visibleVersion_single_own (status : List (TxId × TxStatus))
    (snap : Nat) {T : TxId} (hT : T ≠ 0) (v : Version)
    (hown : v.creator = T ∨ v.deleter = T) :
    visibleVersion status snap T [v] =
      if v.deleter = T then none
      else if v.deleter = 0 then some v.value
      else if deleterApplies status snap v.deleter then none
      else some v.value := by
  simp only [visibleVersion]
  by_cases hd : v.deleter = T
  · have hsd : v.deleter ≠ 0 ∧ v.deleter = T := ⟨by rw [hd]; exact hT, hd⟩
    rw [if_pos hsd, if_pos hd]
  · have hsd : ¬ (v.deleter ≠ 0 ∧ v.deleter = T) :=
      fun h => hd h.2
    rw [if_neg hsd, if_neg hd]
    by_cases hc : v.creator = T
    · have hcv : creatorVisible status snap T v.creator = true := by
        unfold creatorVisible
        rw [if_pos hc]
      rw [if_pos hcv]
    · exfalso
      exact hd (hown.resolve_left hc)

/-! ### `stateAt`: the bystander content at a snapshot bound -/

/-- The content of key `k` at snapshot bound `snap`: the
§3.2 walk with the bystander reader `0`. -/
def stateAtKey (s : State) (snap : Nat) (k : Key) : Option Value :=
  visibleVersion s.status snap 0 (chainOf s k)

/-- The content visible at snapshot bound `snap`, as a
key/value listing (present keys only, ascending) — the
"fold of committed versions with `csn' ≤ snap`" of plan
§6.1.3. -/
def stateAt (s : State) (snap : Nat) : List (Key × Value) :=
  (sortKeys (akeys s.content)).filterMap
    (fun k => (stateAtKey s snap k).map (fun v => (k, v)))

/-- Insertion sort membership. -/
theorem insertKey_mem {x k : Key} {l : List Key} :
    x ∈ insertKey k l ↔ x = k ∨ x ∈ l := by
  induction l with
  | nil => simp [insertKey]
  | cons y ys ih =>
    simp only [insertKey]
    by_cases h : k ≤ y
    · rw [if_pos h]; simp
    · rw [if_neg h]
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

/-- Sorting preserves membership. -/
theorem sortKeys_mem {x : Key} {l : List Key} :
    x ∈ sortKeys l ↔ x ∈ l := by
  induction l with
  | nil => simp [sortKeys]
  | cons k ks ih => simp only [sortKeys, insertKey_mem, ih, List.mem_cons]

/-- Membership in the `stateAt` listing is the per-key
bystander reading. -/
theorem mem_stateAt {s : State} {snap : Nat} {k : Key} {v : Value} :
    (k, v) ∈ stateAt s snap ↔
      stateAtKey s snap k = some v ∧ k ∈ akeys s.content := by
  unfold stateAt
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hfx⟩
    rw [sortKeys_mem] at hx
    cases hxv : stateAtKey s snap x with
    | none => simp [hxv] at hfx
    | some w =>
      rw [hxv] at hfx
      simp only [Option.map_some] at hfx
      obtain ⟨rfl, rfl⟩ := hfx
      exact ⟨hxv, hx⟩
  · rintro ⟨hkv, hk⟩
    exact ⟨k, by rw [sortKeys_mem]; exact hk, by simp [hkv]⟩

/-! ### The read-your-writes decomposition of `readKey` -/

/-- **Read-your-writes decomposition.** What `T` reads at
`k` is: its staged entry if it has one; else the bystander
content `stateAt` at `S(T)` — except when the walk skips
the untouched prefix before `T`'s first own version in
the chain, in which case that own version decides alone
(its value, by `visibleVersion_single_own`). -/
theorem readKey_decomp (s : State) (T : TxId) (k : Key) (hT : T ≠ 0)
    (hgen : creatorCommittedLE s.status (snapshotOf s T) 0 = true) :
    readKey s T k =
      match alookup (infoOf s T).staged k with
      | some ov => ov
      | none =>
        match splitOwn T (chainOf s k) with
        | (_, none) => stateAtKey s (snapshotOf s T) k
        | (pre, some v) =>
          if pre.all
              (fun u => !creatorVisible s.status (snapshotOf s T) T u.creator)
          then visibleVersion s.status (snapshotOf s T) T [v]
          else stateAtKey s (snapshotOf s T) k := by
  unfold readKey stateAtKey
  cases hst : alookup (infoOf s T).staged k with
  | some ov => rfl
  | none =>
    exact visibleVersion_decomp s.status (snapshotOf s T) hT hgen (chainOf s k)

/-- On a key the reader has neither staged nor touched,
its read is exactly the bystander content at its
snapshot. -/
theorem readKey_eq_stateAtKey (s : State) (T : TxId) (k : Key)
    (_hT : T ≠ 0)
    (hgen : creatorCommittedLE s.status (snapshotOf s T) 0 = true)
    (hstaged : alookup (infoOf s T).staged k = none)
    (hown : ∀ v ∈ chainOf s k, v.creator ≠ T ∧ v.deleter ≠ T) :
    readKey s T k = stateAtKey s (snapshotOf s T) k := by
  unfold readKey stateAtKey
  rw [hstaged]
  exact visibleVersion_self_eq_zero_of_untouched s.status
    (snapshotOf s T) hgen (chainOf s k) hown

end Model

namespace Model

/-! ### Labels are the function

A `get`/`scan` label is enabled only when its observation
equals the §3.2 function of the pre-state: read correctness
is forced by `nextState`, not assumed. The successor is
the pre-state with only the reader's op count bumped. -/

/-- A `get` step's observation is `readKey` of the
pre-state. -/
theorem get_observation {s s' : State} {T : TxId} {k : Key}
    {v : Option Value} (h : Step s (.get T k v) s') :
    v = readKey s T k ∧
      s' = updateInfo s T (fun i => { i with opCount := i.opCount + 1 }) := by
  have h2 : nextState s (.get T k v) = some s' := h
  simp only [nextState] at h2
  by_cases hc : (isActive s T && !isWaiting s T &&
      decide (v = readKey s T k)) = true
  · rw [if_pos hc] at h2
    have hv : v = readKey s T k := of_decide_eq_true (by
      simp only [Bool.and_eq_true] at hc
      exact hc.2)
    injection h2 with h2'
    exact ⟨hv, h2'.symm⟩
  · rw [if_neg hc] at h2
    simp at h2

/-- A `scan` step's observation is `scanResult` of the
pre-state. -/
theorem scan_observation {s s' : State} {T : TxId} {lo hi : Key}
    {result : List (Key × Value)} (h : Step s (.scan T lo hi result) s') :
    result = scanResult s T lo hi ∧
      s' = updateInfo s T (fun i => { i with opCount := i.opCount + 1 }) := by
  have h2 : nextState s (.scan T lo hi result) = some s' := h
  simp only [nextState] at h2
  by_cases hc : (isActive s T && !isWaiting s T &&
      decide (result = scanResult s T lo hi)) = true
  · rw [if_pos hc] at h2
    have hv : result = scanResult s T lo hi := of_decide_eq_true (by
      simp only [Bool.and_eq_true] at hc
      exact hc.2)
    injection h2 with h2'
    exact ⟨hv, h2'.symm⟩
  · rw [if_neg hc] at h2
    simp at h2

/-- `scanResult` is the range filter of the pointwise
`readKey` reading — so the `readKey` decomposition applies
to scans key by key. (Definitional unfolding.) -/
theorem scanResult_eq_filterMap (s : State) (T : TxId) (lo hi : Key) :
    scanResult s T lo hi =
      (sortKeys (((akeys s.content ++ akeys (infoOf s T).staged).eraseDups).filter
        (fun k => decide (lo ≤ k ∧ k < hi)))).filterMap
        (fun k => (readKey s T k).map (fun v => (k, v))) := rfl

end Model

/-! ### Anchor agreement: `P1.walkChain` vs `visibleVersion`

`P1.walkChain` replays §3.2's walk over creation-event ids;
`Model.visibleVersion` walks the version chain itself. The
two stop at the same version: under any assignment `vals`
of values to creation events, `walkChain`'s anchor id
corresponds to the version `⟨creOf id, delOf id, vals id⟩`,
which is the version `visibleVersion`'s walk stops at —
returning its value in the visible case and absent in the
tombstone/self-deleter case. -/

/-- The version a creation event corresponds to, under a
choice of values for the events (`walkChain` never
inspects values, so the agreement is value-independent). -/
def versionOfId (f : P1.Facts) (vals : Nat → Model.Value) (id : Nat) :
    Model.Version :=
  ⟨P1.creOf f id, P1.delOf f id, vals id⟩

/-- The anchor-level agreement: `walkChain`'s result, with
anchor ids replaced by their versions, is `walkV`'s
result over the version chain. -/
theorem walkV_walkChain_agree
    (status : List (Model.TxId × Model.TxStatus)) (snap self : Model.TxId)
    (f : P1.Facts) (vals : Nat → Model.Value) :
    ∀ ids : List Nat,
      (P1.walkChain status snap self f ids).map
          (fun p => (versionOfId f vals p.1, p.2)) =
        Model.walkV status snap self (ids.map (versionOfId f vals)) := by
  intro ids
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    -- `walkChain` tests its conditions as `Bool`s; `walkV`
    -- tests the same conditions as propositions. Bridge
    -- the two spellings once.
    have hB : ((P1.delOf f id != 0) && (P1.delOf f id == self)) = true ↔
        (P1.delOf f id ≠ 0 ∧ P1.delOf f id = self) := by
      constructor
      · intro hB
        rw [Bool.and_eq_true] at hB
        exact ⟨by simpa using hB.1, by simpa using hB.2⟩
      · intro hP
        rw [Bool.and_eq_true]
        exact ⟨by simp [hP.1], by simp [hP.2]⟩
    have hE : ((P1.delOf f id == 0) = true) ↔ P1.delOf f id = 0 := by
      constructor
      · intro hE
        simpa using hE
      · intro hE
        simp [hE]
    simp only [P1.walkChain, Model.walkV, versionOfId, List.map_cons]
    by_cases h1 : P1.delOf f id ≠ 0 ∧ P1.delOf f id = self
    · rw [if_pos (hB.mpr h1), if_pos h1]
      rfl
    · by_cases h2 : Model.creatorVisible status snap self
          (P1.creOf f id) = true
      · by_cases h3 : P1.delOf f id = 0
        · rw [if_neg (fun h => h1 (hB.mp h)), if_pos h2, if_pos (hE.mpr h3),
            if_neg h1, if_pos h2, if_pos h3]
          rfl
        · by_cases h4 : Model.deleterApplies status snap
              (P1.delOf f id) = true
          · rw [if_neg (fun h => h1 (hB.mp h)), if_pos h2,
              if_neg (fun h => h3 (hE.mp h)), if_pos h4,
              if_neg h1, if_pos h2, if_neg h3, if_pos h4]
            rfl
          · rw [if_neg (fun h => h1 (hB.mp h)), if_pos h2,
              if_neg (fun h => h3 (hE.mp h)), if_neg h4,
              if_neg h1, if_pos h2, if_neg h3, if_neg h4]
            rfl
      · rw [if_neg (fun h => h1 (hB.mp h)), if_neg h2, if_neg h1, if_neg h2]
        exact ih

/-- The value-level anchor agreement: `visibleVersion`
over the version chain returns the anchor's value when
`walkChain` stopped visible, and `none` when it stopped
absent (tombstone or self-deleter) or exhausted the
chain. -/
theorem walkChain_visibleVersion_agree
    (status : List (Model.TxId × Model.TxStatus)) (snap self : Model.TxId)
    (f : P1.Facts) (vals : Nat → Model.Value) (ids : List Nat) :
    Model.visibleVersion status snap self (ids.map (versionOfId f vals)) =
      match P1.walkChain status snap self f ids with
      | some (id, true) => some (vals id)
      | _ => none := by
  rw [Model.visibleVersion_eq_walkV, ← walkV_walkChain_agree]
  cases h : P1.walkChain status snap self f ids with
  | none => rfl
  | some p =>
    obtain ⟨id, vis⟩ := p
    cases vis <;> rfl

/-- Visible case: the anchor's value is the read value. -/
theorem walkChain_anchor_visible
    (status : List (Model.TxId × Model.TxStatus)) (snap self : Model.TxId)
    (f : P1.Facts) (vals : Nat → Model.Value) (ids : List Nat) (id : Nat)
    (h : P1.walkChain status snap self f ids = some (id, true)) :
    Model.visibleVersion status snap self (ids.map (versionOfId f vals)) =
      some (vals id) := by
  simp [walkChain_visibleVersion_agree, h]

/-- Tombstone/self-deleter case: the walk stopped absent
at the anchor version, and the read is absent. -/
theorem walkChain_anchor_absent
    (status : List (Model.TxId × Model.TxStatus)) (snap self : Model.TxId)
    (f : P1.Facts) (vals : Nat → Model.Value) (ids : List Nat) (id : Nat)
    (h : P1.walkChain status snap self f ids = some (id, false)) :
    Model.visibleVersion status snap self (ids.map (versionOfId f vals)) =
      none := by
  simp [walkChain_visibleVersion_agree, h]

/-- Exhaustion case: no version was visible. -/
theorem walkChain_anchor_exhausted
    (status : List (Model.TxId × Model.TxStatus)) (snap self : Model.TxId)
    (f : P1.Facts) (vals : Nat → Model.Value) (ids : List Nat)
    (h : P1.walkChain status snap self f ids = none) :
    Model.visibleVersion status snap self (ids.map (versionOfId f vals)) =
      none := by
  simp [walkChain_visibleVersion_agree, h]

/-- The agreement in the form `P1.mkRead` records it: the
read event's anchor and visible flag determine the
`visibleVersion` reading of the corresponding version
chain. -/
theorem mkRead_visible (s : Model.State)
    (ids : List (Model.Key × List Nat)) (f : P1.Facts)
    (T : Model.TxId) (k : Model.Key) (vals : Nat → Model.Value)
    (id : Nat) (h : (P1.mkRead s ids f T k).anchor = some id) :
    Model.visibleVersion s.status (Model.snapshotOf s T) T
        ((P1.chainIds ids k).map (versionOfId f vals)) =
      if (P1.mkRead s ids f T k).anchorVisible then some (vals id)
      else none := by
  cases hw : P1.walkChain s.status (Model.snapshotOf s T) T f
      (P1.chainIds ids k) with
  | none => simp [P1.mkRead, hw] at h
  | some p =>
    obtain ⟨id', vis⟩ := p
    have hid : id' = id := by
      have hh : (P1.mkRead s ids f T k).anchor = some id' := by
        simp [P1.mkRead, hw]
      rw [hh] at h
      injection h with h'
    subst hid
    have hagr := walkChain_visibleVersion_agree s.status
      (Model.snapshotOf s T) T f vals (P1.chainIds ids k)
    rw [hw] at hagr
    have hvis : (P1.mkRead s ids f T k).anchorVisible = vis := by
      simp [P1.mkRead, hw]
    rw [hvis]
    cases vis <;> simpa using hagr

/-- `stateAt` is the content function `Proofs/P2Statement`
already uses for the committed content of a prefix: the
two are definitionally the same bystander reading. -/
theorem contentAt_eq_stateAt (s : Model.State) (snap : Nat) :
    P2.contentAt s snap = Model.stateAt s snap := rfl
