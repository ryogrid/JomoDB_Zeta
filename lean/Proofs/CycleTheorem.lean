/-
  CycleTheorem — the P1 cycle theorem (PROOF-PLAN.md §6.1.6,
  TODO-PROOF.md S3.3).

  **Theorem.** Every cycle in the serialization graph
  `G(E)` of a guarded-model execution contains a dangerous
  structure. This is the per-cycle body of Theorem P1
  (`P1.P1Statement`, frozen at S0.5/Gate 0); S3.4 assembles
  the headline from it and adds the classification.

  The argument is the plan's first-committer argument,
  assembled from S3.1's least-csn extraction
  (`P1.IsCycle.least_csn`) and graph layer — via the
  single-decomposition predecessor-pair extraction
  `pred_pair_of_cycle` proved below — and S3.2's
  edge/commit-order facts (§6.1.5, in
  `Proofs/EdgeFacts.lean`):

  - Let `Tc` be the cycle's least-`csn` vertex (its first
    committer), `Tb` its predecessor in the cycle, and
    `Ta` the predecessor of `Tb`, so `Ta, Tb, Tc` occur
    consecutively in the cycle, cyclically.
  - The incoming edge `Tb → Tc` is not ww: (WW)
    (`EdgeFacts.ww_csn_lt`) would give `csn(Tb) < csn(Tc)`,
    against `Tc`'s minimality. It is not wr: (W)
    (`EdgeFacts.wr_csn_le_snap`) gives `csn(Tb) ≤ S(Tc)`,
    and the self-snapshot fact `S(Tc) < csn(Tc)` (proved
    below) again gives `csn(Tb) < csn(Tc)`. So the edge is
    `Tb →rw Tc`, and (RW) (`EdgeFacts.rw_snap_lt_csn`)
    gives `S(Tb) < csn(Tc)`.
  - The edge `Ta → Tb` is not wr: (W) gives
    `csn(Ta) ≤ S(Tb) < csn(Tc)`, against minimality. It is
    not ww: the (FCW) guard fact
    (`EdgeFacts.ww_csn_le_snap`) gives the same chain
    `csn(Ta) ≤ S(Tb) < csn(Tc)`. (This is the step that,
    before the FCW adoption, produced an interposition
    edge instead of a contradiction.) So the edge is
    `Ta →rw Tb`, and `Ta →rw Tb →rw Tc` with `Tc` least
    among the three is a dangerous structure sitting in
    the cycle at the extracted triple.

  ## The self-snapshot fact

  The wr case of the first step needs `S(T) < csn(T)` for
  a vertex `T`: a transaction's snapshot is the
  `commitSeq` at its begin step, its csn is
  `commitSeq + 1` at its (later) commit step, and
  `commitSeq` never decreases. This is proved here as
  `snapOf_lt_csnOf_of_vertex`, by a lockstep induction
  over `EdgeFacts.traceFrom` carrying the invariant
  `snapCsnInv` — every recorded commit entry has a
  recorded snapshot entry below it — alongside S3.2's
  `TraceInv`. The step case is discharged by S3.2's
  `stepFacts_commits` / `stepFacts_snaps` shape lemmas
  and the coherence components of `TraceInv`: a commit
  step records `s.commitSeq + 1` while the committer's
  snapshot entry is already present and at most
  `s.commitSeq`; a begin step for an already-committed
  ID is impossible (the ID is burned, S2.1), so a fresh
  snapshot entry never lands on an existing commit entry.

  No `sorry` anywhere; the axiom audit for the headline
  theorems is in `Proofs/AxiomAudit.lean`.
-/

import Proofs.Graph
import Proofs.EdgeFacts

namespace P1

open Model

/-! ### The snap/csn invariant of a trace point -/

/-- The invariant the self-snapshot fact is proved from:
every transaction with a recorded commit entry also has
a recorded snapshot entry, and every recorded snapshot
entry of a committed transaction is strictly below its
csn. -/
def snapCsnInv (f : Facts) : Prop :=
  (∀ T c n, (T, c) ∈ f.commits → (T, n) ∈ f.snaps → n < c)
  ∧ (∀ T c, (T, c) ∈ f.commits → ∃ n, (T, n) ∈ f.snaps)

/-- One lockstep step preserves `snapCsnInv`: only a
begin step writes `snaps` (with the pre-state's
`commitSeq`, for an ID that cannot already have a commit
entry — it would be burned) and only a commit step
writes `commits` (with `commitSeq + 1`, for a transaction
whose snapshot entry is already recorded and bounded by
the pre-state's `commitSeq`, by `TraceInv`'s coherence). -/
theorem snapCsnInv_step {s : State} {ids : List (Key × List Nat)}
    {f : Facts} {l : Label} {s₁ : State}
    {f₁ : Facts}
    (hI : EdgeFacts.TraceInv s ids f)
    (hns : nextState s l = some s₁)
    (hf₁ : (P1.stepFacts s ids f l).2 = f₁)
    (hInv : snapCsnInv f) :
    snapCsnInv f₁ := by
  obtain ⟨hkndC, hkndS, -, -, -, -, hsnaps_le, hactive_snap,
    -, -, hburned⟩ := hI.2.2.2.1
  have hcom : f₁.commits = f.commits
      ∨ ∃ U, l = .commit U
        ∧ f₁.commits = aset f.commits U (s.commitSeq + 1) := by
    have h := EdgeFacts.stepFacts_commits s ids f l
    rw [hf₁] at h
    exact h
  have hsnap : f₁.snaps = f.snaps
      ∨ ∃ U, l = .begin U
        ∧ f₁.snaps = aset f.snaps U s.commitSeq := by
    have h := EdgeFacts.stepFacts_snaps s ids f l
    rw [hf₁] at h
    exact h
  constructor
  · -- Component 1: snapshot entries of committed
    -- transactions stay below their csns.
    intro T c n hc hn
    rcases hcom with hcom | ⟨U, hlU, hcom⟩
    · have hc' : (T, c) ∈ f.commits := by
        rw [← hcom]; exact hc
      rcases hsnap with hsnap | ⟨U, hlU, hsnap⟩
      · have hn' : (T, n) ∈ f.snaps := by
          rw [← hsnap]; exact hn
        exact hInv.1 T c n hc' hn'
      · have hn' : (T, n) ∈ aset f.snaps U s.commitSeq := by
          rw [← hsnap]; exact hn
        rcases (Model.mem_aset hkndS).mp hn' with
          ⟨hTU, -⟩ | ⟨hn'', -⟩
        · -- A fresh snapshot entry for an ID with a
          -- commit entry: the ID is burned, so the begin
          -- step was not enabled — contradiction.
          have hlk : alookup f.commits T = some c :=
            Model.alookup_of_mem hkndC hc'
          have hb : T ∈ s.burned := hburned T c hlk
          have hnb : T ∉ s.burned :=
            hTU ▸ EdgeFacts.not_burned_of_begin_step
              (hlU ▸ hns)
          exact absurd hb hnb
        · exact hInv.1 T c n hc' hn''
    · -- The commits list gained `U`'s entry at
      -- `s.commitSeq + 1`; the snaps list is unchanged
      -- (a commit step is not a begin step).
      have hsnap' : f₁.snaps = f.snaps := by
        rcases hsnap with hsnap | ⟨U', hlU', -⟩
        · exact hsnap
        · rw [hlU] at hlU'
          cases hlU'
      have hn' : (T, n) ∈ f.snaps := by
        rw [← hsnap']; exact hn
      have hc' : (T, c) ∈ aset f.commits U (s.commitSeq + 1) := by
        rw [← hcom]; exact hc
      rcases (Model.mem_aset hkndC).mp hc' with
        ⟨-, hcU⟩ | ⟨hc'', -⟩
      · have hlk : alookup f.snaps T = some n :=
          Model.alookup_of_mem hkndS hn'
        have hle : n ≤ s.commitSeq := (hsnaps_le T n hlk).1
        rw [hcU]
        exact Nat.lt_succ_of_le hle
      · exact hInv.1 T c n hc'' hn'
  · -- Component 2: every commit entry has a snapshot
    -- entry.
    intro T c hc
    rcases hcom with hcom | ⟨U, hlU, hcom⟩
    · have hc' : (T, c) ∈ f.commits := by
        rw [← hcom]; exact hc
      obtain ⟨n, hn⟩ := hInv.2 T c hc'
      rcases hsnap with hsnap | ⟨U, -, hsnap⟩
      · exact ⟨n, by rw [hsnap]; exact hn⟩
      · by_cases hTU : T = U
        · exact ⟨s.commitSeq, by
            rw [hsnap]
            exact (Model.mem_aset hkndS).mpr
              (Or.inl ⟨hTU, rfl⟩)⟩
        · exact ⟨n, by
            rw [hsnap]
            exact (Model.mem_aset hkndS).mpr
              (Or.inr ⟨hn, hTU⟩)⟩
    · have hsnap' : f₁.snaps = f.snaps := by
        rcases hsnap with hsnap | ⟨U', hlU', -⟩
        · exact hsnap
        · rw [hlU] at hlU'
          cases hlU'
      have hc' : (T, c) ∈ aset f.commits U (s.commitSeq + 1) := by
        rw [← hcom]; exact hc
      rcases (Model.mem_aset hkndC).mp hc' with
        ⟨hTU, -⟩ | ⟨hc'', -⟩
      · -- The new committer was active at the step, so
        -- its snapshot entry was already recorded.
        have hact : isActive s U = true :=
          EdgeFacts.isActive_of_commit_step (hlU ▸ hns)
        have hlk : alookup f.snaps U = some (snapshotOf s U) :=
          hactive_snap U hact
        refine ⟨snapshotOf s U, ?_⟩
        rw [hsnap']
        have hmem : (U, snapshotOf s U) ∈ f.snaps :=
          Model.mem_of_alookup hlk
        exact hTU ▸ hmem
      · obtain ⟨n, hn⟩ := hInv.2 T c hc''
        exact ⟨n, by rw [hsnap']; exact hn⟩

/-- `snapCsnInv` transports along any lockstep trace
segment (the `snaps_persist` pattern of S3.2: `TraceInv`
and reachability travel with the induction). -/
theorem snapCsnInv_of_trace {s : State}
    {ids : List (Key × List Nat)} {f : Facts}
    {ls : List Label} {s' : State}
    {ids' : List (Key × List Nat)} {f' : Facts}
    (hI : EdgeFacts.TraceInv s ids f) (hreach : Reachable s)
    (h : EdgeFacts.traceFrom s ids f ls = some (s', ids', f'))
    (hInv : snapCsnInv f) :
    snapCsnInv f' := by
  induction ls generalizing s ids f with
  | nil =>
    cases h
    exact hInv
  | cons l ls ih =>
    cases hns : nextState s l with
    | none =>
      simp [EdgeFacts.traceFrom, hns] at h
    | some s₁ =>
      cases hsf : P1.stepFacts s ids f l with
      | mk ids₁ f₁ =>
        have htf : EdgeFacts.traceFrom s ids f (l :: ls)
            = EdgeFacts.traceFrom s₁ ids₁ f₁ ls := by
          simp [EdgeFacts.traceFrom, hns, hsf]
        rw [htf] at h
        have hI₁ : EdgeFacts.TraceInv s₁ ids₁ f₁ :=
          EdgeFacts.traceInv_step hI hreach hns hsf
        have hreach₁ : Reachable s₁ := by
          obtain ⟨ls₀, hls₀⟩ := hreach
          exact ⟨ls₀ ++ [l],
            runFrom_append_step initialState l [] hls₀ hns rfl⟩
        have hf₁ : (P1.stepFacts s ids f l).2 = f₁ :=
          congrArg Prod.snd hsf
        exact ih hI₁ hreach₁ h
          (snapCsnInv_step hI hns hf₁ hInv)

/-- **The self-snapshot fact.** A vertex's snapshot is
strictly below its own csn: `S(T) < csn(T)`. The
snapshot was recorded at `T`'s begin step with the
then-current `commitSeq`; the csn was recorded at the
later commit step as `commitSeq + 1`; the invariant
`snapCsnInv`, carried from the empty facts along the
execution's lockstep trace, relates the two entries. -/
theorem snapOf_lt_csnOf_of_vertex (ls : List Label) (T : TxId)
    (hT : P1.isVertex (P1.factsOf ls) T = true) :
    P1.snapOf (P1.factsOf ls) T
      < P1.csnOf (P1.factsOf ls) T := by
  obtain ⟨s_F, ids_F, ls₀, -, hexec, hI_F, htrF⟩ :=
    EdgeFacts.factsOf_trace_setup ls
  have hInv₀ : snapCsnInv P1.emptyFacts := by
    constructor
    · intro T c n hc
      simp [P1.emptyFacts] at hc
    · intro T c hc
      simp [P1.emptyFacts] at hc
  have hInv : snapCsnInv (P1.factsOf ls) :=
    snapCsnInv_of_trace EdgeFacts.traceInv_initial
      ⟨[], rfl⟩ htrF hInv₀
  have hkndC : (akeys (P1.factsOf ls).commits).Nodup :=
    hI_F.2.2.2.1.1
  have hkndS : (akeys (P1.factsOf ls).snaps).Nodup :=
    hI_F.2.2.2.1.2.1
  have hmem : T ∈ P1.committedList (P1.factsOf ls) :=
    of_decide_eq_true hT
  obtain ⟨c, hc⟩ := EdgeFacts.mem_committedList.mp hmem
  obtain ⟨n, hn⟩ := hInv.2 T c hc
  have hcsn : P1.csnOf (P1.factsOf ls) T = c :=
    EdgeFacts.csnOf_eq_of_alookup
      (Model.alookup_of_mem hkndC hc)
  have hsnap : P1.snapOf (P1.factsOf ls) T = n :=
    EdgeFacts.snapOf_eq_of_alookup
      (Model.alookup_of_mem hkndS hn)
  rw [hsnap, hcsn]
  exact hInv.1 T c n hc hn

/-! ### The cycle theorem -/

/-- **Predecessor-pair extraction at one occurrence.**
At a vertex `Tc` of a cycle there are vertices `Ta, Tb`
of the cycle with edges `Ta → Tb` and `Tb → Tc`, and
`Ta, Tb, Tc` occur consecutively in the cycle,
cyclically — where `Tb` is the predecessor of the *same*
occurrence of `Tc` that `Ta` precedes. (Two independent
applications of `Graph.cycOk_neighbors_triple` would not
do: each splits the vertex list at the first occurrence
of its vertex, and with a repeated vertex the second
split's successor need not be `Tc`. This lemma splits
once, at `Tc`, and reads both predecessors off that one
decomposition, with the head/last decomposition of
`Graph.cycOk_iff_exists` supplying the wrap-around
predecessors.) -/
theorem pred_pair_of_cycle {adj : TxId → TxId → Bool}
    {cyc : List TxId} (hcyc : Graph.cycOk adj cyc = true)
    {Tc : TxId} (hTc : Tc ∈ cyc) :
    ∃ Ta Tb, Ta ∈ cyc ∧ Tb ∈ cyc ∧ adj Ta Tb = true
      ∧ adj Tb Tc = true ∧ Graph.CycTriple cyc Ta Tb Tc := by
  obtain ⟨h0, mid, last, hdecomp, hpath, hwrap⟩ :=
    Graph.cycOk_iff_exists.mp hcyc
  obtain ⟨pre, post, hsplit⟩ := Graph.mem_split hTc
  have hlastmem : last ∈ cyc := by
    rw [hdecomp]
    exact List.mem_cons_of_mem _
      (List.mem_append.mpr (Or.inr (by simp)))
  by_cases hpre : pre = []
  · -- `Tc` is the head of the cycle; its predecessor
    -- is the last vertex.
    subst hpre
    have hsplit' : cyc = Tc :: post := hsplit
    have hh0 : h0 = Tc := by
      have h1 := hdecomp
      rw [hsplit'] at h1
      exact (List.cons.inj h1).1.symm
    have hTbTc : adj last Tc = true := hh0 ▸ hwrap
    cases mid with
    | nil =>
      -- The 2-cycle `[Tc, last]`: `Tc` itself precedes
      -- the last vertex.
      have hform : cyc = [Tc, last] := by
        have h1 := hdecomp
        rw [hh0] at h1
        exact h1
      have hTaTb : adj Tc last = true := by
        have hp := hpath
        rw [hform] at hp
        exact Graph.pathOk_cons_adj hp
      have htake : cyc.take 2 = [Tc, last] := by
        rw [hform]
        rfl
      exact ⟨Tc, last, hTc, hlastmem, hTaTb, hTbTc,
        Graph.cycTriple_of_append_pair (pre := [])
          (a := Tc) (b := last) (c := Tc) (d := last)
          hform htake⟩
    | cons m mid' =>
      -- The predecessor of `last` is the last vertex
      -- of the head segment `h0 :: (m :: mid')`.
      obtain ⟨preTa, Ta, hpreTa⟩ :=
        Graph.exists_append_last (m :: mid') (by simp)
      have hform : cyc = (Tc :: preTa) ++ [Ta, last] := by
        simp only [hdecomp, hh0, hpreTa, List.append_assoc,
          List.cons_append, List.nil_append]
      have hTaTb : adj Ta last = true := by
        apply Graph.pathOk_adj_of_append_pair
          (pre := Tc :: preTa) (post := ([] : List TxId))
        rw [List.append_nil, ← hform]
        exact hpath
      have hTamem : Ta ∈ cyc := by
        rw [hdecomp]
        apply List.mem_cons_of_mem
        apply List.mem_append.mpr
        refine Or.inl ?_
        rw [hpreTa]
        exact List.mem_append.mpr (Or.inr (by simp))
      cases preTa with
      | nil =>
        have htake : cyc.take 2 = [Tc, Ta] := by
          have h2 : cyc = [Tc, Ta, last] := hform
          rw [h2]
          rfl
        exact ⟨Ta, last, hTamem, hlastmem, hTaTb, hTbTc,
          Graph.cycTriple_of_append_pair (pre := Tc :: [])
            (a := Ta) (b := last) (c := Tc) (d := Ta)
            hform htake⟩
      | cons x preTa'' =>
        have htake : cyc.take 2 = [Tc, x] := by
          rw [hform]
          rfl
        exact ⟨Ta, last, hTamem, hlastmem, hTaTb, hTbTc,
          Graph.cycTriple_of_append_pair
            (pre := Tc :: (x :: preTa''))
            (a := Ta) (b := last) (c := Tc) (d := x)
            hform htake⟩
  · -- `Tc` has a predecessor `Tb` in the list itself:
    -- the last vertex of `pre`.
    obtain ⟨pre', Tb, hpre⟩ := Graph.exists_append_last pre hpre
    have hsplit2 : cyc = pre' ++ [Tb, Tc] ++ post := by
      simp only [hsplit, hpre, List.append_assoc,
        List.cons_append, List.nil_append]
    have hTbTc : adj Tb Tc = true :=
      Graph.pathOk_adj_of_append_pair (pre := pre')
        (post := post) (hsplit2 ▸ hpath)
    have hTbmem : Tb ∈ cyc := by
      rw [hsplit]
      apply List.mem_append.mpr
      refine Or.inl ?_
      rw [hpre]
      exact List.mem_append.mpr (Or.inr (by simp))
    by_cases hpre' : pre' = []
    · -- `Tb` is the head; its predecessor is the last
      -- vertex.
      subst hpre'
      have hsplit2' : cyc = Tb :: Tc :: post := hsplit2
      have hh0 : h0 = Tb := by
        have h1 := hdecomp
        rw [hsplit2'] at h1
        exact (List.cons.inj h1).1.symm
      have hTaTb : adj last Tb = true := hh0 ▸ hwrap
      have htake : cyc.take 2 = [Tb, Tc] := by
        rw [hsplit2']
        rfl
      have hform : cyc = (Tb :: mid) ++ [last] := by
        have h1 := hdecomp
        rw [hh0] at h1
        exact h1
      exact ⟨last, Tb, hlastmem, hTbmem, hTaTb, hTbTc,
        Graph.cycTriple_of_last_head hform htake⟩
    · obtain ⟨pre'', Ta, hpre''⟩ :=
        Graph.exists_append_last pre' hpre'
      have hsplit3a : cyc = pre'' ++ [Ta, Tb] ++ (Tc :: post) := by
        simp only [hsplit, hpre, hpre'', List.append_assoc,
          List.cons_append, List.nil_append]
      have hsplit3 : cyc = pre'' ++ [Ta, Tb, Tc] ++ post := by
        simp only [hsplit, hpre, hpre'', List.append_assoc,
          List.cons_append, List.nil_append]
      have hTaTb : adj Ta Tb = true :=
        Graph.pathOk_adj_of_append_pair (pre := pre'')
          (post := Tc :: post) (hsplit3a ▸ hpath)
      have hTamem : Ta ∈ cyc := by
        rw [hsplit]
        apply List.mem_append.mpr
        refine Or.inl ?_
        rw [hpre, hpre'']
        exact List.mem_append.mpr
          (Or.inl (List.mem_append.mpr (Or.inr (by simp))))
      exact ⟨Ta, Tb, hTamem, hTbmem, hTaTb, hTbTc,
        Graph.cycTriple_of_decomp hsplit3⟩

/-- An `edgeAny` hit is one of the three edge types. -/
theorem edgeAny_cases {ls : List Label} {x y : TxId}
    (h : P1.edgeAny ls x y = true) :
    P1.edgeWW ls x y = true ∨ P1.edgeWR ls x y = true
      ∨ P1.edgeRW ls x y = true := by
  have h' := h
  simp only [P1.edgeAny, Bool.or_eq_true] at h'
  rcases h' with (h' | h') | h'
  · exact Or.inl h'
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr h')

/-- **The P1 cycle theorem (§6.1.6).** Every cycle in
`G(E)` contains a dangerous structure: at the cycle's
first committer `Tc`, the incoming edge is rw, the edge
into its source is rw, and the two rw edges form a
dangerous structure on three consecutive vertices of
the cycle. -/
theorem cycle_has_dangerous_structure (ls : List Label)
    (cyc : List TxId) (h : P1.IsCycle ls cyc) :
    P1.HasDangerousStructure ls cyc := by
  obtain ⟨Tc, hTc, hmin⟩ := h.least_csn
  obtain ⟨-, hverts, hadj⟩ := h
  have hcycOk : Graph.cycOk (P1.edgeAny ls) cyc = true := by
    rw [Graph.cycOk_eq_adjWrapOk]
    exact hadj
  obtain ⟨Ta, Tb, hTa, hTb, hTaTb, hTbTc, htriple⟩ :=
    pred_pair_of_cycle hcycOk hTc
  have hvTc : P1.isVertex (P1.factsOf ls) Tc = true :=
    hverts Tc hTc
  have hvTb : P1.isVertex (P1.factsOf ls) Tb = true :=
    hverts Tb hTb
  have hvTa : P1.isVertex (P1.factsOf ls) Ta = true :=
    hverts Ta hTa
  have hminTb : P1.csnOf (P1.factsOf ls) Tc
      ≤ P1.csnOf (P1.factsOf ls) Tb := hmin Tb hTb
  have hminTa : P1.csnOf (P1.factsOf ls) Tc
      ≤ P1.csnOf (P1.factsOf ls) Ta := hmin Ta hTa
  -- Step 1: the incoming edge of the first committer
  -- is rw.
  have hTbTcRW : P1.edgeRW ls Tb Tc = true := by
    rcases edgeAny_cases hTbTc with hww | hwr | hrw
    · -- ww: (WW) gives `csn(Tb) < csn(Tc)`, against
      -- minimality.
      have hlt := EdgeFacts.ww_csn_lt ls Tb Tc hww
      exact False.elim
        (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hminTb hlt))
    · -- wr: (W) gives `csn(Tb) ≤ S(Tc)`, and
      -- `S(Tc) < csn(Tc)`, against minimality.
      have hle := EdgeFacts.wr_csn_le_snap ls Tb Tc hwr
      have hself := snapOf_lt_csnOf_of_vertex ls Tc hvTc
      have hlt : P1.csnOf (P1.factsOf ls) Tb
          < P1.csnOf (P1.factsOf ls) Tc :=
        Nat.lt_of_le_of_lt hle hself
      exact False.elim
        (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hminTb hlt))
    · exact hrw
  -- (RW) on that edge: `S(Tb) < csn(Tc)`.
  have hRW : P1.snapOf (P1.factsOf ls) Tb
      < P1.csnOf (P1.factsOf ls) Tc :=
    EdgeFacts.rw_snap_lt_csn ls Tb Tc hTbTcRW
  -- Step 2: the edge into `Tb` is rw.
  rcases edgeAny_cases hTaTb with hww | hwr | hrw
  · -- ww: the (FCW) guard fact gives
    -- `csn(Ta) ≤ S(Tb) < csn(Tc)`, against minimality.
    have hle := EdgeFacts.ww_csn_le_snap ls Ta Tb hww
    exact False.elim (Nat.lt_irrefl _
      (Nat.lt_of_le_of_lt hminTa (Nat.lt_of_le_of_lt hle hRW)))
  · -- wr: (W) gives the same chain, against
    -- minimality.
    have hle := EdgeFacts.wr_csn_le_snap ls Ta Tb hwr
    exact False.elim (Nat.lt_irrefl _
      (Nat.lt_of_le_of_lt hminTa (Nat.lt_of_le_of_lt hle hRW)))
  · -- rw: `Ta →rw Tb →rw Tc` is a dangerous structure
    -- on three consecutive vertices of the cycle.
    exact ⟨Ta, Tb, Tc,
      ⟨hvTa, hvTb, hvTc, hrw, hTbTcRW, hminTa, hminTb⟩,
      htriple⟩

/-- **Theorem P1, per-cycle form assembled.** The frozen
statement `P1.P1Statement` (S0.5/Gate 0): for every
execution, every cycle of its graph contains a dangerous
structure. (S3.4 adds the WriteSkew/ReadSkew
classification on top of this.) -/
theorem cycle_theorem_full : P1.P1Statement := by
  intro ls s _ cyc h
  exact cycle_has_dangerous_structure ls cyc h

end P1
