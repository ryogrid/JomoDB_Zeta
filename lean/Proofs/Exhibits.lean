/-
  Exhibits — the non-vacuity exhibits of S3.4
  (PROOF-PLAN.md §3.3 anomaly classification, §6.1 item 7;
  TODO-PROOF.md S3.4).

  This module is the **exhibit half** of S3.4 only: it shows
  both branches of the §3.3 classification are inhabited, and
  re-checks the S0.4 interposition artefacts as negative
  exhibits. The classification proof itself (every dangerous
  structure is WriteSkew or ReadSkew) and the assembly of
  Theorem P1 are **not** here — they follow S3.3.

  ## The exhibits

  1. **WriteSkew (positive).** The design §2 write-skew
     execution `P1.skewLs` — already pinned as artefact 1 of
     `Proofs/Pinning.lean`, where it is shown to be a genuine
     execution whose 2-cycle `[1, 2]` contains a dangerous
     structure with `Ta = Tc`. What is proved here is its
     *classification*: the dangerous structure `(1, 2, 1)`
     satisfies `WriteSkewShape` (disjoint write sets
     `{20}` / `{10}`, each side writing a key the other
     read), i.e. it is an `IsWriteSkew`.
  2. **ReadSkew (positive, constructed here).** No
     ReadSkew-branch execution is pinned by the S0.4 record:
     `Proofs/Search.lean` records the search machinery and
     its verdicts, and `Proofs/Pinning.lean` pins the
     write-skew execution and the negative artefacts, but no
     dangerous structure outside the write-skew shape. Per
     plan §6.1 item 7 ("located by the Stage 0 search **or
     constructed in Stage 3**"), the exhibit below is
     constructed here and checked by the kernel: a 3-cycle
     of rw antidependencies `1 →rw 2 →rw 3 →rw 1` over
     absent reads, whose dangerous structure `(1, 2, 3)`
     fails the write-skew shape on its third clause —
     `Tc = 3` read only key `30`, never the key `20` that
     the middle transaction `Tb = 2` wrote — so it is an
     `IsReadSkew`.
  3. **Interposition artefacts (negative).** The two
     pre-FCW falsification executions of §3.3, as recorded
     in `Proofs/Pinning.lean` (artefacts 2 and 3): re-checked
     here in the form S3.4 prescribes — the label lists are
     *not* executions of the guarded model (the closing
     `applyWrite` is guard-disabled, so no state continues
     through them), and their guarded continuations carry
     no cycle and no closing edge. Artefact 4 (the S0.4
     tombstone falsification) is re-checked alongside: a
     genuine execution, but under the amended graph the
     spurious deleter-arm edge is absent and no cycle forms.

  All checks are kernel `rfl` / `decide` or short derivations
  from the pinned theorems of `Proofs/Pinning.lean` — no
  `sorry`.
-/

import Proofs.P1Statement
import Proofs.Pinning

namespace Exhibits

open Model P1

/-! ### Exhibit 1 — WriteSkew: `skewLs` classified -/

/-- The write-skew shape of the canonical execution, on
the dangerous structure's middle and last transactions
`(Tb, Tc) = (2, 1)`: the write sets are `{20}` and `{10}`
(disjoint); `Tc = 1` writes key `10`, which `Tb = 2` read;
`Tb = 2` writes key `20`, which `Tc = 1` read. Both reads
are the absent reads recorded by the replay. -/
theorem writeSkew_shape : WriteSkewShape skewLs 2 1 :=
  ⟨fun k hk => by
     have hkmem : k ∈ [20] := hk
     have hk20 : k = 20 := List.mem_singleton.mp hkmem
     subst hk20
     decide,
   ⟨10, by decide,
    Or.inl ⟨⟨2, 10, 0, none, false, 0⟩, by decide, rfl, rfl⟩⟩,
   ⟨20, by decide,
    Or.inl ⟨⟨1, 20, 0, none, false, 0⟩, by decide, rfl, rfl⟩⟩⟩

/-- The dangerous structure `(1, 2, 1)` of `skewLs` (the
`Ta = Tc` 2-cycle case, pinned in `Proofs/Pinning.lean`)
is a write skew. -/
theorem writeSkew_isWriteSkew : IsWriteSkew skewLs 1 2 1 :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩,
   writeSkew_shape⟩

/-! ### Exhibit 2 — ReadSkew: a constructed 3-cycle

All three transactions begin on snapshot 0 and read absent:
`Ta = 1` reads `y = 20`, `Tb = 2` reads `x = 10`,
`Tc = 3` reads `z = 30`. `Tc` writes `x` and commits first
(csn 1); `Tb` writes `y` and commits (csn 2); `Ta` writes
`z` and commits (csn 3). Each read is overtaken by the next
transaction's commit, closing the rw 3-cycle
`1 →rw 2 →rw 3 →rw 1`, in which `(1, 2, 3)` is a dangerous
structure with `Tc` the first committer. -/

/-- The ReadSkew exhibit's label list (constructed in
Stage 3 — see the module header for why no S0.4-pinned
execution serves). -/
def readSkewLs : List Label :=
  [.begin 1, .begin 2, .begin 3,
   .get 1 20 none, .get 2 10 none, .get 3 30 none,
   .acquire 3 10, .stage 3 10 ⟨#[3]⟩, .applyWrite 3 10, .commit 3,
   .acquire 2 20, .stage 2 20 ⟨#[2]⟩, .applyWrite 2 20, .commit 2,
   .acquire 1 30, .stage 1 30 ⟨#[1]⟩, .applyWrite 1 30, .commit 1]

/-- It is a genuine execution of the guarded model. -/
theorem readSkew_isExecution : ∃ s, Execution readSkewLs s :=
  ⟨_, rfl⟩

/-- The computed facts: three absent read events (one per
transaction, in label order), and csns `csn(3) = 1`,
`csn(2) = 2`, `csn(1) = 3` — `Tc` is the first committer
of the three. -/
theorem readSkew_numbers :
    (factsOf readSkewLs).reads.map
        (fun ev => (ev.reader, ev.key, ev.anchorVisible,
          ev.anchorCreator))
      = [(1, 20, false, 0), (2, 10, false, 0), (3, 30, false, 0)]
    ∧ csnOf (factsOf readSkewLs) 3 = 1
    ∧ csnOf (factsOf readSkewLs) 2 = 2
    ∧ csnOf (factsOf readSkewLs) 1 = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The computed graph: the three rw edges of the cycle. -/
theorem readSkew_graph :
    edgeRW readSkewLs 1 2 = true ∧ edgeRW readSkewLs 2 3 = true
    ∧ edgeRW readSkewLs 3 1 = true :=
  ⟨rfl, rfl, rfl⟩

/-- `[1, 2, 3]` is a cycle of `G(E)`. -/
theorem readSkew_cycle : IsCycle readSkewLs [1, 2, 3] :=
  ⟨by decide, by decide, by decide⟩

/-- The cycle contains the dangerous structure
`(1, 2, 3)` (as its first three vertices). -/
theorem readSkew_dangerous :
    HasDangerousStructure readSkewLs [1, 2, 3] :=
  ⟨1, 2, 3,
   ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩,
   [], [1, 2], rfl⟩

/-- The dangerous structure `(1, 2, 3)` is **not** of the
write-skew shape: the shape's third clause would need a
key of `Tb = 2`'s write set — the singleton `{20}` — that
`Tc = 3` read, but the replay records exactly one read by
`3`, of key `30`, and no scan by `3` at all. (The first
two clauses do hold: the write sets `{20}` / `{10}` are
disjoint, and `Tb` read the key `10` that `Tc` wrote.
The failure is exactly the third clause.) -/
theorem readSkew_not_writeSkewShape :
    ¬ WriteSkewShape readSkewLs 2 3 := by
  intro h
  obtain ⟨k, hk, hread⟩ := h.2.2
  have hk20 : k = 20 := by
    have hkmem : k ∈ [20] := hk
    exact List.mem_singleton.mp hkmem
  subst hk20
  rcases hread with ⟨ev, hmem, hr, hk2⟩
    | ⟨sev, hmem, hr, hlo, hhi, hst⟩
  · have hmem' : ev ∈ [⟨1, 20, 0, none, false, 0⟩,
      ⟨2, 10, 0, none, false, 0⟩,
      ⟨3, 30, 0, none, false, 0⟩] := hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem'
    rcases hmem' with rfl | rfl | rfl
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact absurd hk2 (by decide)
  · have hmem' : sev ∈ ([] : List ScanEvent) := hmem
    exact List.not_mem_nil hmem'

/-- The dangerous structure `(1, 2, 3)` of `readSkewLs`
is a read skew: a dangerous structure not of the
write-skew shape. The ReadSkew branch of the §3.3
classification is inhabited. -/
theorem readSkew_isReadSkew : IsReadSkew readSkewLs 1 2 3 :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩,
   readSkew_not_writeSkewShape⟩

/-! ### Negative exhibits — the S0.4 interposition artefacts

Re-checked from `Proofs/Pinning.lean` (artefacts 2 and 3)
in the form S3.4 prescribes: not executions of the guarded
model, and no cycle in the amended graph. -/

/-- Artefact 2 (the interposition 2-cycle, design §2's
"11 supersedes 100"): the historical label list is not an
execution of the guarded model — the replay stops at the
guard-disabled closing `applyWrite`
(`Pinning.interp_blocked`), so no state is reached. -/
theorem interp_not_execution :
    ¬ ∃ s, Execution Pinning.interpLs s := by
  intro h
  obtain ⟨s, hs⟩ := h
  have hs' : runFrom initialState Pinning.interpLs = some s := hs
  rw [Pinning.interp_blocked] at hs'
  cases hs'

/-- Artefact 2: no interposition edge, and neither
orientation of the historical 2-cycle is a cycle of the
amended graph. -/
theorem interp_noCycle :
    InterpositionEdge Pinning.interpLs 2 1 = false
    ∧ ¬ IsCycle Pinning.interpLs [1, 2]
    ∧ ¬ IsCycle Pinning.interpLs [2, 1] :=
  ⟨Pinning.interp_graph.2.2.1, Pinning.interp_noCycle,
   Pinning.interp_noCycle'⟩

/-- Artefact 3 (the chained 4-cycle of plan §3.3): the
historical label list is not an execution of the guarded
model — `A`'s closing `applyWrite` of `w` is
guard-disabled (`Pinning.chain_blocked`). -/
theorem chain_not_execution :
    ¬ ∃ s, Execution Pinning.chainLs s := by
  intro h
  obtain ⟨s, hs⟩ := h
  have hs' : runFrom initialState Pinning.chainLs = some s := hs
  rw [Pinning.chain_blocked] at hs'
  cases hs'

/-- Artefact 3: in the guarded continuation the closing
edge `D →ww A` is absent — as an edge, and even as a raw
ww fact (`A` created no version) — there is no
interposition edge, and the historical 4-cycle is not a
cycle of the amended graph. -/
theorem chain_noCycle :
    edgeWW Pinning.chainAbortLs 4 1 = false
    ∧ wwRaw (factsOf Pinning.chainAbortLs) 4 1 = false
    ∧ InterpositionEdge Pinning.chainAbortLs 4 1 = false
    ∧ ¬ IsCycle Pinning.chainAbortLs [1, 2, 3, 4] :=
  ⟨rfl, Pinning.chain_graph.2.2.2.2.1,
   Pinning.chain_graph.2.2.2.2.2, Pinning.chain_noCycle⟩

/-- Artefact 4 (the S0.4 tombstone falsification),
re-checked under the amended graph: the execution is
genuine, but the spurious deleter-arm rw edge `2 → 1`
that the S0.5 definition recorded is absent, and neither
orientation of the 2-cycle forms. -/
theorem falsify_negative :
    edgeRW Pinning.falsifyLs 2 1 = false
    ∧ ¬ IsCycle Pinning.falsifyLs [1, 2]
    ∧ ¬ IsCycle Pinning.falsifyLs [2, 1] :=
  ⟨Pinning.falsify_graph.2.1, Pinning.falsify_noCycle,
   Pinning.falsify_noCycle'⟩

end Exhibits
