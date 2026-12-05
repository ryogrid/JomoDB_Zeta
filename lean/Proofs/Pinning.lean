/-
  Pinning — the pinned Stage 0 artefacts of S0.4
  (PROOF-PLAN.md §3.3, TODO-PROOF.md S0.4). Artefacts
  1–3 are the plan's three-part pins; artefact 4 is the
  falsification the S0.4 search found, recorded per the
  falsification protocol (TODO-PROOF.md header).

  Each artefact is three-part: the **execution term** (a
  label list), the **computed graph** (the `Bool` edge
  functions of `Proofs/P1Statement.lean` evaluated on it by
  the kernel), and a **relational check** (a proof about
  `IsCycle` / `Execution` / the step function). All checks
  below are kernel `rfl` / `decide` — no `sorry`.

  1. **Write skew (positive).** Design §2's write-skew
     execution (the landed `P1.skewLs`): a genuine execution
     of the guarded model whose 2-cycle contains a dangerous
     structure with `Ta = Tc`.
  2. **Interposition 2-cycle (negative).** Design §2's
     "11 supersedes 100": genesis `k = 10`, `T1` reads it,
     `T2` writes `k = 100` and commits, `T1` supersedes with
     11. Under the FCW guard the final `applyWrite` is
     disabled — the label list is *not* an execution; with
     `abort` in its place it is one, and the graph keeps the
     historical cycle's single rw fact (`rwRaw 1 2`) but no
     ww closure and no cycle. The pre-FCW falsification of
     Form A, retained as the regression record.
  3. **Chained 4-cycle (negative).** Plan §3.3's Form B
     counterexample: genesis versions of `x, y, z, w`; `A`
     reads `x`, `B` writes `x, y` and commits; `C` (snapshot
     ≥ B) reads `z`, writes `y` and commits; `D` writes
     `z, w` and commits; `A` writes `w`. The closing
     `applyWrite` is guard-disabled (`csn(D) = 4 > S(A) =
     1`); the three un-blocked edges of the historical cycle
     `A →rw B →ww C →rw D →ww A` are computed present (the
     first as a raw fact — `A` is not a vertex of any guarded
     continuation, since FCW leaves it only the abort), the
     closing ww edge is absent, and there is no cycle.
-/

import Proofs.P1Statement

namespace Pinning

open Model P1

/-! ### Artefact 1 — the write-skew execution (positive) -/

/-- The execution term is `P1.skewLs`; it is a genuine
execution of the guarded model. -/
theorem writeSkew_isExecution : ∃ s, Execution skewLs s :=
  ⟨_, rfl⟩

/-- The computed graph: exactly the two rw edges of the
2-cycle — no ww, no wr edge in either direction. -/
theorem writeSkew_graph :
    edgeRW skewLs 1 2 = true ∧ edgeRW skewLs 2 1 = true
    ∧ edgeWW skewLs 1 2 = false ∧ edgeWW skewLs 2 1 = false
    ∧ edgeWR skewLs 1 2 = false ∧ edgeWR skewLs 2 1 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The relational check: `[1, 2]` is a cycle of `G(E)`,
and it contains a dangerous structure (with `Ta = Tc`,
the F2 case). -/
theorem writeSkew_cycle : IsCycle skewLs [1, 2] :=
  ⟨by decide, by decide, by decide⟩

theorem writeSkew_dangerous :
    HasDangerousStructure skewLs [1, 2] :=
  ⟨1, 2, 1,
   ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩,
   [], [2], rfl⟩

/-! ### Artefact 2 — the interposition 2-cycle (negative)

Genesis: transaction `9` writes `k = 1` with value `10` and
commits (csn 1). `T1` begins (snapshot 1) and reads `10`;
`T2` begins, writes `100`, commits (csn 2); `T1` acquires,
stages `11`, and attempts the superseding `applyWrite`. -/

/-- The prefix through `T1`'s staging of `11` — a genuine
execution. -/
def interpPre : List Label :=
  [.begin 9, .acquire 9 1, .stage 9 1 ⟨#[10]⟩, .applyWrite 9 1,
   .commit 9,
   .begin 1, .get 1 1 (some ⟨#[10]⟩),
   .begin 2, .acquire 2 1, .stage 2 1 ⟨#[100]⟩, .applyWrite 2 1,
   .commit 2,
   .acquire 1 1, .stage 1 1 ⟨#[11]⟩]

/-- The full historical execution term: the prefix plus the
interposing `applyWrite`. -/
def interpLs : List Label := interpPre ++ [.applyWrite 1 1]

/-- The guarded continuation: `T1` aborts instead (the FCW
semantics — a write conflict is a whole-transaction abort). -/
def interpAbortLs : List Label := interpPre ++ [.abort 1]

theorem interp_prefix_isExecution : ∃ s, Execution interpPre s :=
  ⟨_, rfl⟩

/-- The interposing write is guard-disabled at the end of
the prefix: no execution continues through it. -/
theorem interp_blocked :
    runFrom initialState interpLs = none := rfl

/-- The reason, in the graph's own numbers: `S(T1) = 1`
while the head creator `T2` committed at csn 2. -/
theorem interp_guard_numbers :
    snapOf (factsOf interpLs) 1 = 1
    ∧ csnOf (factsOf interpLs) 2 = 2 :=
  ⟨rfl, rfl⟩

/-- With the abort, the same prefix is an execution. -/
theorem interp_abort_isExecution :
    ∃ s, Execution interpAbortLs s := ⟨_, rfl⟩

/-- The computed graph of the historical label list: the
single rw fact of the pre-FCW cycle is present
(`rwRaw 1 2` — `T1` read the genesis version and `T2`
created the next one), but the closing ww fact never
forms (`wwRaw 2 1` false), there is no interposition edge,
and — `T1` not being a vertex of the stopped replay — no
rw edge and no cycle. -/
theorem interp_graph :
    rwRaw (factsOf interpLs) 1 2 = true
    ∧ wwRaw (factsOf interpLs) 2 1 = false
    ∧ InterpositionEdge interpLs 2 1 = false
    ∧ edgeRW interpLs 1 2 = false
    ∧ edgeWW interpLs 2 1 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem interp_noCycle : ¬ IsCycle interpLs [1, 2] := by
  intro h
  have hv := h.2.1 1 (List.Mem.head _)
  rw [show isVertex (factsOf interpLs) 1 = false from rfl] at hv
  exact Bool.false_ne_true hv

theorem interp_noCycle' : ¬ IsCycle interpLs [2, 1] := by
  intro h
  have hv := h.2.1 1 (List.Mem.tail _ (List.Mem.head _))
  rw [show isVertex (factsOf interpLs) 1 = false from rfl] at hv
  exact Bool.false_ne_true hv

/-! ### Artefact 3 — the chained 4-cycle (negative)

Keys `x = 1, y = 2, z = 3, w = 4`, all with genesis
versions (value `10`) written by transaction `9`,
committed at csn 1. `A = 1` reads `x`; `B = 2` writes
`x, y`, commits (csn 2); `C = 3` begins on snapshot 2,
reads `z`, writes `y`, commits (csn 3); `D = 4` writes
`z, w`, commits (csn 4); `A` stages its write of `w`. -/

/-- The prefix through `A`'s staging of its `w` write — a
genuine execution (every write so far passes the guard:
`C`'s write of `y` passes over `B`'s version with
`csn(B) = 2 ≤ S(C) = 2`). -/
def chainPre : List Label :=
  [.begin 9,
   .acquire 9 1, .stage 9 1 ⟨#[10]⟩, .applyWrite 9 1,
   .acquire 9 2, .stage 9 2 ⟨#[10]⟩, .applyWrite 9 2,
   .acquire 9 3, .stage 9 3 ⟨#[10]⟩, .applyWrite 9 3,
   .acquire 9 4, .stage 9 4 ⟨#[10]⟩, .applyWrite 9 4,
   .commit 9,
   .begin 1, .get 1 1 (some ⟨#[10]⟩),
   .begin 2, .acquire 2 1, .stage 2 1 ⟨#[21]⟩, .applyWrite 2 1,
   .acquire 2 2, .stage 2 2 ⟨#[22]⟩, .applyWrite 2 2, .commit 2,
   .begin 3, .get 3 3 (some ⟨#[10]⟩),
   .acquire 3 2, .stage 3 2 ⟨#[32]⟩, .applyWrite 3 2, .commit 3,
   .begin 4, .acquire 4 3, .stage 4 3 ⟨#[43]⟩, .applyWrite 4 3,
   .acquire 4 4, .stage 4 4 ⟨#[44]⟩, .applyWrite 4 4, .commit 4,
   .acquire 1 4, .stage 1 4 ⟨#[14]⟩]

/-- The full historical execution term: the prefix plus
`A`'s closing `applyWrite` of `w`. -/
def chainLs : List Label := chainPre ++ [.applyWrite 1 4]

/-- The guarded continuation: `A` aborts. -/
def chainAbortLs : List Label := chainPre ++ [.abort 1]

theorem chain_prefix_isExecution : ∃ s, Execution chainPre s :=
  ⟨_, rfl⟩

/-- The closing write is guard-disabled: no execution
continues through it. -/
theorem chain_blocked :
    runFrom initialState chainLs = none := rfl

/-- The reason, in the graph's own numbers: `S(A) = 1`
while the head creator of `w`, `D`, committed at csn 4. -/
theorem chain_guard_numbers :
    snapOf (factsOf chainLs) 1 = 1
    ∧ csnOf (factsOf chainLs) 4 = 4 :=
  ⟨rfl, rfl⟩

/-- With the abort, the same prefix is an execution. -/
theorem chain_abort_isExecution :
    ∃ s, Execution chainAbortLs s := ⟨_, rfl⟩

/-- The computed graph of the guarded continuation: the
historical cycle's un-blocked edges are present — `B →ww C`
(the `y` succession) and `C →rw D` (the `z` read) as edges,
and `A →rw B` as a raw fact (it is not an edge: `A` never
commits, FCW leaving it only the abort). The closing edge
`D →ww A` is absent even as a raw fact (`A` created no
version), there is no interposition edge, and the
four-cycle does not exist. -/
theorem chain_graph :
    edgeWW chainAbortLs 2 3 = true
    ∧ edgeRW chainAbortLs 3 4 = true
    ∧ rwRaw (factsOf chainAbortLs) 1 2 = true
    ∧ edgeRW chainAbortLs 1 2 = false
    ∧ wwRaw (factsOf chainAbortLs) 4 1 = false
    ∧ InterpositionEdge chainAbortLs 4 1 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem chain_noCycle : ¬ IsCycle chainAbortLs [1, 2, 3, 4] := by
  intro h
  have hv := h.2.1 1 (List.Mem.head _)
  rw [show isVertex (factsOf chainAbortLs) 1 = false from rfl] at hv
  exact Bool.false_ne_true hv

/-! ### Artefact 4 — the S0.4 falsification (statement-level)

Found by the exhaustive search (2 workers, keys `{1, 2}`,
depth 14; the first violating execution it reported,
independently re-verified here against the replay). This
is a **falsification of Theorem P1 as stated at S0.5**,
recorded per the falsification protocol — the decision it
calls for is Ryo's, and nothing below patches the model
or the graph to hide it.

The execution: `T1` writes keys 1 and 2, then delete-marks
its own key-1 version, and commits (csn 1). `T2` begins
(snapshot 1) and scans `[0, 3)`: key 1 reads *absent* —
`T1`'s delete mark, committed at csn 1 ≤ S(T2), applies,
so the walk stops on the tombstone — and key 2 reads
`T1`'s version. `T2` commits (csn 2).

The graph: a wr edge `1 → 2` (the key-2 read) and an rw
edge `2 → 1` — the latter from `rwRaw`'s **deleter arm
against the tombstone anchor**: the anchor version's
deleter is `T1`, so an antidependency `2 →rw 1` is
recorded even though `csn(1) = 1 ≤ S(2) = 1` — `T2`'s
snapshot already contains `T1`'s delete; the read is a
consequence of it, not an antidependency against it. The
(RW) commit-order fact of plan §6.1.5 (`rw` implies
`csn(target) > S(reader)`) fails for exactly this arm in
exactly this case (mark applying at the reader's
snapshot); in the visible-anchor case the arm is sound
(a non-applying mark has `csn > S(reader)`). The 2-cycle
`[1, 2]` therefore closes with no dangerous structure:
the only rw edge runs `2 → 1`, and a dangerous structure
needs rw edges in both directions.

The candidate restatements are the coordinator's/Ryo's
call, not this artefact's: restrict `rwRaw`'s deleter arm
to anchors the reader actually observed (non-applying
marks — `anchorVisible = true`), which restores the (RW)
fact in all four rw cases; or amend the theorem. Stage 3
is blocked on the decision. -/

/-- The falsifying execution term. -/
def falsifyLs : List Label :=
  [.begin 1, .acquire 1 1, .acquire 1 2,
   .stage 1 1 ⟨#[11]⟩, .stage 1 2 ⟨#[11]⟩,
   .applyWrite 1 1, .stageDelete 1 1, .applyWrite 1 2,
   .applyWrite 1 1, .commit 1,
   .begin 2, .scan 2 0 3 [(2, ⟨#[11]⟩)], .commit 2]

/-- It is a genuine execution of the guarded model. -/
theorem falsify_isExecution : ∃ s, Execution falsifyLs s :=
  ⟨_, rfl⟩

/-- The computed graph: exactly the wr edge `1 → 2` and
the tombstone-deleter rw edge `2 → 1`. -/
theorem falsify_graph :
    edgeWR falsifyLs 1 2 = true ∧ edgeRW falsifyLs 2 1 = true
    ∧ edgeRW falsifyLs 1 2 = false ∧ edgeWR falsifyLs 2 1 = false
    ∧ edgeWW falsifyLs 1 2 = false ∧ edgeWW falsifyLs 2 1 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The (RW) fact fails for the `2 →rw 1` edge:
`csn(1) = 1 ≤ S(2) = 1`; and the key-1 read event is a
tombstone anchor (`anchorVisible = false`, creator 1),
while the key-2 event is a visible anchor. -/
theorem falsify_numbers :
    (csnOf (factsOf falsifyLs) 1, snapOf (factsOf falsifyLs) 2)
      = (1, 1)
    ∧ (factsOf falsifyLs).reads.map
        (fun ev => (ev.reader, ev.key, ev.anchorVisible,
          ev.anchorCreator))
      = [(2, 1, false, 1), (2, 2, true, 1)] :=
  ⟨rfl, rfl⟩

/-- The relational check: `[1, 2]` is a cycle of `G(E)`,
and it contains no dangerous structure. Together with
`falsify_isExecution`, this falsifies `P1Statement` as
stated at S0.5. -/
theorem falsify_cycle : IsCycle falsifyLs [1, 2] :=
  ⟨by decide, by decide, by decide⟩

theorem falsify_noDangerous :
    ¬ HasDangerousStructure falsifyLs [1, 2] := by
  rintro ⟨Ta, Tb, Tc, hds, -⟩
  have hcomm : committedList (factsOf falsifyLs) = [1, 2] := rfl
  have mem : ∀ T : TxId, isVertex (factsOf falsifyLs) T = true →
      T = 1 ∨ T = 2 := by
    intro T hT
    have hmem : T ∈ committedList (factsOf falsifyLs) :=
      of_decide_eq_true hT
    rw [hcomm] at hmem
    simpa [List.mem_cons, List.mem_singleton] using hmem
  have hTa := mem Ta hds.1
  have hTb := mem Tb hds.2.1
  have hTc := mem Tc hds.2.2.1
  have r1 : edgeRW falsifyLs Ta Tb = true := hds.2.2.2.1
  have r2 : edgeRW falsifyLs Tb Tc = true := hds.2.2.2.2.1
  have e12 : edgeRW falsifyLs 1 2 = false := rfl
  have e11 : edgeRW falsifyLs 1 1 = false := rfl
  have e22 : edgeRW falsifyLs 2 2 = false := rfl
  rcases hTa with rfl | rfl <;> rcases hTb with rfl | rfl
  · rw [e11] at r1; exact Bool.noConfusion r1
  · rw [e12] at r1; exact Bool.noConfusion r1
  · rcases hTc with rfl | rfl
    · rw [e11] at r2; exact Bool.noConfusion r2
    · rw [e12] at r2; exact Bool.noConfusion r2
  · rw [e22] at r1; exact Bool.noConfusion r1

end Pinning
