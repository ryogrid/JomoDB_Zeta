/-
  Pinning — the pinned Stage 0 artefacts of S0.4
  (PROOF-PLAN.md §3.3, TODO-PROOF.md S0.4). Artefacts
  1–3 are the plan's three-part pins; artefact 4 is the
  falsification the S0.4 search found against the graph
  as first defined at S0.5, recorded per the falsification
  protocol (TODO-PROOF.md header) — under the amended
  definition (Ryo's decision, 2026-12-05) it stands as a
  negative artefact: the execution is genuine, the
  spurious edge is gone, and no cycle forms.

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
import Proofs.Search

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

/-! ### Artefact 4 — the S0.4 falsification, now negative

Found by the exhaustive search (2 workers, keys `{1, 2}`,
depth 14; the first violating execution it reported,
independently re-verified against the replay in
`~/workspace/s04-search/violation-verify.lean`). This was
a **falsification of Theorem P1 as stated at S0.5** — of
the graph definition, not of the model or the theorem:
`rwRaw`'s deleter arm fired against the tombstone anchor
unconditionally.

The execution: `T1` writes keys 1 and 2, then delete-marks
its own key-1 version, and commits (csn 1). `T2` begins
(snapshot 1) and scans `[0, 3)`: key 1 reads *absent* —
`T1`'s delete mark, committed at csn 1 ≤ S(T2), applies,
so the walk stops on the tombstone — and key 2 reads
`T1`'s version. `T2` commits (csn 2).

Under the S0.5 graph the deleter arm recorded an rw edge
`2 → 1` (the anchor version's deleter is `T1`), although
`csn(1) = 1 ≤ S(2) = 1` — `T2`'s snapshot already contains
`T1`'s delete; the read is a consequence of it, not an
antidependency against it — closing the 2-cycle `[1, 2]`
with no dangerous structure and breaking the (RW)
commit-order fact of plan §6.1.5 for exactly this arm in
exactly this case.

**Resolution (Ryo's decision, 2026-12-05):** the
definition was amended, not the theorem — the deleter arm
is restricted to non-applying marks (`anchorVisible`;
`Proofs/P1Statement.lean`, plan §3.3). Under the amended
graph this artefact is **negative**: the execution below
is still genuine, but the spurious rw edge is absent and
no cycle forms, as the kernel checks below pin. The
falsified S0.5 form is recorded in TODO-PROOF.md's
falsified-originals section. -/

/-- The execution term (unchanged from the falsification
record). -/
def falsifyLs : List Label :=
  [.begin 1, .acquire 1 1, .acquire 1 2,
   .stage 1 1 ⟨#[11]⟩, .stage 1 2 ⟨#[11]⟩,
   .applyWrite 1 1, .stageDelete 1 1, .applyWrite 1 2,
   .applyWrite 1 1, .commit 1,
   .begin 2, .scan 2 0 3 [(2, ⟨#[11]⟩)], .commit 2]

/-- It is still a genuine execution of the guarded model. -/
theorem falsify_isExecution : ∃ s, Execution falsifyLs s :=
  ⟨_, rfl⟩

/-- The computed graph under the amended definition:
exactly the wr edge `1 → 2`; the spurious tombstone-
deleter rw edge `2 → 1` is absent, and there are no other
edges. -/
theorem falsify_graph :
    edgeWR falsifyLs 1 2 = true ∧ edgeRW falsifyLs 2 1 = false
    ∧ edgeRW falsifyLs 1 2 = false ∧ edgeWR falsifyLs 2 1 = false
    ∧ edgeWW falsifyLs 1 2 = false ∧ edgeWW falsifyLs 2 1 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The numbers that made the S0.5 form fail (unchanged —
they are facts about the execution, not the graph):
`csn(1) = 1 ≤ S(2) = 1`; the key-1 read event is a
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

/-- The relational check: under the amended graph neither
`[1, 2]` nor `[2, 1]` is a cycle (wrap-around adjacency
needs `edgeAny 2 1`, which is false), and the search
verdict on the execution is `(ok, no cycle)`. -/
theorem falsify_noCycle : ¬ IsCycle falsifyLs [1, 2] := by
  intro h
  have h2 := h.2.2
  rw [show adjWrapOk (edgeAny falsifyLs) [1, 2] = false from rfl]
    at h2
  exact Bool.false_ne_true h2

theorem falsify_noCycle' : ¬ IsCycle falsifyLs [2, 1] := by
  intro h
  have h2 := h.2.2
  rw [show adjWrapOk (edgeAny falsifyLs) [2, 1] = false from rfl]
    at h2
  exact Bool.false_ne_true h2

theorem falsify_verdict :
    Search.verdictOf falsifyLs = (true, false) := rfl

end Pinning
