/-
  Classification — the anomaly classification of dangerous
  structures and the final assembly of Theorem P1
  (PROOF-PLAN.md §3.3 anomaly classification, §6.1 item 7;
  TODO-PROOF.md S3.4, classification half).

  S3.3 (`Proofs/CycleTheorem.lean`) proved the headline:
  every cycle in `G(E)` contains a dangerous structure
  (`P1.cycle_theorem_full : P1.P1Statement`, the frozen
  commissioned form). This module adds the classification
  the plan's proof obligation ends with (§3.3, final
  paragraph): every dangerous structure is one of the two
  named shapes —

  - **WriteSkew** (`P1.IsWriteSkew`): the dangerous
    structure satisfies the A5B shape on its middle and
    last transactions (`P1.WriteSkewShape`: disjoint write
    sets, each side writing a key the other read);
  - **ReadSkew** (`P1.IsReadSkew`): a dangerous structure
    not of the write-skew shape.

  The classification itself is a case split on the shape
  (plan §6.1 item 7: "case analysis on the middle
  transaction's write set and read/write overlap"), since
  `IsReadSkew` is *defined* as the non-shape case in
  `Proofs/P1Statement.lean`; the content of the split is
  carried by the definitions and by the non-vacuity
  exhibits, not by further model reasoning.

  **Non-vacuity.** Both branches are inhabited, by the
  exhibits of `Proofs/Exhibits.lean` (S3.4's exhibit half):
  the canonical write-skew execution `P1.skewLs` (its
  dangerous structure `(1, 2, 1)` is an `IsWriteSkew`),
  and the constructed rw 3-cycle `Exhibits.readSkewLs`
  (its dangerous structure `(1, 2, 3)` is an `IsReadSkew`,
  failing the shape's third clause). The interposition
  artefacts are *not* a third branch: they are not
  executions of the guarded model (re-checked as negative
  exhibits in `Proofs/Exhibits.lean`), and the (FCW) fact
  `EdgeFacts.no_interposition` excludes the shape
  outright.

  **Theorem P1 (assembled).** `P1.theorem_P1` below is the
  plan's final form (§3.3): the frozen headline
  `P1Statement`, its per-cycle classified form (every
  cycle contains a dangerous structure that is a write
  skew or a read skew, on three consecutive vertices of
  the cycle), and the two non-vacuity witnesses. The plan
  prescribes no Lean name for the assembled theorem; the
  name `theorem_P1` is chosen here (the frozen statement
  itself remains `P1.P1Statement`, proved as
  `P1.cycle_theorem_full`).

  No `sorry` anywhere; the axiom audit for these theorems
  is in `Proofs/AxiomAudit.lean`.
-/

import Proofs.CycleTheorem
import Proofs.Exhibits

namespace P1

open Model

/-! ### The classification (§6.1 item 7) -/

/-- **Classification of dangerous structures.** Every
dangerous structure is a write skew or a read skew: the
case split is on whether the structure's middle and last
transactions satisfy the write-skew shape
(`P1.WriteSkewShape`); the non-shape case is a read skew
by definition. -/
theorem dangerous_structure_classified (ls : List Label)
    (Ta Tb Tc : TxId) (h : IsDangerousStructure ls Ta Tb Tc) :
    IsWriteSkew ls Ta Tb Tc ∨ IsReadSkew ls Ta Tb Tc := by
  rcases Classical.em (WriteSkewShape ls Tb Tc) with hshape | hshape
  · exact Or.inl ⟨h, hshape⟩
  · exact Or.inr ⟨h, hshape⟩

/-- **Per-cycle classified form.** Every cycle in `G(E)`
contains a dangerous structure that is a write skew or a
read skew, on three consecutive vertices of the cycle:
S3.3's cycle theorem with each extracted structure
classified. -/
theorem cycle_has_classified_dangerous_structure
    (ls : List Label) (cyc : List TxId) (h : IsCycle ls cyc) :
    ∃ Ta Tb Tc,
      (IsWriteSkew ls Ta Tb Tc ∨ IsReadSkew ls Ta Tb Tc)
      ∧ InCycleTriple cyc Ta Tb Tc := by
  obtain ⟨Ta, Tb, Tc, hDS, htriple⟩ :=
    cycle_has_dangerous_structure ls cyc h
  exact ⟨Ta, Tb, Tc,
    dangerous_structure_classified ls Ta Tb Tc hDS, htriple⟩

/-! ### Non-vacuity (the exhibits of S3.4's exhibit half) -/

/-- The WriteSkew branch is inhabited: the canonical
write-skew execution `skewLs`, classified in
`Proofs/Exhibits.lean`. -/
theorem writeSkew_inhabited :
    ∃ ls Ta Tb Tc, IsWriteSkew ls Ta Tb Tc :=
  ⟨skewLs, 1, 2, 1, Exhibits.writeSkew_isWriteSkew⟩

/-- The ReadSkew branch is inhabited: the constructed
rw 3-cycle `Exhibits.readSkewLs`, classified in
`Proofs/Exhibits.lean`. -/
theorem readSkew_inhabited :
    ∃ ls Ta Tb Tc, IsReadSkew ls Ta Tb Tc :=
  ⟨Exhibits.readSkewLs, 1, 2, 3, Exhibits.readSkew_isReadSkew⟩

/-! ### Theorem P1, assembled -/

/-- **Theorem P1 (assembled, plan §3.3).** For every
execution of the guarded model:

1. every cycle in `G(E)` contains a dangerous structure
   (the frozen commissioned headline, `P1.P1Statement`);
2. every cycle in `G(E)` contains a dangerous structure
   of one of the two named shapes — a write skew or a
   read skew — on three consecutive vertices of the
   cycle, so non-serializable committed behaviour is
   explained only by the two commissioned exceptions;
3. both shapes occur: the WriteSkew branch and the
   ReadSkew branch are each inhabited by a pinned
   execution (non-vacuity, `Proofs/Exhibits.lean`).

The bounds B1/B2 are not hypotheses (plan §3.4): the
statement is bound-free, hence strictly stronger than
the commissioned form. -/
theorem theorem_P1 :
    P1Statement
    ∧ (∀ (ls : List Label) (s : State), Execution ls s →
        ∀ cyc : List TxId, IsCycle ls cyc →
          ∃ Ta Tb Tc,
            (IsWriteSkew ls Ta Tb Tc ∨ IsReadSkew ls Ta Tb Tc)
            ∧ InCycleTriple cyc Ta Tb Tc)
    ∧ (∃ ls Ta Tb Tc, IsWriteSkew ls Ta Tb Tc)
    ∧ (∃ ls Ta Tb Tc, IsReadSkew ls Ta Tb Tc) :=
  ⟨cycle_theorem_full,
   fun ls _ _ cyc hcyc =>
     cycle_has_classified_dangerous_structure ls cyc hcyc,
   writeSkew_inhabited, readSkew_inhabited⟩

end P1
