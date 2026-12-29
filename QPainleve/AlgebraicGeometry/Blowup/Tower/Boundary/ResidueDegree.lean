/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Boundary
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField

/-! # Residue degrees of centres on a fixed boundary -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry LineBundleClass Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

open QPainleve

variable {D X Y : Scheme.{u}} {i : D ⟶ X} {n : ℕ}

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]

/-- At every stage the residue degree of a point on the boundary is
unchanged, since the current boundary still embeds as a closed subscheme. -/
theorem WithBoundary.residueDegree_boundaryι (T : WithBoundary i n Y) (p : D) :
    (T.toTower.toBase ≫ X ↘ Spec (.of k)).residueDegree (T.boundaryι p) =
      (i ≫ X ↘ Spec (.of k)).residueDegree p := by
  have h := T.boundaryι_toBase_assoc (X ↘ Spec (.of k))
  rw [← h, Scheme.Hom.residueDegree_comp T.boundaryι,
    Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks T.boundaryι, mul_one]

/-- Each selected centre has the residue degree of its original point
on the boundary, regardless of earlier blowups at that point. -/
theorem centreResidueDegree_alongBoundary [IsClosedImmersion i]
    (J : Fin n → {I : D.IdealSheafData // I.IsEffectiveCartier})
    (ht : IsRegularPointTower X (alongBoundary i J).2.toTower)
    (a : Fin n) {p : D} (he : (J a).val = (D.fromSpecResidueField p).ker) :
    ht.centreResidueDegree k a = (i ≫ X ↘ Spec (.of k)).residueDegree p := by
  induction n with
  | zero => exact a.elim0
  | succ n ih =>
    let T := (alongBoundary i (fun j ↦ J j.castSucc)).2
    revert ht
    rw [alongBoundary_succ, WithBoundary.toTower_snoc]
    change ∀ ht : IsRegularPointTower X
      (T.toTower.snoc ((J (Fin.last n)).val.map T.boundaryι)),
      ht.centreResidueDegree k a = (i ≫ X ↘ Spec (.of k)).residueDegree p
    intro ht
    obtain ⟨hT, q, hq, hreg, hdim, hI⟩ := IsRegularPointTower.snoc_iff.mp ht
    induction a using Fin.lastCases with
    | last =>
      have eq : T.boundaryι p = q := by
        rw [← Scheme.ker_fromSpecResidueField_inj, ← T.boundaryι.map_ker_fromSpecResidueField,
          ← he, Scheme.ker_fromSpecResidueField_eq_vanishingIdeal q]
        exact hI
      subst q
      revert ht
      rw [hI]
      intro ht
      rw [IsRegularPointTower.centreResidueDegree_snoc_last k hT hq hreg hdim]
      exact T.residueDegree_boundaryι k p
    | cast a =>
      revert ht
      rw [hI]
      intro ht
      rw [IsRegularPointTower.centreResidueDegree_snoc_castSucc k hT hq hreg hdim]
      exact ih (fun j ↦ J j.castSucc) hT a he

end TauCeti.AlgebraicGeometry.BlowupTower
