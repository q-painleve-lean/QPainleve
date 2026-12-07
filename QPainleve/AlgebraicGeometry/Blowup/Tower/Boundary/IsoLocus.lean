/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Boundary
public import QPainleve.AlgebraicGeometry.Blowup.Tower.IsoLocus.Basic

/-!
# Isomorphism locus of an ordered boundary blowup

An ordered blowup along a boundary is an isomorphism away from the images of
the original center supports. The argument includes repeated centers, since every
strict boundary embedding commutes with the projection to the original scheme.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace TauCeti.AlgebraicGeometry.BlowupTower

open QPainleve

universe u

/-- The centre of the projection from an ordered boundary blowup is contained in
the union of the original center supports. -/
theorem centre_subset_iUnion_alongBoundary {D X : Scheme.{u}} (i : D ⟶ X)
    [IsClosedImmersion i] {n : ℕ}
    (J : Fin n → {I : D.IdealSheafData // I.IsEffectiveCartier}) :
    (alongBoundary i J).2.toTower.toBase.centre ⊆
      ⋃ j, (((J j).val.map i).support : Set X) :=
  (alongBoundary i J).2.toTower.centre_toBase_subset_projectedCenterSupports.trans_eq
    (projectedCenterSupports_alongBoundary i J)

/-- Every open avoiding all the original centers is in the isomorphism locus of
the ordered blowup projection. -/
theorem isIso_morphismRestrict_alongBoundary {D X : Scheme.{u}} (i : D ⟶ X)
    [IsClosedImmersion i] {n : ℕ}
    (J : Fin n → {I : D.IdealSheafData // I.IsEffectiveCartier}) (U : X.Opens)
    (hU : ∀ j, Disjoint (U : Set X) (((J j).val.map i).support : Set X)) :
    IsIso ((alongBoundary i J).2.toTower.toBase ∣_ U) := by
  apply (alongBoundary i J).2.toTower.isIso_morphismRestrict_of_disjoint_projectedCenterSupports
  rw [projectedCenterSupports_alongBoundary, Set.disjoint_iUnion_right]
  exact hU

end TauCeti.AlgebraicGeometry.BlowupTower
