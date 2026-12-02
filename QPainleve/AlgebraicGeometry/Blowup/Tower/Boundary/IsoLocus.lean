/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Boundary
public import QPainleve.AlgebraicGeometry.Blowup.Tower.IsoLocus

import Mathlib.Data.Fintype.Pi
import QPainleve.AlgebraicGeometry.IdealSheaf.ClosedImmersion

/-!
# Isomorphism locus of an ordered boundary blowup

An ordered blowup along a boundary is an isomorphism away from the images of
the original center supports. The argument includes repeated centers, since every
strict boundary embedding commutes with the projection to the original scheme.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Scheme.IdealSheafData

namespace QPainleve.BlowupTower

universe u

/-- The projected supports in an ordered boundary tower are the images of the original
center supports in the base, including when a center is repeated. -/
theorem projectedCenterSupports_alongBoundary {D X : Scheme.{u}} (i : D ⟶ X)
    [IsClosedImmersion i] {n : ℕ} (J : Fin n → {I : D.IdealSheafData // I.IsEffectiveCartier}) :
    (alongBoundary i J).2.toTower.projectedCenterSupports =
      ⋃ j, (((J j).val.map i).support : Set X) := by
  induction n with
  | zero =>
    rw [alongBoundary_zero i J, WithBoundary.toTower_nil, projectedCenterSupports_nil]
    simp
  | succ n ih =>
    let T := (alongBoundary i fun j : Fin n ↦ J j.castSucc).2
    rw [alongBoundary_succ i J, WithBoundary.toTower_snoc, projectedCenterSupports_snoc,
      ih, Set.iUnion_fin_add_one_eq_iUnion_castSucc]
    congr 1
    rw [support_map_of_isClosedImmersion, support_map_of_isClosedImmersion, Set.image_image]
    exact congrArg (· '' ((J (Fin.last n)).val.support : Set D))
      (congrArg (fun f : D ⟶ X ↦ (f : D → X)) T.boundaryι_toBase)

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
  apply ((alongBoundary i J).2.toTower.toBase.le_isoLocus_iff).mp
  intro x hx
  by_contra hn
  have hc : x ∈ (alongBoundary i J).2.toTower.toBase.centre := by
    simpa only [Scheme.Hom.centre_def, Set.mem_compl_iff, SetLike.mem_coe] using hn
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (centre_subset_iUnion_alongBoundary i J hc)
  exact Set.disjoint_left.mp (hU j) hx hj

end QPainleve.BlowupTower
