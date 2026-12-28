/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Rank
import QPainleve.CategoryTheory.Subobject.Diagonal.Iso

/-! # Invariance of the diagonal rank under isomorphism -/

public section

open CategoryTheory CategoryTheory.Subobject

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {M N : Y.Modules} {I : Type*} (a : M ≅ N)

/-- The diagonal rank only depends on the family up to isomorphism. -/
theorem hasDiagonalRank_iff_of_iso [Finite I] {U : I → Subobject M} {V : I → Subobject N}
    (h : ∀ i, mapIsoToOrderIso a (U i) = V i) {r : ℕ} :
    HasDiagonalRank U r ↔ HasDiagonalRank V r := by
  rw [hasDiagonalRank_iff, hasDiagonalRank_iff, epi_quotientDiagonal_iff_of_iso a h]
  let e := mapIsoToOrderIsoObjIso a (⨅ i, U i) ≪≫ Subobject.isoOfEq _ (⨅ i, V i)
    ((OrderIso.map_iInf (mapIsoToOrderIso a) U).trans (iInf_congr h))
  exact and_congr_right fun _ ↦ ⟨(isVectorBundleOfRank Y r).prop_of_iso e,
    (isVectorBundleOfRank Y r).prop_of_iso e.symm⟩

end AlgebraicGeometry.Scheme.Modules
